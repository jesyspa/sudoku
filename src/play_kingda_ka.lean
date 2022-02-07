import widget
import tactic.norm_num

open sudoku

theorem play (s : sudoku) (c03 : s.f (0, 3) = 4) (c05 : s.f (0, 5) = 6) (c11 : s.f (1, 1) = 1) (c12 : s.f (1, 2) = 2) (c14 : s.f (1, 4) = 3) (c16 : s.f (1, 6) = 5) (c27 : s.f (2, 7) = 7) (c30 : s.f (3, 0) = 8) (c35 : s.f (3, 5) = 4) (c38 : s.f (3, 8) = 7) (c41 : s.f (4, 1) = 6) (c43 : s.f (4, 3) = 7) (c47 : s.f (4, 7) = 5) (c50 : s.f (5, 0) = 5) (c54 : s.f (5, 4) = 8) (c58 : s.f (5, 8) = 9) (c62 : s.f (6, 2) = 3) (c67 : s.f (6, 7) = 2) (c74 : s.f (7, 4) = 9) (c77 : s.f (7, 7) = 1) (c83 : s.f (8, 3) = 3) (c85 : s.f (8, 5) = 5) : s.f (0, 0) = 9 ∧ s.f (0, 1) = 3 ∧ s.f (0, 2) = 5 ∧ s.f (0, 3) = 4 ∧ s.f (0, 4) = 7 ∧ s.f (0, 5) = 6 ∧ s.f (0, 6) = 2 ∧ s.f (0, 7) = 8 ∧ s.f (0, 8) = 1 ∧ s.f (1, 0) = 7 ∧ s.f (1, 1) = 1 ∧ s.f (1, 2) = 2 ∧ s.f (1, 3) = 9 ∧ s.f (1, 4) = 3 ∧ s.f (1, 5) = 8 ∧ s.f (1, 6) = 5 ∧ s.f (1, 7) = 4 ∧ s.f (1, 8) = 6 ∧ s.f (2, 0) = 4 ∧ s.f (2, 1) = 8 ∧ s.f (2, 2) = 6 ∧ s.f (2, 3) = 1 ∧ s.f (2, 4) = 5 ∧ s.f (2, 5) = 2 ∧ s.f (2, 6) = 9 ∧ s.f (2, 7) = 7 ∧ s.f (2, 8) = 3 ∧ s.f (3, 0) = 8 ∧ s.f (3, 1) = 2 ∧ s.f (3, 2) = 9 ∧ s.f (3, 3) = 5 ∧ s.f (3, 4) = 6 ∧ s.f (3, 5) = 4 ∧ s.f (3, 6) = 1 ∧ s.f (3, 7) = 3 ∧ s.f (3, 8) = 7 ∧ s.f (4, 0) = 3 ∧ s.f (4, 1) = 6 ∧ s.f (4, 2) = 4 ∧ s.f (4, 3) = 7 ∧ s.f (4, 4) = 1 ∧ s.f (4, 5) = 9 ∧ s.f (4, 6) = 8 ∧ s.f (4, 7) = 5 ∧ s.f (4, 8) = 2 ∧ s.f (5, 0) = 5 ∧ s.f (5, 1) = 7 ∧ s.f (5, 2) = 1 ∧ s.f (5, 3) = 2 ∧ s.f (5, 4) = 8 ∧ s.f (5, 5) = 3 ∧ s.f (5, 6) = 4 ∧ s.f (5, 7) = 6 ∧ s.f (5, 8) = 9 ∧ s.f (6, 0) = 6 ∧ s.f (6, 1) = 9 ∧ s.f (6, 2) = 3 ∧ s.f (6, 3) = 8 ∧ s.f (6, 4) = 4 ∧ s.f (6, 5) = 1 ∧ s.f (6, 6) = 7 ∧ s.f (6, 7) = 2 ∧ s.f (6, 8) = 5 ∧ s.f (7, 0) = 2 ∧ s.f (7, 1) = 5 ∧ s.f (7, 2) = 8 ∧ s.f (7, 3) = 6 ∧ s.f (7, 4) = 9 ∧ s.f (7, 5) = 7 ∧ s.f (7, 6) = 3 ∧ s.f (7, 7) = 1 ∧ s.f (7, 8) = 4 ∧ s.f (8, 0) = 1 ∧ s.f (8, 1) = 4 ∧ s.f (8, 2) = 7 ∧ s.f (8, 3) = 3 ∧ s.f (8, 4) = 2 ∧ s.f (8, 5) = 5 ∧ s.f (8, 6) = 6 ∧ s.f (8, 7) = 9 ∧ s.f (8, 8) = 8 :=
begin [show_sudoku]
  have s5_12 : s.snyder 5 1 5 2 7, by box_logic,
  have s4_68 : s.snyder 4 6 4 8 8, by box_logic,
  have s3_34 : s.snyder 3 3 3 4 5, by box_logic,
  have s04_15 : s.snyder 0 4 1 5 7, by box_logic,
  have s45_5 : s.snyder 4 5 5 5 3, by box_logic,
  have s67_8 : s.snyder 6 8 7 8 5, by box_logic,
  have s68_4 : s.snyder 6 4 8 4 4, by box_logic,
  have s7_68 : s.snyder 7 6 7 8 3, by box_logic,
  have s33_45 : s.snyder 3 3 4 5 9, by box_logic,
  have d13 : s.double 1 3 8 9, by cell_logic,
  have d37 : s.double 3 7 3 6, by cell_logic,
  have i37_53_6 : s.f (3, 7) = 6 → s.f (5, 3) = 6,
  begin
    intro c37,
    box_logic,
  end,
  have t15 : s.triple 1 5 7 8 9, by cell_logic,
  have t18 : s.triple 1 8 4 6 8, by cell_logic,
  have t63 : s.triple 6 3 1 6 8, by cell_logic,
  have t07 : s.triple 0 7 3 8 9, by cell_logic,
  have t57 : s.triple 5 7 3 4 6, by cell_logic,
  have i26_80_1 : s.f (2, 6) = 1 → s.f (8, 0) = 1,
  begin
    intro c26,
    have c04 : s.f (0, 4) = 1, by box_logic,
    have c48 : s.f (4, 8) = 1, by box_logic,
    have s6_35 : s.snyder 6 3 6 5 1, by box_logic,
    have s35_2 : s.snyder 3 2 5 2 1, by box_logic,
    box_logic; norm_num [fin.coe_bit0, fin.coe_bit1] at h,
    { cases s6_35; row_logic, },
    { cases s35_2; col_logic, },
  end,

  sorry,
end
