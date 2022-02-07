import data.fin.basic
import tactic.norm_num

constant f : nat → Prop

example (n : fin 9) (Hn : n = 7) (H : f (↑(3 * (↑n / 3 % 3)) + 2)) : f 0 :=
begin
  rw Hn at H,
  norm_num [fin.coe_bit0, fin.coe_bit1] at H,

end
