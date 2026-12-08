-- Prove2me | solution 3 for NaturalProofs.MCircuit.gate1_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:59.889681+00:00
-- url     : https://prove2.me/submissions/f294582a-ee55-497c-9317-b2438e48462a

module
public import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
public import Definitions.hex_c3.hex_41.Def_NaturalProofs_Circuits
set_option autoImplicit true
@[expose] public section
public section
open NaturalProofs
variable {α β γ δ : Type}
open NaturalProofs.MCircuit
theorem solution (g : Gate α) (x : α → Bool) (u : Unit) :
    (gate1 g).eval x u = g.eval x [] := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold gate1; try unfold eval; try unfold g.eval; first | rfl | ring | abel | norm_num | simp_all | grind)
