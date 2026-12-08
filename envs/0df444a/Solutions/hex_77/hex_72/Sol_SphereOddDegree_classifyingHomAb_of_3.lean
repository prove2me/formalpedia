-- Prove2me | solution 3 for SphereOddDegree.classifyingHomAb_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:30.469958+00:00
-- url     : https://prove2.me/submissions/5cd8f193-1f0a-42b9-be36-1c8537830050

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory
theorem solution (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHomAb n x (Abelianization.of a) = classifyingHom n x a := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold classifyingHomAb; try unfold Abelianization.of; try unfold classifyingHom; first | rfl | omega | ring | norm_num | simp_all | grind)
