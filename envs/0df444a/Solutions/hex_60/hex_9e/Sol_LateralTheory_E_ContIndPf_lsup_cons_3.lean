-- Prove2me | solution 3 for LateralTheory.E.ContIndPf.lsup_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:23.927525+00:00
-- url     : https://prove2.me/submissions/5f08c135-9b3b-43ac-a3d3-bbd0f2c84b3c

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}
theorem solution (a : X.Opens) (l : List X.Opens) : lsup (a :: l) = a ⊔ lsup l := by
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
  | (try unfold lsup; first | rfl | ring | abel | norm_num | simp_all | grind)
