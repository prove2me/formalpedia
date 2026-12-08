-- Prove2me | solution 3 for Formalism.L2.Col.brpDiag_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:58.091009+00:00
-- url     : https://prove2.me/submissions/0ad6a4df-0a7d-412f-bb2a-75e9686bc6fe

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] [CharZero K] {n : ℕ}
theorem solution (t : Kˣ) : brpDiag K (n := n) (fun _ => t) = brpSc K t := by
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
  | (try unfold brpSc; first | rfl | ring | abel | norm_num | simp_all | grind)
