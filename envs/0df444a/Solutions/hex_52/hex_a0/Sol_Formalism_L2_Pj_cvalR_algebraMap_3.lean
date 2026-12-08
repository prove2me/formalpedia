-- Prove2me | solution 3 for Formalism.L2.Pj.cvalR_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:25.2499+00:00
-- url     : https://prove2.me/submissions/81504e98-52ea-4e6d-9425-92d43290f735

import Definitions.hex_55.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_AlgebraMapCAt
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open MvPolynomial
variable {K : Type} [Field K]
theorem solution (σ : K →+* ℂ) (t : K) : cvalR σ (algebraMap K (CAt σ) t) = σ t := by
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
  | (try unfold cvalR; try unfold algebraMap; try unfold CAt; first | rfl | ring | abel | norm_num | simp_all | grind)
