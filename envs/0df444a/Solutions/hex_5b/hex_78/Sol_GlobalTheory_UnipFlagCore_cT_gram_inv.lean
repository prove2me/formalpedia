-- Prove2me | solution 1 for GlobalTheory.UnipFlagCore.cT_gram_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:52:18.876375+00:00
-- url     : https://prove2.me/submissions/50044be4-0464-4b54-948d-7db0dc0c848e

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_df.hex_e7.Thm_GlobalTheory_UnipFlagCore_cT_gram
import Theorems.hex_19.hex_bc.Thm_GlobalTheory_UnipFlagCore_det_isUnit
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ
namespace GlobalTheory.UnipFlagCore
theorem _root_.solution : cT (σ : E →+* E) J⁻¹ = J⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  conv_lhs => rw [← cT_gram hJ]
  rw [cT_gram hJ, ← cT_gram hJ, cT_gram hJ]
  nth_rewrite 2 [← cT_gram hJ]
  rw [← _root_.Formalism.UG.cT_mul, Matrix.mul_nonsing_inv _ (det_isUnit hJ), _root_.Formalism.UG.cT_one]
end GlobalTheory.UnipFlagCore
