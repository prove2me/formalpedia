-- Prove2me | solution 3 for PI.ScPsiExists.UnitaryGroupMassFormula.tT_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:02.210482+00:00
-- url     : https://prove2.me/submissions/38c58805-53ae-4d08-8344-756139147238

import Mathlib
import Definitions.hex_d1.hex_f0.Def_Formalism_PeriodIntegrals_ScPsiExists
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.S
open scoped TensorProduct
open PI PI.ScPsiExists PI.ScPsiExists.UnitaryGroupMassFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (τ : E →ₗ[F] F) (x : E) (b : Af F) :
    tT τ (x ⊗ₜ b) = algebraMap F (Af F) (τ x) * b := by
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
  | (try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
