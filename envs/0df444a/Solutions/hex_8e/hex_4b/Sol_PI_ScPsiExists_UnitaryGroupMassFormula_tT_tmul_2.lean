-- Prove2me | solution 2 for PI.ScPsiExists.UnitaryGroupMassFormula.tT_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:51.090595+00:00
-- url     : https://prove2.me/submissions/f9e12653-d156-4d49-a4ae-048f954d0f2e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
