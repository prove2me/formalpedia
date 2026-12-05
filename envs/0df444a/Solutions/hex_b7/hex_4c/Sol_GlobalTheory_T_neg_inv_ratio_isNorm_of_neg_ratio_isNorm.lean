-- Prove2me | solution 1 for GlobalTheory.T.neg_inv_ratio_isNorm_of_neg_ratio_isNorm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:34:19.180775+00:00
-- url     : https://prove2.me/submissions/82408dd5-f791-4f53-8098-c1530dfd0465

import Mathlib
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegInvRatioIsNormOfNegRatioIsNorm
import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_28.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegInvRatioIsNormOfNegRatioIsNormStatement
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_PlaneSU_NormSwap_neg_inv_ratio_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (δ : F) (b : Module.Basis (Fin 2) F E), b 0 = 1 → σ (b 1) = -b 1 → b 1 * b 1 = algebraMap F E δ → ∀ f₁ f₂ : F, f₁ ≠ 0 → f₂ ≠ 0 → ∀ (R : Type) [CommRing R] [Algebra F R] (ε : R) (t : R ⊗[F] E), algebraMap R (R ⊗[F] E) ε * (t * sigR R σ t + algebraMap F (R ⊗[F] E) (f₁ / f₂)) = 0 → ∃ p q : R, ε * (algebraMap F R (-(f₂ / f₁)) - (p ^ 2 - algebraMap F R δ * q ^ 2)) = 0 := by
  first | exact @GlobalTheory.PlaneSU.NormSwap.neg_inv_ratio_norm | exact GlobalTheory.PlaneSU.NormSwap.neg_inv_ratio_norm | (intros; apply GlobalTheory.PlaneSU.NormSwap.neg_inv_ratio_norm <;> assumption)
