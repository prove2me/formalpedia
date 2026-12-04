-- Prove2me | solution 1 for GlobalTheory.PlaneSU.planeFacts_gram_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:10:54.340915+00:00
-- url     : https://prove2.me/submissions/9f12913f-a65b-4ff5-ae49-7cf86154f558

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
import Theorems.hex_ae.hex_88.Thm_GlobalTheory_PlaneSU_planeFacts_cTJ_apply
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
noncomputable section
open GlobalTheory GlobalTheory.PlaneSU
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {M : ℕ}
theorem solution (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (e₁ e₂ : Fin M → E)
    (k l : Fin 2) :
    (Formalism.UG.cT (σ : E →+* E) (planeA e₁ e₂) * J * planeA e₁ e₂) k l = hE σ J (![e₁, e₂] k) (![e₁, e₂] l) := by
  rw [Matrix.mul_apply]
  simp_rw [planeFacts_cTJ_apply]
  simp only [planeA, Matrix.of_apply, hE, Formalism.UG.hform, Finset.sum_mul, AlgHom.coe_toRingHom]
  rw [Finset.sum_comm]
