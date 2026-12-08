-- Prove2me | solution 3 for GlobalTheory.PlaneSU.planeFacts_cTJ_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:00.416623+00:00
-- url     : https://prove2.me/submissions/1e5675a8-b7d0-485d-a565-4266673b88a0

import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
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
    (k : Fin 2) (j : Fin M) :
    (Formalism.UG.cT (σ : E →+* E) (planeA e₁ e₂) * J) k j = ∑ i, σ (![e₁, e₂] k i) * J i j := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold planeA; first | rfl | simp_all | ring | omega | grind | aesop)
