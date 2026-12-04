-- Prove2me | solution 1 for GlobalTheory.CapelliFoldBound.UnifOp.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:11:26.586795+00:00
-- url     : https://prove2.me/submissions/a75d0d61-09de-4a63-9148-847d226facb1

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_ad.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliWordProductDecayBoundUniform
import Theorems.hex_e4.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.CapelliFoldBound
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}
namespace GlobalTheory.CapelliFoldBound
namespace UnifOp
theorem _root_.solution {o₁ o₂ o : ℕ} (ho : o₁ + o₂ ≤ o)
    {Θ₁ Θ₂ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)} (h₁ : UnifOp Wp Wq o₁ Θ₁)
    (h₂ : UnifOp Wp Wq o₂ Θ₂) : UnifOp Wp Wq o (fun F => Θ₁ (Θ₂ F)) := by
  obtain ⟨s1, K₁, hK₁, h1⟩ := h₁
  obtain ⟨s2, K₂, hK₂, h2⟩ := h₂
  refine ⟨fun F hF => s1 _ (s2 F hF), K₁ * K₂, mul_nonneg hK₁ hK₂, fun A m F b hF hF' => ?_⟩
  rw [mul_assoc]
  exact h1 A m _ _ (s2 F hF) (h2 A (m + o₁) F b hF (pd_ccle_mono le_rfl (by omega) hF'))
end UnifOp
end GlobalTheory.CapelliFoldBound
