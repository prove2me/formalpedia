-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.exists_pow_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:25.9645+00:00
-- url     : https://prove2.me/submissions/06e49976-b2e5-4dae-a028-e611e29f9082

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution [ValuativeRel E] {n : ℕ} (σ : E ≃ₐ[k] E)
    (hint : ∀ x ∈ intO E, σ x ∈ intO E) (G H : Matrix (Fin n) (Fin n) E)
    (hH : ∀ a b, H a b ∈ intO E) (h : G.map σ = G * H) (j : ℕ) :
    ∃ Hj : Matrix (Fin n) (Fin n) E, (∀ a b, Hj a b ∈ intO E) ∧ G.map (σ ^ j) = G * Hj := by
  induction j with
  | zero => exact ⟨1, fun a b => by
      rw [Matrix.one_apply]; split_ifs
      · exact (intO E).one_mem
      · exact (intO E).zero_mem, by ext a b; simp⟩
  | succ j ih =>
    obtain ⟨Hj, h1, h2⟩ := ih
    refine ⟨H * Hj.map σ, fun a b => ?_, ?_⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun c _ => (intO E).mul_mem (hH a c) (hint _ (h1 c b))
    · have h3 : G.map (σ ^ (j + 1)) = (G.map (σ ^ j)).map σ := by
        ext a b; simp [pow_succ', AlgEquiv.mul_apply]
      have h4 : (G * Hj).map σ = G.map σ * Hj.map σ := by
        ext a b; simp [Matrix.mul_apply, map_sum]
      rw [h3, h2, h4, h, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.TfLoc.Descent
