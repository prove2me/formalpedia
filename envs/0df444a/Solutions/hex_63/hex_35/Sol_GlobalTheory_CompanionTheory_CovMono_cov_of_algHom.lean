-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CovMono.cov_of_algHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:06.349357+00:00
-- url     : https://prove2.me/submissions/4f34847b-e8d2-4371-887f-e09edada0979

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_32.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovOfAlgHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CovMono
namespace GlobalTheory.CompanionTheory.CovMono
theorem _root_.solution (p : ℕ) (A : Type) [CommRing A] (r : ℕ → A)
    (B : Type) [CommRing B] [Algebra A B] (B₁ : Type) [CommRing B₁] [Algebra A B₁]
    (φ : B →ₐ[A] B₁) (h : Cov p r B₁) : Cov p r B := by
  intro K₁ K₀ _ _ _ _ hK₁ hK₀ d hd z hz k
  obtain ⟨w, hw⟩ := hz
  refine h K₁ K₀ hK₁ hK₀ d hd z ⟨φ.toLinearMap.rTensor K₁ w, ?_⟩ k
  have h1 : φ.toLinearMap.rTensor K₀ (d.lTensor B w) = d.lTensor B₁ (φ.toLinearMap.rTensor K₁ w) := by
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← h1, hw]
  simp
end GlobalTheory.CompanionTheory.CovMono
