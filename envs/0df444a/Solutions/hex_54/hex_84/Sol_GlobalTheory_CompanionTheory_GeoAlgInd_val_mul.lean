-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoAlgInd.val_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:41.778699+00:00
-- url     : https://prove2.me/submissions/72d5c436-7e32-42a1-871b-ac34f20331c2

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
namespace GlobalTheory.CompanionTheory.GeoAlgInd
theorem _root_.solution {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f a : A} {m : ℕ} (hf : f ∈ 𝒜 m) (ha : a ∈ 𝒜 (1 • m)) :
    algebraMap A (Localization (Submonoid.powers f)) a =
      algebraMap A (Localization (Submonoid.powers f)) f * (HomogeneousLocalization.Away.mk 𝒜 hf 1 a ha).val := by
  have h : (HomogeneousLocalization.Away.mk 𝒜 hf 1 a ha).val * algebraMap A (Localization (Submonoid.powers f)) (f ^ 1) =
      algebraMap A (Localization (Submonoid.powers f)) a := by
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  rw [pow_one] at h
  rw [← h, mul_comm]
end GlobalTheory.CompanionTheory.GeoAlgInd
