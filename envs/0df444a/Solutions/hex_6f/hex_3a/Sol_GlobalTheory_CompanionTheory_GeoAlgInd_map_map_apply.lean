-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoAlgInd.map_map_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:53:41.32013+00:00
-- url     : https://prove2.me/submissions/20eae6d8-5b3b-4bb4-a33a-e614eb8cfb03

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
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
namespace GlobalTheory.CompanionTheory.GeoAlgInd
theorem _root_.solution {Y : Scheme.{0}} {A B C : Y.Opens} (f : Opposite.op C ⟶ Opposite.op B)
    (g : Opposite.op B ⟶ Opposite.op A) (s : Γ(Y, C)) :
    Y.presheaf.map g (Y.presheaf.map f s) = Y.presheaf.map (f ≫ g) s := by
  rw [Functor.map_comp, CommRingCat.comp_apply]
end GlobalTheory.CompanionTheory.GeoAlgInd
