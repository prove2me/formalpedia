-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_NerveNorm_cosMap___eN_5fac24520866
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:52.140435+00:00
-- url     : https://prove2.me/submissions/0c2ef09d-24d9-444b-9073-d10f3c18e5ea

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveNorm
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.NerveNorm
theorem _root_.solution (n : ℕ) (i : Fin (n + 1)) :
    cosMap F (SimplexCategory.σ i) ∘ₗ eN F (n + 1) = 0 := by
  unfold eN
  change ((simpX F).σ i ≫ (PInfty (X := simpX F)).f (n + 1)).unop.hom = 0
  rw [σ_comp_PInfty]
  rfl
end GlobalTheory.CompanionTheory.NerveNorm
