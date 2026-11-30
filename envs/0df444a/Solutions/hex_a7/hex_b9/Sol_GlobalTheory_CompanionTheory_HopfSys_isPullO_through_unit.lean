-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfSys.isPullO_through_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:08.674983+00:00
-- url     : https://prove2.me/submissions/7c6e7979-89aa-4cc1-92d2-27b8c85e48bc

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_e2.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleRestrictCompositeInjectiveCohomologyFo
import Theorems.hex_2d.hex_b3.Thm_GlobalTheory_CompanionTheory_HopfSys_isPullO_over_comp
import Theorems.hex_44.hex_c4.Thm_GlobalTheory_CompanionTheory_HopfSys_eq_zero_of_isAffine
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_CechDR_existsUnique_isPullO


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge Limits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfSys
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.HopfSys
theorem _root_.solution {Y Z : Over (Sp R)} (g : Y ⟶ 𝟙_ (Over (Sp R))) (e : 𝟙_ (Over (Sp R)) ⟶ Z)
    (c : HO1 Z.hom) : IsPullO (wOver (g ≫ e)) c 0 := by
  haveI : IsAffine (𝟙_ (Over (Sp R))).left := inferInstanceAs (IsAffine (Sp R))
  obtain ⟨c', hc', -⟩ := existsUnique_isPullO (wOver e) c
  rw [eq_zero_of_isAffine _ c'] at hc'
  exact isPullO_over_comp g e hc' ((map_zero _).trans (map_zero _).symm)
end GlobalTheory.CompanionTheory.HopfSys
