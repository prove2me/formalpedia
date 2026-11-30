-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.GenOf.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:00:57.589072+00:00
-- url     : https://prove2.me/submissions/dc165362-32c5-44f7-955e-d6ac2dfd8463

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GenOf
theorem _root_.solution (a : GenOf M F) (r : Y' ⟶ Y) : GenOf M fun U _ h => F U fun q => h (r ≫ q) := by
  obtain ⟨K, _, φ, ε, u, hu, hF⟩ := a
  exact ⟨K, inferInstance, fun k => r ≫ φ k, ε, LB.pullGen M φ ε u r, pullGen_isGen M φ ε u hu r,
    fun U _ h => hF U fun q => h (r ≫ q)⟩
end GenOf
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
