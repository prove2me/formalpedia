-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.GenOf.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:05:01.35857+00:00
-- url     : https://prove2.me/submissions/54f1f550-a00f-447c-ac57-1330e6548da3

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen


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
theorem _root_.solution (a : GenOf M F) : GenOf M fun U _ h => (F U h)⁻¹ := by
  obtain ⟨K, _, φ, ε, u, hu, hF⟩ := a
  refine ⟨K, inferInstance, φ, fun k => -ε k, LB.invGen M φ ε u, invGen_isGen M φ ε u hu, fun U _ h => ?_⟩
  simp only [zpow_neg, Finset.prod_inv_distrib]
  rw [hF U h]
end GenOf
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
