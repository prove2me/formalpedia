-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.UnitProductCombination.valF_unit_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:24:50.991405+00:00
-- url     : https://prove2.me/submissions/69e59aef-3ccc-4574-8ce8-86e04f024b2e

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z}
namespace PositivityTheory.UnitarySelfGeneration.UnitProductCombination
theorem _root_.solution {U : M.Z.Opens} (h : (U : Set M.Z).Nonempty) (u : Γ(M.Z, U)ˣ) : valF M.pt U u.val ≠ 0 := by
  rw [← M.res_apply U h]
  exact (u.isUnit.map (M.res U h)).ne_zero
end PositivityTheory.UnitarySelfGeneration.UnitProductCombination
