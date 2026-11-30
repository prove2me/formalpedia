-- Prove2me | solution 1 for RootFieldNumerics.Ii.combLine_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:03:44.32093+00:00
-- url     : https://prove2.me/submissions/cbf1495e-d064-4143-822b-07047ddd74d1

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_50.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_CombLineSmoothConjInvariant
import Definitions.hex_f1.hex_4e.Def_Development_WeilBound_CoreStatements_FlagImmersions_IntersectionMultilinearOneSlot
import Theorems.hex_59.hex_cd.Thm_RootFieldNumerics_Ii_hermLine_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
open RootFieldNumerics.Ii
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace RootFieldNumerics.Ii
theorem _root_.solution {J : Type} [Fintype J] [DecidableEq J] (ℓ : J → HermLine ι) (j : J) :
    combLine ℓ (Pi.single j 1) = ℓ j := by
  refine hermLine_ext ?_ (funext fun z => ?_)
  · show ∑ i, (Pi.single j 1 : J → ℤ) i • (ℓ i).a = _
    rw [Finset.sum_eq_single j] <;> simp +contextual
  · show ∏ i, (ℓ i).h z ^ (Pi.single j 1 : J → ℤ) i = _
    rw [Finset.prod_eq_single j] <;> simp +contextual
end RootFieldNumerics.Ii
