-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GP.fderiv_affCoord_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:36:44.276537+00:00
-- url     : https://prove2.me/submissions/07e776f7-5772-4523-b3a2-2e3aea7856d1

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_49.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_FsMetricFinIsSemipositive
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1a.hex_e4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FderivAffCoordZero
import Theorems.hex_36.hex_24.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_affCoord_so
import Theorems.hex_a9.hex_4b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_analyticAt_affCoord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.GP
open ReciprocityTheory.AnForm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.UnitarySelfGeneration.GP
theorem _root_.solution (p : (k : K) → ι k) {z v : (Σ k, ι k) → ℂ} (hz : ∀ k, z ⟨k, p k⟩ ≠ 0) (c : K → ℂ)
    (hv : ∀ q, v q = c q.1 * z q) : fderiv ℂ (affCoord p) z v = 0 := by
  have hl : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 (HolomorphicMinorCharts.analyticAt_affCoord p hz).differentiableAt.hasFDerivAt hl
    (by simp)
  have h2 : HasDerivAt (affCoord p ∘ fun t : ℂ => z + t • v) 0 0 := by
    refine (hasDerivAt_const (0 : ℂ) (affCoord p z)).congr_of_eventuallyEq ?_
    have : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k, 1 + t * c k ≠ 0 := eventually_all.mpr fun k =>
      ContinuousAt.eventually_ne (by fun_prop) (by simp)
    filter_upwards [this] with t ht
    refine HolomorphicMinorCharts.affCoord_so ⟨fun k => 1 + t * c k, ht, funext fun q => ?_⟩ p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv q]
    ring
  exact h1.unique h2
end PositivityTheory.UnitarySelfGeneration.GP
