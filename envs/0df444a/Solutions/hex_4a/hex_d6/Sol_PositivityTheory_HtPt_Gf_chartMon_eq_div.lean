-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.chartMon_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:34:07.821984+00:00
-- url     : https://prove2.me/submissions/f32a1fa0-d48f-49aa-9482-6ba0e4e0cc27

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_2a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Bridge_weight_blockWeight_3721b3973afe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open GroundTheory.Heights₂.Heights.NumbersDVR (blockWeight bundleIdx pairProjCoord projCoord segreVec)
open GroundTheory.Heights₂.Heights.Bridge (isMultiHomog_iff weight_blockWeight)
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {o : Type} [CommRing o] [Algebra o Ω]
omit [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution {y : (Σ k, J k) → Ω} {s : ∀ k, J k} (hs : mseg y s ≠ 0) (a : K → ℤ) :
    chartMon y s a = aeval y (mon s fun k => (a k).toNat) / aeval y (mon s fun k => (-a k).toNat) := by
  rw [aeval_mon, aeval_mon, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (Finset.prod_ne_zero_iff.1 hs k (Finset.mem_univ k))]
  congr 1
  omega
end PositivityTheory.HtPt.Gf
