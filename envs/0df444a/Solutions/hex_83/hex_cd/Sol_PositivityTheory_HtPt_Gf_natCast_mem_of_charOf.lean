-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.natCast_mem_of_charOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:34:09.58428+00:00
-- url     : https://prove2.me/submissions/17a310df-4e83-424d-a5cc-52b1fdac6070

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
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
omit [Fintype K] [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution {W : Ideal (MRing J)} {p : ℕ} (h : charOf W = p) : (p : MRing J) ∈ W := by
  have h1 := Submodule.IsPrincipal.generator_mem (W.comap (C : ℤ →+* MRing J))
  have h2 : (p : ℤ) ∈ W.comap (C : ℤ →+* MRing J) := by
    rw [← h, charOf]
    rcases Int.natAbs_eq (Submodule.IsPrincipal.generator (W.comap (C : ℤ →+* MRing J))) with e | e
    · rw [← e]; exact h1
    · rw [← neg_mem_iff, ← e]; exact h1
  simpa using h2
end PositivityTheory.HtPt.Gf
