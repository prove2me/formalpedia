-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.natCast_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:06:53.920749+00:00
-- url     : https://prove2.me/submissions/a78af066-9c8c-4f40-b7f6-77ea23e7cdfa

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
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution {R : Type} [CommRing R] {W : Ideal R} (hW : W ≠ ⊤) {p n : ℕ} [hp : Fact p.Prime]
    (h : (p : R) ∈ W) (hn : ¬ p ∣ n) : (n : R) ∉ W := by
  intro hm
  have hc : IsCoprime (p : R) (n : R) := ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn).cast
  obtain ⟨a, b, e⟩ := hc
  exact hW ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (W.mul_mem_left _ h) (W.mul_mem_left _ hm)))
end PositivityTheory.HtPt.Gf
