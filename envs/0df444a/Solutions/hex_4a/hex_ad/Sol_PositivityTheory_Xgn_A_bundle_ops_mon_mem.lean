-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.mon_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:47.148132+00:00
-- url     : https://prove2.me/submissions/1acbe4eb-f9d5-4355-a74a-29a478925da1

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
import Theorems.hex_97.hex_29.Thm_PositivityTheory_Xgn_A_bundle_ops_chart_le_loc
import Theorems.hex_a4.hex_5e.Thm_PositivityTheory_Xgn_A_bundle_ops_coord_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_bundle_ops
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K]
  {ι : K → Type} (x : (Σ k, ι k) → Ω)
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution [DecidableEq K] (s t : ∀ k, ι k) (hs : mseg x s ≠ 0) (ht : mseg x t ≠ 0) (a : K → ℤ) :
    chartMon x s a / chartMon x t a ∈ loc (chartRing O (mseg x) t) _ (div_mem x s t) := by
  simp only [chartMon]
  rw [← Finset.prod_div_distrib]
  refine prod_mem fun k _ => ?_
  rw [← div_zpow]
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (a k)
  · rw [hn, zpow_natCast]
    have h : x ⟨k, s k⟩ / x ⟨k, t k⟩ ∈ loc (chartRing O (mseg x) t) _ (div_mem x s t) :=
      ⟨0, by simpa using coord_mem (O := O) x s t ht k⟩
    exact pow_mem h n
  · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    exact pow_mem (chart_le_loc x s t hs (coord_mem x t s hs k)) n
end PositivityTheory.Xgn.A_bundle_ops
