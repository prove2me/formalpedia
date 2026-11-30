-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.round_of_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:15:19.546296+00:00
-- url     : https://prove2.me/submissions/44c8e91f-9ec9-4ef3-b5b8-61c0907ab356

import Definitions.hex_8c.hex_f2.Def_Formalism_SizeWindowBrackets_SlopesFromSizeAndCount
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Definitions.hex_bd.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SecondPriceSumWeightsUncovered
import Definitions.hex_1a.hex_e7.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsOrthonormalFrameComplement
import Definitions.hex_e4.hex_62.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DisplayedInequalitySharpHalf
import Definitions.hex_88.hex_f8.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PSmall
import Definitions.hex_8d.hex_76.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LocalizationStructureHolds
import Definitions.hex_a7.hex_5f.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_ZetaNegReal
import Definitions.hex_11.hex_58.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChiEightNoRealZeroHypothesis
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Theorems.hex_ba.hex_5c.Thm_Formalism_LFunctionChainParameters_LChain6_ramE_one_le
import Theorems.hex_ee.hex_3c.Thm_Formalism_LFunctionChainParameters_CosetIndexLemmas_rounding_rd_holds
import Theorems.hex_4d.hex_eb.Thm_Formalism_LFunctionChainParameters_LChain2_lE_nonneg
import Theorems.hex_83.hex_e2.Thm_Formalism_LFunctionChainParameters_LChain2_ramE_pos
import Theorems.hex_5d.hex_b6.Thm_Formalism_LFunctionChainParameters_LChain2_unit_rule_over_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix IsDedekindDomain
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain6
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2 Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LBr2 Formalism.LFunctionChainParameters.LBrDiv Formalism.LFunctionChainParameters.SectionsFourToSixTransfer
namespace Formalism.LFunctionChainParameters.LChain6
theorem _root_.solution : RoundOfFloor := by
  classical
  intro I m F u g₁ g₂ Xpp hX hcl hσ h0 hg1 hg2 hT
  have hdiff : ∀ w ∈ F.S, 0 ≤ F.sgw u w - F.sgR u w ∧ F.sgw u w - F.sgR u w ≤ 1 := by
    intro w hw
    have he := ramE_pos w
    have he1 := ramE_one_le w
    have h1 : ((F.σ u w : ℤ) : ℝ) ≤ ramE w * F.sgw u w := by rw [hσ w hw]; exact Int.floor_le _
    have h2 : ramE w * F.sgw u w < ((F.σ u w : ℤ) : ℝ) + 1 := by rw [hσ w hw]; exact Int.lt_floor_add_one _
    have h3 : F.sgR u w = ((F.σ u w : ℤ) : ℝ) / ramE w := rfl
    rw [h3]
    constructor
    · rw [sub_nonneg, div_le_iff₀ he]; linarith
    · have : F.sgw u w - 1 ≤ ((F.σ u w : ℤ) : ℝ) / ramE w := by rw [le_div_iff₀ he]; nlinarith
      linarith
  refine ⟨fun w hw => by linarith [(hdiff w hw).1], ?_⟩
  refine CosetIndexLemmas.rounding_rd_holds (slopeLatticeData.FinPl F.K) F.S prBelow lE (F.sgw u) (F.sgR u)
    (F.Pr.filter (fun p => (p : ℝ) ≤ Xpp ∨ p = g₁ ∨ p = g₂ ∨ p = F.T u)) Xpp g₁ g₂ (F.T u)
    (fun w _ => lE_nonneg w) ?_ (fun w hw => (hdiff w hw).2) ?_ ?_ hX hg1 hg2 hT
  · intro p hp
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).1
    exact (unit_rule_over_places F.K).2 F.S _ ((unit_rule_over_places F.K).1 w0).1 (fun w' hw' => hcl w0 hw0 w' hw')
  · intro w hw hn
    have hPr : prBelow w ∈ F.Pr := Finset.mem_image_of_mem _ hw
    have hn' : ¬ ((prBelow w : ℝ) ≤ Xpp ∨ prBelow w = g₁ ∨ prBelow w = g₂ ∨ prBelow w = F.T u) :=
      fun h => hn (Finset.mem_filter.2 ⟨hPr, h⟩)
    simp only [not_or, not_le] at hn'
    have hz := h0 w hw hn'.1 hn'.2.1 hn'.2.2.1 hn'.2.2.2
    have hs : F.σ u w = 0 := by rw [hσ w hw, hz]; simp
    have h3 : F.sgR u w = ((F.σ u w : ℤ) : ℝ) / ramE w := rfl
    rw [h3, hs, hz]; simp
  · intro p hp
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).1
    exact ⟨((unit_rule_over_places F.K).1 w0).1, (Finset.mem_filter.1 hp).2⟩
end Formalism.LFunctionChainParameters.LChain6
