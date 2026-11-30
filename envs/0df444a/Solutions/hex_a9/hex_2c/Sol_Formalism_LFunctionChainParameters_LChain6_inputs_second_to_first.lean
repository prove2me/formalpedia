-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.inputs_second_to_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:39:46.694478+00:00
-- url     : https://prove2.me/submissions/09cfb7f2-9c81-4259-8df1-1a1e07a0fe4c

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
import Theorems.hex_73.hex_7c.Thm_Formalism_LFunctionChainParameters_LChain6_round_of_floor
import Theorems.hex_84.hex_bf.Thm_Formalism_LFunctionChainParameters_LChain6_slopes_from_size_and_count
import Theorems.hex_df.hex_77.Thm_Formalism_LFunctionChainParameters_LChain6_level_of_count
import Theorems.hex_aa.hex_28.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_parameter_definitions
import Theorems.hex_1a.hex_9f.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_index_to_lambda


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
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
namespace Formalism.LFunctionChainParameters.LChain6
theorem _root_.solution : Inputs6bTo6a (H := H) (W := W) (m := m) := by
  intro D ell G C N TT T2 a w Fm Rw O η θ eK K logOm C0 cZ cL cE5 c5 g₁ g₂
    ⟨h1, hPl, hMx, hc28, h4, h5, hDiv, hS4, hS5, ⟨hT5, hlam⟩, hLev, ⟨hg1, hg2, hmL⟩, h8, h9, h10, h11, h12⟩
  have hE0 := h9.1
  have hb : 1 ≤ bTx G.x G.ε := hE0.2.2.2.1
  have hXpp : 0 ≤ XppH H G := hE0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hSl, hCt, hUp⟩ := slopes_from_size_and_count (mkData G C.cHH D ell N TT T2 a w Fm) C cZ cL cE5 c5 O.Sc O.LZ O.Gam O.X O.bN
    hS4 hS5
  have hLv := level_of_count (mkData G C.cHH D ell N TT T2 a w Fm) C cE5 c5 O.Gam O.X O.bN hS5 hLev rfl hb
  have hlogT : ∀ u0 (u : W u0), Real.log ((Fm u0).T u : ℝ) ≤ XppH H G := fun u0 u => le_trans (hUp u0 u) hmL
  have hRd : ∀ u0 (u : W u0), (∀ w ∈ (Fm u0).S, (Fm u0).sgR u w ≤ (Fm u0).sgw u w) ∧
      (Fm u0).Rd u ≤ (2 * Real.log 4 + 6) * XppH H G := fun u0 u =>
    round_of_floor (W u0) m (Fm u0) u g₁ g₂ (XppH H G) hXpp (hPl u0).2.2.2.1
      ((hPl u0).2.2.2.2.2 u).2.2.2.2.2.2.2.2.2.2.2.2.2.1 ((hPl u0).2.2.2.2.2 u).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hg1 hg2
      (hlogT u0 u)
  refine ⟨h1, fun u0 => ?_, ⟨by linarith, by linarith, fun u0 u => ⟨?_, ?_⟩⟩, h4, h5, hDiv, hCt, hSl, h8, h9, h10, h11, h12⟩
  · obtain ⟨p1, p2, p3, p4, p5, pu⟩ := hPl u0
    refine ⟨p1, p2, p3, p4, p5, fun u => ?_⟩
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, -, -, q16⟩ := pu u
    exact ⟨q1, q2, q3, q4, q5, q6, q7, (hLv u0 u).1, q8, q9, q10, q11, q12, q13, (hRd u0 u).1, q16, hMx u0 u, (hLv u0 u).2.1⟩
  · have h := index_to_lambda (mkData G C.cHH D ell N TT T2 a w Fm) O.aM (O.VV u0 u) O.Wt O.bt hT5
    rw [(construct_parameter_definitions H W m G C.cHH D ell N TT T2 a w Fm).2.2.2.2.2.2] at h
    exact le_trans (hlam u0 u) h
  · have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    calc (Fm u0).Rd u ≤ (2 * Real.log 4 + 6) * XppH H G := (hRd u0 u).2
      _ ≤ C.cSl1 * XppH H G := mul_le_mul_of_nonneg_right (by linarith) hXpp
end Formalism.LFunctionChainParameters.LChain6
