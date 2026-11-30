-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.chain_analytic_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:47.095056+00:00
-- url     : https://prove2.me/submissions/3b515f46-b6dc-495a-bd13-9531f37dc323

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
import Theorems.hex_5d.hex_ff.Thm_Formalism_LFunctionChainParameters_LChain6_analytic_first_to_lattice_discriminant
import Theorems.hex_4b.hex_a7.Thm_Formalism_LFunctionChainParameters_LChain6_analytic_second_to_first
import Theorems.hex_80.hex_0d.Thm_Formalism_LFunctionChainParameters_LChain6_analytic_third_to_second
import Theorems.hex_ee.hex_36.Thm_Formalism_LFunctionChainParameters_LChain6_analytic_to_third
import Theorems.hex_f0.hex_80.Thm_Formalism_LFunctionChainParameters_LChain6_log_ne_bound
import Theorems.hex_7b.hex_8d.Thm_Formalism_LFunctionChainParameters_LChain6_no_real_zero_small
import Theorems.hex_e9.hex_ac.Thm_Formalism_LFunctionChainParameters_LBr2_analytic_input_conditional
import Theorems.hex_1a.hex_7a.Thm_Formalism_LFunctionChainParameters_LChain2_first_variant_reduction
import Theorems.hex_bf.hex_7e.Thm_Formalism_LFunctionChainParameters_LChain2_lattice_complete_reduction
import Theorems.hex_e4.hex_50.Thm_Formalism_LFunctionChainParameters_LChain2_lattice_discriminant_reduction
import Theorems.hex_a7.hex_6f.Thm_Formalism_LFunctionChainParameters_LChain2_lattice_reduction_to_first_variant
import Theorems.hex_b6.hex_b8.Thm_Formalism_LFunctionChainParameters_LChain_chain_at_alt
import Theorems.hex_98.hex_e0.Thm_Formalism_LFunctionChainParameters_LChain_x_large_eventually
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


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
theorem _root_.solution : Chain6At := by
  intro h8
  obtain ⟨c', hc', hHA⟩ := analytic_input_conditional (no_real_zero_small h8) log_ne_bound
  obtain ⟨Cord, hC0, hC2⟩ := lattice_complete_reduction
  obtain ⟨Cd, -, hAt⟩ := chain_at_alt
  refine ⟨Cord, hC0, fun eD eL A K cHH eK CL eW KW ε hε hε4 hA => ?_⟩
  obtain ⟨x1, h1⟩ := analytic_to_third ε A c' K cHH eK hε hε4 hA hc'
  obtain ⟨x2, h2⟩ := analytic_first_to_lattice_discriminant c' hHA ε A hε hA
  obtain ⟨x3, h3⟩ := hC2 ε eW KW hε hε4
  obtain ⟨x4, h4⟩ := x_large_eventually K cHH eK Cd CL ε hε
  refine ⟨max x1 (max x2 (max x3 x4)), fun x hx hCore => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hxa := le_trans (le_max_right _ _) hx
  have hx2 : x2 ≤ x := le_trans (le_max_left _ _) hxa
  have hxb := le_trans (le_max_right _ _) hxa
  have hx3 : x3 ≤ x := le_trans (le_max_left _ _) hxb
  have hx4 : x4 ≤ x := le_trans (le_max_right _ _) hxb
  have c6c := h1 Cord eD eL CL eW KW x hx1 hCore
  have c6a := analytic_second_to_first _ _ _ _ _ _ _ _ _ _ _ _ _ (analytic_third_to_second _ _ _ _ _ _ _ _ _ _ _ _ _ c6c)
  have c2d := h2 Cord eD eL K cHH eK CL eW KW x hx2 c6a
  have c2 := h3 eD eL K cHH eK CL x hx3 (lattice_discriminant_reduction _ _ _ _ _ _ _ _ _ _ _ c2d)
  have c0 := first_variant_reduction _ _ _ _ _ _ _ _ (lattice_reduction_to_first_variant _ _ _ _ _ _ _ _ c2)
  exact hAt eD eL ε x ⟨K, cHH, eK, CL, c0, h4 x hx4⟩
end Formalism.LFunctionChainParameters.LChain6
