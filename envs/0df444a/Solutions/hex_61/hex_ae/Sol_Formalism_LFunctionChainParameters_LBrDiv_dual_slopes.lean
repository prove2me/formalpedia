-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBrDiv.dual_slopes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:13:06.811962+00:00
-- url     : https://prove2.me/submissions/e9e8c7c0-6f1a-4c13-bd18-fe608b1b357f

import Definitions.hex_6d.hex_b0.Def_Formalism_SizeWindowBrackets_SBrDiv
import Definitions.hex_60.hex_fb.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LevelOfCongruence
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_a1.hex_0a.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PBrDiv
import Theorems.hex_a2.hex_81.Thm_Formalism_LFunctionChainParameters_LBrDiv_ne_bot_of_span
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_d1.hex_f9.Thm_Formalism_HN_dual_polygon_identity
import Theorems.hex_24.hex_1f.Thm_Formalism_HN_size_maximal_slope


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBrDiv
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBrDiv
theorem _root_.solution : DualSlopes := by
  intro K V ι _ _ _ _ _ _ _ _ _ _ _ b X hX A hA hsp
  obtain ⟨dfg, dsp, _, dsize, dleast, dlargest, _⟩ := dual_polygon_identity K V ι b X hX A hA hsp
  have hX' := Formalism.HN.DualPolygon.dualFrame_unit X hX
  have hA0 : A ≠ ⊥ := ne_bot_of_span b A hsp
  have hD0 : dualLat A ≠ ⊥ := ne_bot_of_span b.dualBasis (dualLat A) dsp
  obtain ⟨_, a2, _, a4, a5, _⟩ := size_maximal_slope K V ι b X hX A hA hA0
  obtain ⟨_, d2, _, d4, d5, _⟩ :=
    size_maximal_slope K (Module.Dual K V) ι b.dualBasis (dualFrame X) hX' (dualLat A) dfg hD0
  refine ⟨?_, ?_, ?_⟩
  · rw [d2, a2, dsize, Real.log_inv]
    ring
  · rw [d5, a4, ← Real.exp_neg] at dlargest
    have h := Real.exp_injective dlargest
    unfold muMinDef muMaxDef
    have e : logDisc K / (2 * (Module.finrank ℚ K : ℝ)) = logDisc K / (Module.finrank ℚ K : ℝ) / 2 := by ring
    rw [e] at h
    linarith
  · rw [d4, a5, ← Real.exp_neg] at dleast
    have h := Real.exp_injective dleast
    unfold muMinDef muMaxDef
    have e : logDisc K / (2 * (Module.finrank ℚ K : ℝ)) = logDisc K / (Module.finrank ℚ K : ℝ) / 2 := by ring
    rw [e] at h
    linarith
end Formalism.LFunctionChainParameters.LBrDiv
