-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.deF_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:14.645118+00:00
-- url     : https://prove2.me/submissions/c9853839-b893-4b51-868f-42392990de5f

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
import Theorems.hex_e2.hex_40.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_defect_bound_alt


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
theorem _root_.solution {I : Type} [Fintype I] {m : ℕ} (F : Fam I m) (f : ℕ) (T0 : ℝ) (hT0 : 0 < T0)
    (h : ∀ u, F.du u = F.dM u * (1 - 1 / ((F.T u : ℝ) - 1)) ^ f ∧ 2 ≤ (F.T u : ℝ) ∧ T0 ≤ (F.T u : ℝ))
    (hpos : 0 < MatrixLatticeEstimates.RsG F.ιf) :
    0 ≤ F.deF ∧ F.deF ≤ 2 * (f : ℝ) / T0 ∧
      ∑ u, ((Fintype.card (F.ιf u) : ℝ) - (Fintype.card (F.ι u) : ℝ)) ≤ F.deF * MatrixLatticeEstimates.RsG F.ιf := by
  have hu : ∀ u, F.du u ≤ F.dM u ∧ (1 - 2 * (f : ℝ) / T0) * F.dM u ≤ F.du u := by
    intro u
    obtain ⟨h1, h2, h3⟩ := h u
    have hdM : 0 ≤ F.dM u := Nat.cast_nonneg _
    have hb0 : 0 ≤ 1 - 1 / ((F.T u : ℝ) - 1) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hb1 : 1 - 1 / ((F.T u : ℝ) - 1) ≤ 1 := by
      have : 0 ≤ 1 / ((F.T u : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    have hp1 : (1 - 1 / ((F.T u : ℝ) - 1)) ^ f ≤ 1 := pow_le_one₀ hb0 hb1
    have hdef := defect_bound_alt f (F.T u : ℝ) h2
    have hq : 2 * (f : ℝ) / (F.T u : ℝ) ≤ 2 * (f : ℝ) / T0 :=
      div_le_div_of_nonneg_left (by positivity) hT0 h3
    rw [h1]
    constructor
    · nlinarith
    · have : 1 - 2 * (f : ℝ) / T0 ≤ (1 - 1 / ((F.T u : ℝ) - 1)) ^ f := by linarith
      nlinarith
  have hle : MatrixLatticeEstimates.RsG F.ι ≤ MatrixLatticeEstimates.RsG F.ιf := Finset.sum_le_sum fun u _ => (hu u).1
  have hge : (1 - 2 * (f : ℝ) / T0) * MatrixLatticeEstimates.RsG F.ιf ≤ MatrixLatticeEstimates.RsG F.ι := by
    unfold MatrixLatticeEstimates.RsG
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => (hu u).2
  refine ⟨?_, ?_, ?_⟩
  · unfold Fam.deF
    rw [sub_nonneg, div_le_one hpos]; exact hle
  · unfold Fam.deF
    have : 1 - 2 * (f : ℝ) / T0 ≤ MatrixLatticeEstimates.RsG F.ι / MatrixLatticeEstimates.RsG F.ιf := by rw [le_div_iff₀ hpos]; exact hge
    linarith
  · unfold Fam.deF
    rw [Finset.sum_sub_distrib, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    exact le_refl _
end Formalism.LFunctionChainParameters.LChain6
