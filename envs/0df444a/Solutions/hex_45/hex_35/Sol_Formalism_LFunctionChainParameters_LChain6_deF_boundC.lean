-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.deF_boundC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:21:42.658729+00:00
-- url     : https://prove2.me/submissions/121035d6-c650-4dc4-bee9-bafd2ea6a7ab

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
import Theorems.hex_85.hex_3f.Thm_Formalism_LFunctionChainParameters_LChain6_deF_bound
import Theorems.hex_2a.hex_af.Thm_Formalism_LFunctionChainParameters_LChain6_rsG_fin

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
theorem _root_.solution {I : Type} [Fintype I] {m : ℕ} (F : FamC I m) (f : ℕ) (T0 : ℝ) (hT0 : 0 < T0)
    (h : ∀ u, F.toFam.du u = F.toFam.dM u * (1 - 1 / ((F.T u : ℝ) - 1)) ^ f ∧ 2 ≤ (F.T u : ℝ) ∧ T0 ≤ (F.T u : ℝ))
    (hpos : 0 < HilbertSchmidtNormSquare.Rs F.d) :
    0 ≤ F.toFam.deF ∧ F.toFam.deF ≤ 2 * (f : ℝ) / T0 ∧
      ∑ u, ((F.d u : ℝ) - (F.r u : ℝ)) ≤ F.toFam.deF * HilbertSchmidtNormSquare.Rs F.d := by
  have hR : MatrixLatticeEstimates.RsG F.toFam.ιf = HilbertSchmidtNormSquare.Rs F.d := rsG_fin F.d
  have h0 := deF_bound F.toFam f T0 hT0 h (by rw [hR]; exact hpos)
  refine ⟨h0.1, h0.2.1, ?_⟩
  have h3 := h0.2.2
  rw [hR] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) h3
  have e1 : (Fintype.card (F.toFam.ιf u) : ℝ) = (F.d u : ℝ) := by
    show ((Fintype.card (Fin (F.d u)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  have e2 : (Fintype.card (F.toFam.ι u) : ℝ) = (F.r u : ℝ) := by
    show ((Fintype.card (Fin (F.r u)) : ℕ) : ℝ) = _
    rw [Fintype.card_fin]
  rw [e1, e2]
end Formalism.LFunctionChainParameters.LChain6
