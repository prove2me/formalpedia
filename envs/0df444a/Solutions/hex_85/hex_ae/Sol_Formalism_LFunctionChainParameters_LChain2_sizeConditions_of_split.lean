-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.sizeConditions_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:28:01.397052+00:00
-- url     : https://prove2.me/submissions/d380b360-7930-4764-b8be-3ed7e4abe768

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_5b.hex_f2.Thm_Formalism_LFunctionChainParameters_LChain2_phi_card_pos
import Theorems.hex_44.hex_9c.Thm_Formalism_LFunctionChainParameters_LChain2_slopes_of_places
import Theorems.hex_6b.hex_b9.Thm_Formalism_LFunctionChainParameters_LChain2_slope_inequality_of_family
import Theorems.hex_96.hex_a1.Thm_Formalism_LFunctionChainParameters_LChain2_ranks_of_places
import Theorems.hex_5b.hex_fc.Thm_Formalism_LFunctionChainParameters_MatrixLatticeEstimates_slope_le_max_slope
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
variable [∀ u0, Nonempty (W u0)]
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : HidaSettingOfHyp (H := H) (W := W) (m := m) := by
  intro D ell G C cT N TT T2 a w Fm η θ eK K CL
  rintro ⟨hLat, hPl, hSz, hv, hd, heB, hDIV, hE, hHC, hCnt, hSl, hHH, hFP, hWin, hRest, hCost, hSize⟩
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
    w23, w24, w25, w26, w27, wC⟩, wEta⟩ := hWin
  have hx1 : (1 : ℝ) ≤ G.x := w1
  have hx : 0 < G.x := by linarith
  have hε : 0 < G.ε := w2
  have hk : 0 < G.k := lt_of_lt_of_le one_pos w10
  have hb : 0 < bTx G.x G.ε := Real.exp_pos _
  have hb2 : 2 ≤ bTx G.x G.ε ^ 2 := by
    have h1 : 1 ≤ G.x ^ G.ε := Real.one_le_rpow hx1 hε.le
    have h2 : 2 ≤ bTx G.x G.ε := by
      have := Real.add_one_le_exp (G.x ^ G.ε)
      unfold bTx
      linarith
    nlinarith
  have hf : (1 : ℝ) ≤ ((PhiSet (H := H)).card : ℝ) := by exact_mod_cast phi_card_pos (H := H)
  have hSet : (mkData G C.cHH D ell N TT T2 a w Fm).HidaSetting C := by
    refine ⟨hx, hb, (mul_pos hx hb).le, w17, hk, hv, phi_card_pos, fun t => (w21 t).1, ?_, hd, ?_, ?_,
      by linarith [hSz.1], by linarith [show G.delBar ≤ 1 / 2 from w25], w26, w27, heB⟩
    · intro u0 j ρ
      exact hRest.1.2.2.2.2.2.2.1.1 u0 j _ (Finset.mem_filter.1 (ePhi ρ).2).2
    · intro u0 u
      have := (hPl u0).2.2.2.2.2 u
      have hT4 : 4 * ((PhiSet (H := H)).card : ℝ) ≤ ((Fm u0).T u : ℝ) := this.2.2.2.2.2.2.2.1
      show (0 : ℝ) < ((Fm u0).T u : ℝ)
      linarith
    · intro u0 u
      have hG := (hLat u0).1
      exact MatrixLatticeEstimates.slope_le_max_slope ((Fm u0).b u) ((Fm u0).X u) (hG.2.1 u) ((Fm u0).N' u)
        (hG.2.2.2.2.2.2.1 u) (hG.2.2.2.2.2.2.2.1 u) (Nat.cast_pos.1 (hd u0 u))
  refine ⟨hSet, ?_, ?_, ?_, ?_⟩
  · exact slopes_of_places G C cT D ell N TT T2 a w Fm hx hk (fun u0 u v => (hLat u0).1.2.1 u v) hd hPl hSz
  · exact slope_inequality_of_family G C.cHH D ell N TT T2 a w Fm hLat
      (fun u0 u => ranks_of_places _ (Fm u0) _ _ phi_card_pos hb2 (hd u0) (hPl u0) u)
  · intro u0
    exact ⟨hHH u0, mul_pos (Real.rpow_pos_of_pos hx _) hb, le_refl _⟩
  · intro u0
    obtain ⟨f1, f2, f3⟩ := hFP u0
    obtain ⟨hG, -, -, -, -, hsg, -, -, -, -, -, he0, -⟩ := hLat u0
    refine ⟨hG.2.2.2.2.2.2.2.2.2.2.2.1, f1, ?_, f2, ?_, f3⟩
    · show 0 ≤ 5 * sgX G C.cHH + 3 * Real.sqrt (Fm u0).deF
      have := Real.sqrt_nonneg (Fm u0).deF
      linarith
    · show 0 ≤ 2 * (Fm u0).e0
      linarith
end Formalism.LFunctionChainParameters.LChain2
