-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.ev_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:36.208712+00:00
-- url     : https://prove2.me/submissions/53f18d24-6de4-4802-a723-9f87dd9ef80c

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
import Theorems.hex_cc.hex_af.Thm_Formalism_LFunctionChainParameters_LChain2_lattice_completion
import Theorems.hex_30.hex_af.Thm_Formalism_LFunctionChainParameters_LChain2_ev_prime
import Theorems.hex_22.hex_78.Thm_Formalism_LFunctionChainParameters_LChain2_ev_errW
import Theorems.hex_c0.hex_83.Thm_Formalism_LFunctionChainParameters_LChain2_ev_levelW
import Theorems.hex_33.hex_c8.Thm_Formalism_LFunctionChainParameters_LChain2_ev_topW
import Theorems.hex_d8.hex_5e.Thm_Formalism_LFunctionChainParameters_LChain_Model_fPl_eq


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
open Formalism.LFunctionChainParameters.ProjectiveLineModels (stdLat inclMat)
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution (ε x : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h48 : 48 ≤ x) (hlx : 4 ≤ Real.log x)
    (h24 : x ^ (24 : ℝ) ≤ Real.exp (x ^ ε)) (hF : ModelText.FamAt ε x) :
    Chain2aCoreNoAnalytic 1 1 4 1 15 ε x := by
  obtain ⟨n, i, m, TT, T2, s1, s2, s3, s4, s5, s6, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hF
  have hx0 : 0 < x := by linarith only [h48]
  have hx1 : 1 ≤ x := by linarith only [h48]
  have hb0 : 0 < bTx x ε := Real.exp_pos _
  have hlogb : Real.log (bTx x ε) = x ^ ε := Real.log_exp _
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := le_trans (Real.one_le_rpow hx1 (by linarith only [hε1])) s3
  have hm1 : 1 ≤ m := by exact_mod_cast hm1r
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h; rw [h] at hm1r; norm_num at hm1r
  have hf1 : 1 ≤ (PhiSet (H := ZMod n)).card := phi_card_pos
  have hf2n : ((PhiSet (H := ZMod n)).card : ℝ) = 2 * (n : ℝ) := by
    have := Model.fPl_eq (H := ZMod n)
    rw [ZMod.card] at this
    exact this
  have hn10 : (n : ℝ) ≤ 2 * x ^ (10 : ℕ) := by
    have h1 : x ^ (2 + 8 * ε) ≤ x ^ ((10 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε1])
    rw [Real.rpow_natCast] at h1
    linarith only [h1, s2]
  have hE : 100 * ((PhiSet (H := ZMod n)).card : ℝ) ^ 2 * x ^ 2 ≤ bTx x ε := by
    rw [hf2n]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have h1 : (2 * (n : ℝ)) ^ 2 ≤ (4 * x ^ 10) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hn10]) 2
    have h2 : x ^ (24 : ℝ) = x ^ (24 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    have h3 : (1600 : ℝ) ≤ x ^ 2 := by nlinarith only [h48]
    calc 100 * (2 * (n : ℝ)) ^ 2 * x ^ 2 ≤ 100 * (4 * x ^ 10) ^ 2 * x ^ 2 := by gcongr
      _ = 1600 * x ^ 22 := by ring
      _ ≤ x ^ 2 * x ^ 22 := by gcongr
      _ = x ^ (24 : ℕ) := by ring
      _ ≤ bTx x ε := by rw [← h2]; exact h24
  obtain ⟨T, hTp, hT4, hT18, hTlev, hTb⟩ := ev_prime _ x (bTx x ε) hf1 hx1 hE
  have hT0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTp.pos
  have hlogT : Real.log (T : ℝ) ≤ 4 * x ^ ε := by
    have := Real.log_le_log hT0 hTb
    rw [Real.log_pow, hlogb] at this
    exact_mod_cast this
  obtain ⟨lg, hlg⟩ : ∃ lg : ℝ, lg = Real.log (T : ℝ) / (m : ℝ) - (Real.log 2 + x ^ ε) := ⟨_, rfl⟩
  have hmlg : (m : ℝ) * lg = Real.log (T : ℝ) - (m : ℝ) * (Real.log 2 + x ^ ε) := by
    rw [hlg]; field_simp
  have w8 : x * (m : ℝ) ≤ ModelText.kTx x ε := g3.1.2.2.2.2.2.2.2.1
  have w10 : 1 ≤ ModelText.kTx x ε := g3.1.2.2.2.2.2.2.2.2.2.1
  have w15 : 0 ≤ Real.log (aTx x ε) + x ^ (ε / 3) := g3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w18 : ModelText.kTx x ε * bpTx x ε ≤ aTx x ε := g3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk0 : 0 < ModelText.kTx x ε := lt_of_lt_of_le one_pos w10
  have z1 : 0 ≤ ModelText.etaTx x ε := g5.1
  have z3 : 0 < bpTx x ε := g5.2.2.1
  have hk_x : x ≤ ModelText.kTx x ε := by
    have h7 : x * 1 ≤ x * (m : ℝ) := mul_le_mul_of_nonneg_left hm1r hx0.le
    linarith only [h7, w8]
  have hbpb : bpTx x ε ≤ bTx x ε := by
    have h1 : x * bpTx x ε ≤ x * bTx x ε := le_trans (mul_le_mul_of_nonneg_right hk_x z3.le) w18
    exact le_of_mul_le_mul_left h1 hx0
  have heta : ModelText.etaTx x ε + 1 ≤ bTx x ε := by
    have h6 : 6 * fPl (ZMod n) * (x + 1) * (ModelText.etaTx x ε + 1) ≤ bTx x ε / x := g6.2
    have hfp : 1 ≤ fPl (ZMod n) := by
      show (1 : ℝ) ≤ ((PhiSet (H := ZMod n)).card : ℝ)
      exact_mod_cast hf1
    have hc : 1 ≤ 6 * fPl (ZMod n) * (x + 1) := by nlinarith only [hfp, hx1]
    have h1 : ModelText.etaTx x ε + 1 ≤ 6 * fPl (ZMod n) * (x + 1) * (ModelText.etaTx x ε + 1) :=
      le_mul_of_one_le_left (by linarith only [z1]) hc
    have h2 : bTx x ε / x ≤ bTx x ε := div_le_self hb0.le hx1
    linarith only [h6, h1, h2]
  have hSigns : CompletionSigns (evG x ε lg) evC 1 m := by
    refine ⟨hx1, hε0, w10, w15, Real.pi_pos, hm1, ?_, ?_, ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
    · show x ^ (-(1 : ℝ)) ≤ 1 / 20
      rw [Real.rpow_neg_one, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h48])
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [evC]
    · show (0 : ℝ) ≤ 1 / 4
      norm_num
  have hLevel := ev_levelW x ε lg m T TT T2 h48 hm1 w15 hk0 g5.2.2.2.2.2.2.1 heta hbpb hTp hT4 hT18 hTlev hlogT hmlg
  have hTop := ev_topW x ε lg m T (ModelText.NF (ZMod n) x ε) TT T2 h48 hlx w15 hk0 hmlg
  let _ : StarRing (CyclotomicField 3 ℚ) := starRingOfComm
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsTotallyComplex (CyclotomicField 3 ℚ) :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) (CyclotomicField 3 ℚ) (by norm_num)
  obtain ⟨v0⟩ : Nonempty (InfinitePlace (CyclotomicField 3 ℚ)) := inferInstance
  obtain ⟨Mw, Fm, hM0, hM1, -, hL, hLoss⟩ := lattice_completion (CyclotomicField 3 ℚ) v0 (ZMod n) Model.DA
    (fun _ => 0) (ModelText.NF (ZMod n) x ε) TT T2 m (fun _ => aTx x ε) (ModelText.wF x ε m TT T2) (evG x ε lg) evC 1
    (fun _ => T) hSigns hLevel hTop
  have hMx : (Mw : ℝ) < x + 1 := by
    have h : (Mw : ℝ) < x ^ (1 : ℝ) + 1 := hM1
    rwa [Real.rpow_one] at h
  exact ⟨ZMod n, inferInstance, inferInstance, inferInstance, fun _ => Fin Mw, inferInstance, fun _ => ⟨⟨0, hM0⟩⟩, m,
    Model.DA, fun _ => 0, evG x ε lg, evC, 1, ModelText.NF (ZMod n) x ε, TT, T2, fun _ => aTx x ε,
    ModelText.wF x ε m TT T2, Fm, ModelText.etaTx x ε, ModelText.thTx x ε, rfl, rfl, le_rfl, le_rfl, le_rfl, g1, hL,
    ev_errW x ε lg m _ Mw TT T2 Fm h48 g3 hM0 hMx, g5, Real.exp_pos _, g6, g7, hLoss⟩
end Formalism.LFunctionChainParameters.LChain2
