-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.inputs_fourth_to_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:13:41.376823+00:00
-- url     : https://prove2.me/submissions/c80abdc3-c977-4e73-8a52-bd4e489d85f7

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
import Theorems.hex_df.hex_77.Thm_Formalism_LFunctionChainParameters_LChain6_level_of_count
import Theorems.hex_f7.hex_6b.Thm_Formalism_LFunctionChainParameters_LChain6_ev_auxiliary
import Theorems.hex_23.hex_e9.Thm_Formalism_LFunctionChainParameters_LChain6_latIn_of_trace
import Theorems.hex_2f.hex_57.Thm_Formalism_LFunctionChainParameters_LChain6_words_of_count
import Theorems.hex_45.hex_35.Thm_Formalism_LFunctionChainParameters_LChain6_deF_boundC
import Theorems.hex_cb.hex_1e.Thm_Formalism_LFunctionChainParameters_CosetIndexLemmas_deletion_eventual_holds
import Theorems.hex_cc.hex_6c.Thm_Formalism_LFunctionChainParameters_CosetIndexLemmas_round_window_eventual
import Theorems.hex_82.hex_01.Thm_Formalism_LFunctionChainParameters_CosetIndexLemmas_sigma_window_eventual
import Theorems.hex_74.hex_8e.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtUnitaryInvariance_wordCount_valid
import Theorems.hex_4a.hex_e1.Thm_Formalism_LFunctionChainParameters_HilbertSchmidtUnitaryInvariance_word_log_real
import Theorems.hex_aa.hex_28.Thm_Formalism_LFunctionChainParameters_LBrDiv_construct_parameter_definitions
import Theorems.hex_9c.hex_22.Thm_Formalism_LFunctionChainParameters_LBrDiv_threshold_constant_nonneg
import Theorems.hex_0e.hex_b9.Thm_Formalism_LFunctionChainParameters_LErr_text_sizes_windows
import Theorems.hex_d2.hex_cb.Thm_Formalism_LFunctionChainParameters_LSmall_node_sizes_explicit
import Theorems.hex_e0.hex_b4.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_r2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_c8.hex_83.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_exp_forty_eq
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6
import Theorems.hex_41.hex_c0.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_analytic_bounds_eventual
import Theorems.hex_fd.hex_33.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_text_key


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
set_option maxHeartbeats 1600000
namespace Formalism.LFunctionChainParameters.LChain6
theorem _root_.solution : Inputs6dTo6c := by
  intro ε A c' K cHH eK hε hε4 hA hc'
  obtain ⟨x1, h1⟩ := text_sizes_windows ε (|eK| + A + 2) hε
  obtain ⟨x2, h2⟩ := analytic_bounds_eventual ε (|eK| + A + 2) hε (by positivity)
  obtain ⟨x3, h3⟩ := CosetIndexLemmas.round_window_eventual ε (|K| + 1) hε (by positivity)
  obtain ⟨x4, h4⟩ := CosetIndexLemmas.sigma_window_eventual ε cHH 3 (A + 1) hε (by norm_num)
  obtain ⟨x5, h5⟩ := text_key ε (|eK| + A + 2) hε
  obtain ⟨x6, h6⟩ := ev_auxiliary ε A c' K cHH hε hε4 hc'
  obtain ⟨x7, h7⟩ := CosetIndexLemmas.deletion_eventual_holds ε hε
  refine ⟨max x1 (max x2 (max x3 (max x4 (max x5 (max x6 x7))))), fun x hx => ?_⟩
  have hx_1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hxa := le_trans (le_max_right _ _) hx
  have hx_2 : x2 ≤ x := le_trans (le_max_left _ _) hxa
  have hxb := le_trans (le_max_right _ _) hxa
  have hx_3 : x3 ≤ x := le_trans (le_max_left _ _) hxb
  have hxc := le_trans (le_max_right _ _) hxb
  have hx_4 : x4 ≤ x := le_trans (le_max_left _ _) hxc
  have hxd := le_trans (le_max_right _ _) hxc
  have hx_5 : x5 ≤ x := le_trans (le_max_left _ _) hxd
  have hxe := le_trans (le_max_right _ _) hxd
  have hx_6 : x6 ≤ x := le_trans (le_max_left _ _) hxe
  have hx_7 : x7 ≤ x := le_trans (le_max_right _ _) hxe
  intro H _ _ _ W _ m D ell k v C N TT T2 a w Fc Rw O η logOm C0 cZ cL cE5 c5 C0S κ off btH g₁ g₂ hn hv hlv hCB hc28 hcH1 hcH
    ⟨hTr, hPl, hSub, hr, hDiv, ⟨hZ, hcZ, hcL, hSc0, hSc, hLZ, hcS⟩,
      ⟨hEx, hUp, hVar, hLW, hGam, hGfk, hc50, hc56, hc53, hNode⟩, ⟨hC0S2, hRk⟩, ⟨haM, hWt, hbt, hlam⟩, hSz⟩
  obtain ⟨⟨hm1, hm2, hxm, heK0, hkK, hkn⟩, ⟨hTT, hT2⟩, hat, ⟨hη0, hη, hκ0, hκ, hoff, hbtw, hNW⟩, hcut, hword,
    ⟨hg1a, hg1b, hg2a, hg2b⟩⟩ := hSz
  obtain ⟨hx20, hE8, h6m, hKm, hbp4, hcost⟩ := h6 x hx_6
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxε1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le

  have hn1 : (1 : ℝ) ≤ (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn0 : (0 : ℝ) < (Fintype.card H : ℝ) := by linarith
  have hEA : A ≤ |eK| + A + 2 := by linarith [abs_nonneg eK]
  have hnE : (Fintype.card H : ℝ) ≤ x ^ (|eK| + A + 2) :=
    le_trans hn (Real.rpow_le_rpow_of_exponent_le hx1 hEA)
  have hfΦ : ((PhiSet (H := H)).card : ℝ) = 2 * (Fintype.card H : ℝ) :=
    (construct_parameter_definitions H W m (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w
      (fun u0 => (Fc u0).toFam)).2.2.2.2.1
  have hfpos : 0 < (PhiSet (H := H)).card := by
    have : (0 : ℝ) < ((PhiSet (H := H)).card : ℝ) := by rw [hfΦ]; linarith
    exact_mod_cast this
  have hxA1 : x ^ (A + 1) = x ^ A * x := by rw [Real.rpow_add hx0, Real.rpow_one]
  have hxA0 : 0 < x ^ A := Real.rpow_pos_of_pos hx0 _
  have hfA : 2 * (Fintype.card H : ℝ) ≤ x ^ (A + 1) := by
    rw [hxA1]
    clear * - hn hx20 hxA0
    nlinarith
  have hfE : 2 * (Fintype.card H : ℝ) ≤ x ^ (|eK| + A + 2) :=
    le_trans hfA (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg eK]))

  have hm6 : (6 : ℝ) ≤ (m : ℝ) := le_trans h6m hm1
  have hm6' : 6 ≤ m := by exact_mod_cast hm6
  have hmx : (m : ℝ) ≤ x := by
    calc (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2) := hm2
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hmE : (m : ℝ) ≤ x ^ (|eK| + A + 2) :=
    le_trans hm2 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg eK]))
  have hk120 : 120 ≤ k := by
    clear * - hxm hx20 hm6
    nlinarith
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hmk : (m : ℝ) ≤ k := by
    clear * - hxm hx1 hm6
    nlinarith
  have hm2k : (m : ℝ) ^ 2 ≤ k := by
    clear * - hxm hmx hm6
    nlinarith
  have hkE : k ≤ x ^ (|eK| + A + 2) :=
    le_trans hkK (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_abs_self eK]))

  have hpi3 := Real.pi_gt_three
  have hv0 : 0 < v := by linarith
  have hlrd0 : 0 ≤ Real.log (2 * v) := Real.log_nonneg (by linarith)
  have hlvv : Real.log v ≤ Real.log (2 * v) := Real.log_le_log hv0 (by linarith)

  obtain ⟨-, hb1, hlb, hLa2, hka, hbp0, hkbp, hXpp0, hXppa⟩ :=
    h1 x k (Fintype.card H : ℝ) (Real.log (2 * v)) hx_1 hk0 hkE hn0 hnE hlv
  have hb0 : 0 < bTx x ε := by linarith
  have ha0 : 0 < aTx x ε := mul_pos hx0 hb0
  have hab : aTx x ε = x * bTx x ε := rfl
  have hexp4 : 1 ≤ Real.exp (x ^ (ε / 4)) := Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hbppos : 0 < bpTx x ε := by linarith
  have hScb : O.Sc ≤ bpTx x ε := by linarith
  have hnT0 : (0 : ℝ) < (TT.card : ℝ) := by
    have : 0 < x ^ (-(ε / 8)) * (Fintype.card H : ℝ) / 2 := by
      have := Real.rpow_pos_of_pos hx0 (-(ε / 8))
      positivity
    linarith
  have hnT1 : (1 : ℝ) ≤ (TT.card : ℝ) := by
    have : 0 < TT.card := by exact_mod_cast hnT0
    exact_mod_cast this
  have hcTT : ((Fintype.card TT : ℕ) : ℝ) = (TT.card : ℝ) := by rw [Fintype.card_coe]
  obtain ⟨t1, t2, -, t4, t5, t6, t7, t8, -, -, -, t12, -, -⟩ :=
    h2 x k (2 * (Fintype.card H : ℝ)) (m : ℝ) (TT.card : ℝ) 1 O.Sc (Real.log (2 * v)) v hx_2 hk1 hkE (by linarith) hfE
      (by linarith) hmE le_rfl (Real.one_le_rpow hx1 (by positivity)) hnT1 hSc0 hScb hv0 hlvv hlrd0
  have hLa : Real.log (aTx x ε * (2 * v)) = Real.log (aTx x ε) + Real.log (2 * v) :=
    Real.log_mul ha0.ne' (by linarith : (2 * v) ≠ 0)
  have hxn : x * (Fintype.card H : ℝ) ≤ bpTx x ε := ((h5 x hx_5).2.2.2.2.2 _ hn0 hnE).2.2

  have hat' : ∀ t : TT, 0 ≤ a t ∧ a t ≤ 2 * aTx x ε := by
    intro t
    obtain ⟨ha1, ha2⟩ := abs_le.1 (hat t.1 t.2)
    have e1 : a t = (a t / bTx x ε) * bTx x ε := (div_mul_cancel₀ _ hb0.ne').symm
    have e2 : 0 ≤ a t / bTx x ε := by linarith
    have e3 : (a t / bTx x ε) * bTx x ε ≤ (x + 1) * bTx x ε := mul_le_mul_of_nonneg_right (by linarith) hb0.le
    have e4 := mul_nonneg (sub_nonneg.2 hx1) hb0.le
    constructor
    · rw [e1]; exact mul_nonneg e2 hb0.le
    · rw [hab]
      clear * - e1 e3 e4
      linarith

  have hoff0 : 0 ≤ off := by
    have hq : 0 ≤ bpTx x ε / x := div_nonneg hbp0 hx0.le
    rcases hoff with h | h
    · rw [h]; exact hq
    · rw [h]; exact_mod_cast Int.floor_nonneg.2 hq
  have hw1 : ∀ u0 j ρ, InPhi ρ → 1 ≤ w u0 j ρ := by
    intro u0 j ρ hρ
    obtain ⟨nw1, nw2, nw3⟩ := hNW
    by_cases hth : IsThickAt T2 u0 ρ
    · linarith [(nw1 u0 j ρ hth).1]
    · by_cases htop : ∀ t ∈ TT, ρ ≠ topPl t
      · have h := (nw3 u0 j ρ hρ hth htop).1
        have : 1 ≤ bpTx x ε / (x * (Fintype.card H : ℝ)) := by
          rw [le_div_iff₀ (by positivity), one_mul]; exact hxn
        linarith
      · simp only [not_forall, not_not] at htop
        obtain ⟨t, ht, rfl⟩ := htop
        have h := (nw2 u0 j t ht).1
        linarith [(hbtw t ht).1]
  have hwΦ : ∀ u0 j (ρ : Fin (PhiSet (H := H)).card), 1 ≤ w u0 j (ePhi ρ) := fun u0 j ρ =>
    hw1 u0 j _ (Finset.mem_filter.1 (ePhi ρ).2).2

  have hg1ne : (g₁ : ℝ) ≠ 0 := by
    intro h; rw [h, Real.log_zero] at hg1a; linarith
  have hg2ne : (g₂ : ℝ) ≠ 0 := by
    intro h; rw [h, Real.log_zero] at hg2a; linarith
  have hlg : Real.log ((g₁ : ℝ) * (g₂ : ℝ)) = Real.log g₁ + Real.log g₂ := Real.log_mul hg1ne hg2ne

  have hCB' := hCB
  obtain ⟨-, -, -, -, -, -, -, kCount, -, -, -, kSl1, -⟩ := hCB
  have hc5K : c5 ≤ K := by linarith
  have hK28 : 28 ≤ K := by linarith
  have hKabs : K ≤ |K| := le_abs_self K

  have hL1 : 1 ≤ Real.log (bTx x ε) := t5
  have hLLa : Real.log (bTx x ε) ≤ Real.log (aTx x ε * (2 * v)) := by rw [hLa]; exact t4
  have hx3ε : x ^ (ε / 3) ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have z_L0 : 0 ≤ Real.log (bTx x ε) := by linarith
  have z_La1 : 1 ≤ Real.log (aTx x ε * (2 * v)) := by linarith
  have z_k : Real.log k ≤ Real.log (aTx x ε * (2 * v)) := by rw [hLa]; exact t1
  have z_kv : Real.log (k * v) ≤ Real.log (aTx x ε * (2 * v)) := by rw [hLa]; exact t2
  have z_f1 : ((PhiSet (H := H)).card : ℝ) * k * (bpTx x ε + O.Sc) ≤ ((Fintype.card TT : ℕ) : ℝ) * aTx x ε := by
    rw [hfΦ, hcTT]; exact t6
  have z_f2 : ((PhiSet (H := H)).card : ℝ) * k ^ 2 ≤ ((Fintype.card TT : ℕ) : ℝ) * aTx x ε := by
    rw [hfΦ, hcTT]; exact t7
  have z_8f : 8 * ((PhiSet (H := H)).card : ℝ) ≤ bTx x ε := by rw [hfΦ]; exact t12
  have z_nT : 1 ≤ ((Fintype.card TT : ℕ) : ℝ) := by rw [hcTT]; exact hnT1
  have hε1 : ε ≤ 1 := by linarith
  have ZW : ZWindows (mkData (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w (fun u0 => (Fc u0).toFam)) cZ cL (c5 + 1)
      O.Sc O.LZ :=
    ⟨hcZ, hcL, by linarith, ha0.le, hk1, hmk, hbp0, hSc0, hat', z_L0, hLLa, z_k, z_kv, hLZ, z_f1, z_f2⟩
  have EW : ExactWindows (mkData (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w (fun u0 => (Fc u0).toFam)) O.bN := by
    refine ⟨hfpos, by omega, hmk, hmx, hL1, hv0, Real.log_nonneg ?_, ?_, ?_, ?_, fun u0 j ρ => ⟨(hNode u0 j ρ).1, ?_,
      (hNode u0 j ρ).2.1, ?_⟩⟩
    · show 1 ≤ v / Real.pi
      rw [le_div_iff₀ Real.pi_pos]; linarith
    · show Real.log (v / Real.pi) ≤ Real.log (bTx x ε)
      rw [hlb]
      have : Real.log (v / Real.pi) ≤ Real.log (2 * v) :=
        Real.log_le_log (div_pos hv0 Real.pi_pos) (by
          rw [div_le_iff₀ Real.pi_pos]
          clear * - hv0 hpi3
          nlinarith)
      linarith
    · show Real.log (2 * v) ≤ Real.log (bTx x ε)
      rw [hlb]; linarith
    · show 0 ≤ Real.log ((g₁ : ℝ) * (g₂ : ℝ))
      rw [hlg]; linarith
    · show 0 < w u0 j (ePhi ρ)
      linarith [hwΦ u0 j ρ]
    · show Real.log (O.bN u0 j ρ) ≤ 2 * Real.log (bTx x ε)
      rw [hlb]; exact (hNode u0 j ρ).2.2
  have hlogk : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]
    have := Real.exp_one_lt_d9
    linarith
  have CW : CountWindows (withGam (mkData (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w
      (fun u0 => (Fc u0).toFam)) O.Gam) c5 O.Gam :=
    ⟨hc50, hfpos, hk1, hGam, rfl, hGfk, z_L0, hLLa, z_La1, by
      show 1 ≤ (m : ℝ) * Real.log (bTx x ε)
      clear * - hm6 hL1
      nlinarith, hlogk⟩
  have S5 : Step5In (mkData (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w (fun u0 => (Fc u0).toFam)) C cE5 c5 O.Gam
      O.X O.bN :=
    ⟨hEx, fun u0 u => by
      show Real.log (O.X u0 u) ≤ c5 * (m : ℝ) * Real.log (bTx x ε)
      rw [hlb]; exact hUp u0 u, hVar, hLW, EW, CW, hc56, hc53⟩
  have LWn : LevelWin (mkData (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w (fun u0 => (Fc u0).toFam)) c5 := by
    refine ⟨hm6', z_8f, fun u0 j ρ => ?_, ?_, hm2k, by linarith⟩
    · show 1 ≤ w u0 j (ePhi ρ) * v / Real.pi
      rw [le_div_iff₀ Real.pi_pos, one_mul]
      have hw := hwΦ u0 j ρ
      clear * - hw hv hpi3
      nlinarith
    · show 16 * Real.log (bTx x ε) ≤ Real.log ((g₁ : ℝ) * (g₂ : ℝ))
      rw [hlb, hlg]; linarith
  have hLv := level_of_count _ C cE5 c5 O.Gam O.X O.bN S5 LWn rfl hb1
  have hRW := h3 x (m : ℝ) (Fintype.card H : ℝ) hx_3 hm2 hn1
  have hmxε : x ^ ε ≤ (m : ℝ) * x ^ ε := by
    clear * - hm6 hxε1
    nlinarith

  have hsg0 : 0 < x ^ (-C.cHH) := Real.rpow_pos_of_pos hx0 _
  have hsgle : x ^ (-cHH) ≤ x ^ (-C.cHH) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsg20 : x ^ (-C.cHH) ≤ 1 / 20 := by
    calc x ^ (-C.cHH) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x⁻¹ := Real.rpow_neg_one x
      _ ≤ 1 / 20 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hx20
  have hE8sg : E8 x ε ≤ x ^ (-C.cHH) / 2 := by linarith
  have hE80 : 0 < E8 x ε := Real.exp_pos _
  have hT0 : 0 < Real.exp ((m : ℝ) * x ^ ε / 2) := Real.exp_pos _
  have hfA' : ((PhiSet (H := H)).card : ℝ) ≤ x ^ (A + 1) := by rw [hfΦ]; exact hfA
  have hSg : ∀ de e0 : ℝ, de ≤ 2 * ((PhiSet (H := H)).card : ℝ) / Real.exp ((m : ℝ) * x ^ ε / 2) →
      Real.sqrt e0 ≤ E8 x ε → 3 * Real.sqrt de + 4 * Real.sqrt (2 * e0) ≤ x ^ (-C.cHH) := fun de e0 hde he0 =>
    le_trans (h4 x _ (m : ℝ) _ de e0 hx_4 hfA' (by linarith) hT0 (by rw [Real.log_exp]) hde he0) hsgle
  have hw4 : ∀ u0 (u : W u0), (Fc u0).Dstar / O.Gam ^ 2 / C0S ≤ ((Fc u0).d u : ℝ) := by
    intro u0 u
    obtain ⟨-, -, -, ⟨-, s2, -⟩, -⟩ := hTr u0
    obtain ⟨k1, k2, k3⟩ := hRk u0 u
    exact words_of_count (O.X u0 u) O.Gam ((Fc u0).T u : ℝ) k (O.dst u0 u) (Fc u0).Dstar _ C0S _ (hLW u0 u).1 hGam hfpos hk1
      (hLW u0 u).2.1 (hLv u0 u).1 k1 s2 k2 k3 hC0S2
  have hde : ∀ u0, 0 ≤ (Fc u0).toFam.deF ∧
      (Fc u0).toFam.deF ≤ 2 * ((PhiSet (H := H)).card : ℝ) / Real.exp ((m : ℝ) * x ^ ε / 2) ∧
      ∑ u, (((Fc u0).d u : ℝ) - ((Fc u0).r u : ℝ)) ≤ (Fc u0).toFam.deF * HilbertSchmidtNormSquare.Rs (Fc u0).d := by
    intro u0
    obtain ⟨-, -, -, ⟨-, s2, -⟩, ⟨w1, w2, w3⟩, -⟩ := hTr u0
    have w4 := hw4 u0
    have hRs : 0 < HilbertSchmidtNormSquare.Rs (Fc u0).d :=
      lt_of_lt_of_le (div_pos s2 hsg0) (HilbertSchmidtUnitaryInvariance.wordCount_valid (W u0) (Fc u0).d C0S O.Gam _ (Fc u0).Dstar w1 w2 hsg0 s2.le
        w3 w4)
    refine deF_boundC (Fc u0) _ _ hT0 (fun u => ⟨((hPl u0).2.2.2.2.2 u).2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩) hRs
    · have := (hLv u0 u).1
      have h4f : (4 : ℝ) * ((PhiSet (H := H)).card : ℝ) ≤ ((Fc u0).T u : ℝ) := this
      rw [hfΦ] at h4f
      linarith
    · have h4f : (4 : ℝ) * ((PhiSet (H := H)).card : ℝ) ≤ ((Fc u0).T u : ℝ) := (hLv u0 u).1
      have hTp : (0 : ℝ) < ((Fc u0).T u : ℝ) := by rw [hfΦ] at h4f; linarith
      have hl : (m : ℝ) * Real.log (bTx x ε) / 2 ≤ Real.log ((Fc u0).T u : ℝ) := (hLv u0 u).2.2
      rw [hlb] at hl
      calc Real.exp ((m : ℝ) * x ^ ε / 2) ≤ Real.exp (Real.log ((Fc u0).T u : ℝ)) := Real.exp_le_exp.2 hl
        _ = ((Fc u0).T u : ℝ) := Real.exp_log hTp
  have hs8 : ∀ u0, Real.sqrt (Fc u0).e0 ≤ E8 x ε ∧ 0 ≤ (Fc u0).e0 := fun u0 => by
    obtain ⟨-, -, -, ⟨-, -, -, -, -, -, s7, s8⟩, -⟩ := hTr u0
    exact ⟨s8, s7⟩
  have hLat : ∀ u0, (Fc u0).LatIn (Rw u0) (x ^ (-C.cHH)) O.Gam C0S (E7 x ε) := by
    intro u0
    obtain ⟨d0, d1, d2⟩ := hde u0
    have h := hSg _ _ d1 (hs8 u0).1
    have hq := Real.sqrt_nonneg (2 * (Fc u0).e0)
    have hq' := Real.sqrt_nonneg (Fc u0).toFam.deF
    have h13 : Real.sqrt (Fc u0).toFam.deF ≤ 1 / 3 := by linarith
    have hd4 : (Fc u0).toFam.deF ≤ 1 / 4 := by
      rw [← Real.sq_sqrt d0]
      clear * - h13 hq'
      nlinarith
    exact latIn_of_trace (Fc u0) (Rw u0) x ε _ O.Gam C0S _ (hTr u0) hx0 hsg0 hsg20 hE8sg d0 hd4 d2 (hw4 u0)
  have hsqE : 4 * Real.sqrt (2 * E8 x ε ^ 2) ≤ x ^ (-C.cHH) := by
    have h := hSg 0 (E8 x ε ^ 2) (by positivity) (by rw [Real.sqrt_sq hE80.le])
    rw [Real.sqrt_zero] at h
    linarith
  have hNS : NodeSizes T2 (bTx x ε) (bpTx x ε) η w :=
    LSmall.node_sizes_explicit H m TT T2 x (bTx x ε) (bpTx x ε) η κ off btH w (by linarith) hb0 hbppos hη0 (by linarith) hκ0
      hκ hoff hbtw hNW
  have hfP : fPl H = 2 * (Fintype.card H : ℝ) := hfΦ
  obtain ⟨hco1, hco2⟩ := hcost (fPl H) (by rw [hfP]; linarith) (by rw [hfP]; linarith)
  refine ⟨hLat, hPl, hSub, hc28, hr, ?_, hDiv, ⟨hZ, ZW, hcS⟩, S5, ⟨⟨hk0, t8, ha0.le, haM, hWt, fun t => ?_⟩, hlam⟩, LWn,
    ⟨?_, ?_, ?_⟩, fun u0 => ⟨?_, ?_⟩, ⟨⟨hx1, hε, hε1, hb1, le_refl _, z_nT, hm2, hxm,
      heK0, hk1, hkK, hka, z_L0, ?_, ?_, ?_, hbp0, hkbp, hXpp0, hXppa, hat', ?_, ?_, fun u0 => ?_, ?_, ?_, ?_, hCB'⟩,
      ?_⟩, ⟨hη0, Real.exp_pos _, hbppos, ?_, (Real.exp_pos _).le, hat, hNS, hcut⟩, ⟨hco1, ?_⟩,
    ⟨?_, hTT, hT2, hm1, hkn⟩⟩
  · show 2 * E8 x ε ^ 2 ≤ 1 / 4
    have exp_forty_eq : E8 x ε ≤ 1 / 40 := by linarith
    clear * - exp_forty_eq hE80
    nlinarith
  · show O.bt t ≤ 2 * bpTx x ε
    rw [hbt t]
    have hb2 := (hbtw t.1 t.2).2
    clear * - hb2 hκ hbp0
    nlinarith
  · show Real.log g₁ ≤ XppTx x ε (Fintype.card H : ℝ)
    have e1 : (|K| + 1) * x ^ ε ≤ (|K| + 1) * ((m : ℝ) * x ^ ε) := by gcongr
    have e2 : K * x ^ ε ≤ (|K| + 1) * x ^ ε := by gcongr; linarith
    clear * - e1 e2 hg1b hRW
    linarith
  · show Real.log g₂ ≤ XppTx x ε (Fintype.card H : ℝ)
    have e1 : (|K| + 1) * x ^ ε ≤ (|K| + 1) * ((m : ℝ) * x ^ ε) := by gcongr
    have e2 : K * x ^ ε ≤ (|K| + 1) * x ^ ε := by gcongr; linarith
    clear * - e1 e2 hg2b hRW
    linarith
  · show (c5 + 1) * (m : ℝ) * Real.log (bTx x ε) ≤ XppTx x ε (Fintype.card H : ℝ)
    rw [hlb]
    have e1 : (c5 + 1) * (m : ℝ) * x ^ ε ≤ (|K| + 1) * (m : ℝ) * x ^ ε := by gcongr; linarith
    linarith
  · show 5 * x ^ (-C.cHH) + 3 * Real.sqrt (Fc u0).toFam.deF ≤ 6 * x ^ (-C.cHH)
    have h := hSg _ _ (hde u0).2.1 (hs8 u0).1
    have hq := Real.sqrt_nonneg (2 * (Fc u0).e0)
    linarith
  · show 2 * (Fc u0).e0 ≤ 2 * E8 x ε ^ 2
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs8 u0).1 2
    rw [Real.sq_sqrt (hs8 u0).2] at h
    linarith
  · show Real.log (bTx x ε) ≤ 2 * x ^ ε
    rw [hlb]; linarith
  · show 0 ≤ Real.log (aTx x ε * (2 * v))
    linarith
  · show Real.log (aTx x ε * (2 * v)) ≤ 2 * x ^ ε
    rw [hLa]; exact hLa2
  · exact threshold_constant_nonneg (H := H) m x ε hx0.le
  · exact (construct_parameter_definitions H W m (glob6 x ε k v g₁ g₂ C.cHH) C.cHH D ell N TT T2 a w
      (fun u0 => (Fc u0).toFam)).2.2.2.2.2.1 hx0.le hk0.le
  · obtain ⟨-, -, -, -, ⟨w1, w2, w3⟩, -⟩ := hTr u0
    rw [w3]
    exact HilbertSchmidtUnitaryInvariance.word_log_real k _ (by positivity) hword
  · show E7 x ε ≤ 1 / 2
    have := h7 x (E7 x ε) hx_7 (le_refl _)
    linarith
  · show 0 ≤ 6 * x ^ (-C.cHH)
    linarith
  · show 0 ≤ 2 * E8 x ε ^ 2
    positivity
  · show (6 * x ^ (-C.cHH) + 4 * Real.sqrt (2 * E8 x ε ^ 2)) * (x ^ C.cHH * bTx x ε)
      ≤ K * x ^ ε * (((Fintype.card TT : ℕ) : ℝ) * aTx x ε)
    rw [hcTT]
    have hone : x ^ (-C.cHH) * x ^ C.cHH = 1 := by rw [← Real.rpow_add hx0]; simp
    have hP : 0 < x ^ C.cHH := Real.rpow_pos_of_pos hx0 _
    have r0 : (6 * x ^ (-C.cHH) + 4 * Real.sqrt (2 * E8 x ε ^ 2)) * (x ^ C.cHH * bTx x ε)
        ≤ (7 * x ^ (-C.cHH)) * (x ^ C.cHH * bTx x ε) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have r1 : (7 * x ^ (-C.cHH)) * (x ^ C.cHH * bTx x ε) = 7 * bTx x ε := by
      calc (7 * x ^ (-C.cHH)) * (x ^ C.cHH * bTx x ε) = 7 * (x ^ (-C.cHH) * x ^ C.cHH) * bTx x ε := by ring
        _ = 7 * bTx x ε := by rw [hone]; ring
    have r2 : 28 ≤ K * x ^ ε := by
      clear * - hK28 hxε1
      nlinarith
    have r3 : bTx x ε ≤ (TT.card : ℝ) * aTx x ε := by
      rw [hab]
      have q1 : bTx x ε ≤ x * bTx x ε := by
        clear * - hx1 hb0
        nlinarith
      clear * - q1 hnT1 hb0 hx0
      nlinarith [mul_pos hx0 hb0]
    have r4 : 28 * bTx x ε ≤ K * x ^ ε * ((TT.card : ℝ) * aTx x ε) :=
      mul_le_mul r2 r3 hb0.le (by linarith)
    linarith
  · show bpTx x ε * XpTx x ε ≤ x * bTx x ε
    unfold bpTx
    rw [div_mul_cancel₀ _ (show XpTx x ε ≠ 0 from (Real.exp_pos _).ne')]
    exact le_refl _
  · refine le_trans (mul_le_mul_of_nonneg_left (by linarith) ?_) hco2
    rw [hfP]; positivity
  · show aTx x ε ≤ 2 * x * bTx x ε
    rw [hab]
    clear * - hx0 hb0
    nlinarith [mul_pos hx0 hb0]
end Formalism.LFunctionChainParameters.LChain6
