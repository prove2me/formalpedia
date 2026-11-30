-- Prove2me | solution 1 for TaoFivePrimes.dusart_row23_low_zero_reciprocal_sum_20261114
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T16:03:04.310273+00:00
-- url     : https://prove2.me/submissions/2ed39451-bfb9-49b6-821a-f0ef8057fe6c

import Definitions.hex_18.hex_dd.Def_dusart_psi_433_20261014_ZeroSeries
import Definitions.hex_ab.hex_6f.Def_TaoFivePrimes_Row23ZeroPts_0
import Definitions.hex_bc.hex_97.Def_TaoFivePrimes_Row23ZeroPts_1
import Definitions.hex_b5.hex_70.Def_TaoFivePrimes_Row23ZeroPts_2
import Definitions.hex_ba.hex_0c.Def_TaoFivePrimes_Row23ZeroPts_3
import Definitions.hex_32.hex_1b.Def_TaoFivePrimes_Row23ZeroPts_4
import Definitions.hex_91.hex_2a.Def_TaoFivePrimes_Row23ZeroPts_5
import Theorems.hex_72.hex_c7.Thm_Arb4_ptCheckC_sound
import Theorems.hex_02.hex_b1.Thm_ZeroCount_low_band_count
import Theorems.hex_05.hex_ec.Thm_ZeroCount_mid_band_count
import Theorems.hex_c6.hex_e7.Thm_ZeroCount_grid_low

open Complex Set Finset
open scoped BigOperators

namespace Row23LowZeroSol

open Arb4 H1000Line DusartSmoothing TaoFivePrimes.Row23ZeroPts

/-! ### 1. Kernel-checked alternating-sign points on (0, 1000.5] -/

noncomputable def allPts : List PtD :=
  [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5].flatten

lemma allPts_ptCheckC : ∀ d ∈ allPts, ptCheckC d.pt = true := by
  intro d hd
  rw [allPts, List.mem_flatten] at hd
  rcases hd with ⟨l, hl, hdl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (List.all_eq_true.mp chunk0_ok) d hdl
  · exact (List.all_eq_true.mp chunk1_ok) d hdl
  · exact (List.all_eq_true.mp chunk2_ok) d hdl
  · exact (List.all_eq_true.mp chunk3_ok) d hdl
  · exact (List.all_eq_true.mp chunk4_ok) d hdl
  · exact (List.all_eq_true.mp chunk5_ok) d hdl

/-! ### 2. Computable chain, endpoint, and fixed-point reciprocal sum checks -/

noncomputable def tltD (a b : PtD) : Bool := decide (a.tn * 2 ^ b.tq < b.tn * 2 ^ a.tq)

noncomputable def checkChain : List PtD → Bool
  | a :: b :: rest => (tltD a b && (a.pos != b.pos)) && checkChain (b :: rest)
  | _ => true

noncomputable def recipCeil (d : PtD) : ℕ := (2 ^ d.tq * 10 ^ 12 + d.tn - 1) / d.tn

lemma allPts_len : allPts.length = 650 := by
  decide +kernel

lemma allPts_pos_tn : allPts.all (fun d => decide (0 < d.tn)) = true := by
  decide +kernel

lemma allPts_chain : checkChain allPts = true := by
  decide +kernel

lemma allPts_last_le :
    (allPts.get ⟨649, by simp [allPts_len]⟩).tn * 65536 <
      65573390 * 2 ^ (allPts.get ⟨649, by simp [allPts_len]⟩).tq := by
  decide +kernel

lemma allPts_recip_sum_le :
    ((allPts.take 649).map recipCeil).sum ≤ 2028657 * 10 ^ 6 := by
  decide +kernel


/-! ### 3. Analytic properties of `gLine` and `riemannZeta` on the critical line -/

lemma gLine_continuous : Continuous XiLineZeros.gLine := by
  unfold XiLineZeros.gLine
  refine Complex.continuous_re.comp ?_
  rw [continuous_iff_continuousAt]
  intro t
  have hs0 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hs1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hcomp : ContinuousAt completedRiemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    (differentiableAt_completedZeta hs0 hs1).continuousAt
  have harg : ContinuousAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) t := by
    fun_prop
  exact ContinuousAt.comp (g := completedRiemannZeta)
    (f := fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) hcomp harg

lemma gammaR_conj_line (t : ℝ) :
    Complex.Gammaℝ (starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      starRingEnd ℂ (Complex.Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hdiv2 : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by rw [map_div₀, map_ofNat]
  have hndiv2 : -starRingEnd ℂ s / 2 = starRingEnd ℂ (-s / 2) := by rw [map_div₀, map_neg, map_ofNat]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, hdiv2, hndiv2, Complex.Gamma_conj]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [← Complex.exp_conj, map_mul]
  congr 1
  rw [← Complex.ofReal_log Real.pi_pos.le, Complex.conj_ofReal]

lemma completedZeta_im_eq_zero_on_line (t : ℝ) :
    (completedRiemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).im = 0 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num [s] at hre
  have hconjs : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hG0 : Complex.Gammaℝ s ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp [s]
  have hG1 : Complex.Gammaℝ (1 - s) ≠ 0 := by
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp [s]; norm_num
  have hcs0 : 1 - s ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num [s] at hre
  have hlam : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hG0]
  have hlam1 : completedRiemannZeta (1 - s) = riemannZeta (1 - s) * Complex.Gammaℝ (1 - s) := by
    rw [riemannZeta_def_of_ne_zero hcs0, div_mul_cancel₀ _ hG1]
  have hconj : starRingEnd ℂ (completedRiemannZeta s) = completedRiemannZeta s := by
    conv_lhs =>
      rw [hlam, map_mul, ← riemannZeta_conj, ← gammaR_conj_line t, hconjs, ← hlam1,
        completedRiemannZeta_one_sub]
  exact Complex.conj_eq_iff_im.mp hconj

lemma riemannZeta_eq_zero_of_gLine_eq_zero {t : ℝ} (h : XiLineZeros.gLine t = 0) :
    riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs0 : s ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    norm_num [s] at hre
  have hcomp : completedRiemannZeta s = 0 := by
    apply Complex.ext
    · simpa [XiLineZeros.gLine, s] using h
    · simpa [s] using completedZeta_im_eq_zero_on_line t
  rw [riemannZeta_def_of_ne_zero hs0, hcomp, zero_div]

lemma zeroMult_pos_posIm (ρ : ℂ) (hρ : RvM.IsNontrivialZero ρ) (hi : 0 < ρ.im) :
    0 < RvM.zeroMult ρ := by
  have hne1 : ρ ≠ 1 := fun h => by rw [h] at hi; simp at hi
  have hf := analyticOn_riemannZeta ρ hne1
  have hne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
    have hz2 : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
      rw [(analyticOn_riemannZeta (2 : ℂ) (by norm_num)).analyticOrderAt_eq_zero.mpr
        (riemannZeta_ne_zero_of_one_le_re (by norm_num))]
      exact ENat.zero_ne_top
    exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hconn
      (by norm_num : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ)) hne1 hz2
  have hnz : analyticOrderAt riemannZeta ρ ≠ 0 := hf.analyticOrderAt_ne_zero.mpr hρ.1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hn0 : n ≠ 0 := fun h => by subst n; exact hnz hn.symm
  simp only [RvM.zeroMult, analyticOrderNatAt, ← hn, ENat.toNat_natCast]
  exact Nat.pos_of_ne_zero hn0

/-! ### 4. Total multiplicity bound `≤ 649` on `(0, 65573390 / 65536]` -/

lemma zero_sum_le_85288 (U : Finset ℂ)
    (hU : ∀ ρ ∈ U, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 65000) :
    ∑ ρ ∈ U, RvM.zeroMult ρ ≤ 85288 := by
  classical
  let U1 := U.filter (fun ρ => ρ.im ≤ 121)
  let U2 := U.filter (fun ρ => ¬ ρ.im ≤ 121)
  have h1 : ∑ ρ ∈ U1, RvM.zeroMult ρ ≤ 38 := by
    apply ZeroCount.low_band_count U1
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have h := hU ρ hρ.1
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, hρ.2⟩
  have h2 : ∑ ρ ∈ U2, RvM.zeroMult ρ ≤ 85250 := by
    apply ZeroCount.mid_band_count U2
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have h := hU ρ hρ.1
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, le_of_not_ge hρ.2, h.2.2⟩
  have hsplit : ∑ ρ ∈ U, RvM.zeroMult ρ =
      (∑ ρ ∈ U1, RvM.zeroMult ρ) + ∑ ρ ∈ U2, RvM.zeroMult ρ :=
    (Finset.sum_filter_add_sum_filter_not U (fun ρ => ρ.im ≤ 121) RvM.zeroMult).symm
  omega

lemma zero_sum_le_649 (V : Finset ℂ)
    (hV : ∀ ρ ∈ V, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ (65573390 : ℝ) / 65536) :
    ∑ ρ ∈ V, RvM.zeroMult ρ ≤ 649 := by
  classical
  obtain ⟨s_hi, hs_card, hs_prop⟩ := ZeroCount.grid_low.2
  let f : ℝ → ℂ := fun x => (1 / 2 : ℂ) + (x : ℂ) * Complex.I
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have him := congr_arg Complex.im hxy
    simpa [f] using him
  let S_hi : Finset ℂ := s_hi.image f
  have hS_card : S_hi.card = 84639 := by
    rw [Finset.card_image_of_injective _ hf_inj, hs_card]
  have hS_prop : ∀ ρ ∈ S_hi, RvM.IsNontrivialZero ρ ∧ (65573390 : ℝ) / 65536 < ρ.im ∧ ρ.im ≤ 65000 := by
    intro ρ hρ
    rw [Finset.mem_image] at hρ
    rcases hρ with ⟨x, hx, rfl⟩
    obtain ⟨hx_lo, hx_hi, hx_z⟩ := hs_prop x hx
    refine ⟨⟨hx_z, ?_, ?_⟩, ?_, ?_⟩ <;> simp [f] <;> linarith
  have hdisj : Disjoint V S_hi := by
    rw [Finset.disjoint_left]
    intro ρ hρV hρS
    linarith [(hV ρ hρV).2.2, (hS_prop ρ hρS).2.1]
  have hS_mult : 84639 ≤ ∑ ρ ∈ S_hi, RvM.zeroMult ρ := by
    calc 84639 = ∑ _ρ ∈ S_hi, (1 : ℕ) := by simp [hS_card]
      _ ≤ ∑ ρ ∈ S_hi, RvM.zeroMult ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hp := hS_prop ρ hρ
        exact zeroMult_pos_posIm ρ hp.1 (by linarith [hp.2.1])
  have hU : ∑ ρ ∈ V ∪ S_hi, RvM.zeroMult ρ ≤ 85288 := by
    apply zero_sum_le_85288
    intro ρ hρ
    rw [Finset.mem_union] at hρ
    rcases hρ with hρV | hρS
    · have h := hV ρ hρV
      exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
    · have h := hS_prop ρ hρS
      exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  rw [Finset.sum_union hdisj] at hU
  omega

/-! ### 5. Exact identification of the 649 zeros in `(0, 1000.5]` and pigeonhole bound -/

lemma checkChain_get {l : List PtD} (hc : checkChain l = true) (k : ℕ) (hk : k + 1 < l.length) :
    let a := l.get ⟨k, Nat.lt_of_succ_lt hk⟩
    let b := l.get ⟨k + 1, hk⟩
    tOf a.pt < tOf b.pt ∧ a.pos ≠ b.pos := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases k with
      | zero =>
        simp only [checkChain, Bool.and_eq_true, bne_iff_ne] at hc
        obtain ⟨⟨htlt, hpos⟩, _⟩ := hc
        simp only [tltD, decide_eq_true_eq] at htlt
        refine ⟨?_, hpos⟩
        change tOf x.pt < tOf y.pt
        unfold tOf PtD.pt mkPt
        dsimp only
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast htlt
      | succ m =>
        simp only [checkChain, Bool.and_eq_true] at hc
        exact ih hc.2 m (by simpa using Nat.succ_lt_succ_iff.mp hk)

lemma tOf_pt (d : PtD) : tOf d.pt = (d.tn : ℝ) / (2 : ℝ) ^ d.tq := rfl

lemma list_take_sum_eq {α : Type*} (L : List α) (hL : L.length = 650) (f : α → ℕ) :
    (∑ k : Fin 649, f (L.get ⟨k.1, hL ▸ (by omega : k.1 < 650)⟩)) =
      ((L.take 649).map f).sum := by
  have htake : (L.take 649).map f =
      List.ofFn (fun k : Fin 649 => f (L.get ⟨k.1, hL ▸ (by omega : k.1 < 650)⟩)) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_take, List.getElem_ofFn, List.get_eq_getElem]
  rw [htake, List.sum_ofFn]

lemma main (W : Finset ℂ)
    (hW : ∀ ρ ∈ W, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 1000) :
    (∑ ρ ∈ W, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im)) ≤ (2028657 / 1000000 : ℝ) := by
  classical
  have hpts_pos_tn : ∀ k : Fin 650, 0 < (allPts.get (k.cast allPts_len.symm)).tn := by
    intro k
    have hmem := (List.all_eq_true.mp allPts_pos_tn) _ (List.get_mem allPts (k.cast allPts_len.symm))
    simpa [decide_eq_true_eq] using hmem
  have ht_pos : ∀ k : Fin 650, 0 < tOf (allPts.get (k.cast allPts_len.symm)).pt := by
    intro k
    rw [tOf_pt]
    exact div_pos (Nat.cast_pos.mpr (hpts_pos_tn k)) (by positivity)
  have ht_le_bound : tOf (allPts.get ⟨649, by simp [allPts_len]⟩).pt < (65573390 : ℝ) / 65536 := by
    rw [tOf_pt]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast allPts_last_le
  have hstep : ∀ k : Fin 649,
      let a := allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩
      let b := allPts.get ⟨k.1 + 1, allPts_len ▸ (by omega : k.1 + 1 < 650)⟩
      tOf a.pt < tOf b.pt ∧ a.pos ≠ b.pos := by
    intro k
    exact checkChain_get allPts_chain k.1 (by rw [allPts_len]; omega)
  have hex_zero : ∀ k : Fin 649,
      ∃ γ : ℝ,
        tOf (allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩).pt < γ ∧
        γ < tOf (allPts.get ⟨k.1 + 1, allPts_len ▸ (by omega : k.1 + 1 < 650)⟩).pt ∧
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 := by
    intro k
    set a := allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩
    set b := allPts.get ⟨k.1 + 1, allPts_len ▸ (by omega : k.1 + 1 < 650)⟩
    have ha_chk := allPts_ptCheckC a (List.get_mem _ _)
    have hb_chk := allPts_ptCheckC b (List.get_mem _ _)
    have ha_s := Arb4.ptCheckC_sound a ha_chk
    have hb_s := Arb4.ptCheckC_sound b hb_chk
    have ⟨ht_lt, hpos_ne⟩ := hstep k
    have hg_cont : ContinuousOn XiLineZeros.gLine (Set.Icc (tOf a.pt) (tOf b.pt)) :=
      gLine_continuous.continuousOn
    have hγ_mem : ∃ γ ∈ Set.Icc (tOf a.pt) (tOf b.pt), XiLineZeros.gLine γ = 0 := by
      cases ha_b : a.pos <;> cases hb_b : b.pos
      · exact False.elim (hpos_ne (by rw [ha_b, hb_b]))
      · have ha_neg : XiLineZeros.gLine (tOf a.pt) < 0 := ha_s.2 ha_b
        have hb_pos : 0 < XiLineZeros.gLine (tOf b.pt) := hb_s.1 hb_b
        exact intermediate_value_Icc ht_lt.le hg_cont ⟨ha_neg.le, hb_pos.le⟩
      · have ha_pos : 0 < XiLineZeros.gLine (tOf a.pt) := ha_s.1 ha_b
        have hb_neg : XiLineZeros.gLine (tOf b.pt) < 0 := hb_s.2 hb_b
        exact intermediate_value_Icc' ht_lt.le hg_cont ⟨hb_neg.le, ha_pos.le⟩
      · exact False.elim (hpos_ne (by rw [ha_b, hb_b]))
    rcases hγ_mem with ⟨γ, ⟨hγ1, hγ2⟩, hγ0⟩
    have hγ_ne_a : γ ≠ tOf a.pt := by
      intro heq
      subst heq
      cases ha_b : a.pos
      · linarith [ha_s.2 ha_b]
      · linarith [ha_s.1 ha_b]
    have hγ_ne_b : γ ≠ tOf b.pt := by
      intro heq
      subst heq
      cases hb_b : b.pos
      · linarith [hb_s.2 hb_b]
      · linarith [hb_s.1 hb_b]
    exact ⟨γ, lt_of_le_of_ne hγ1 hγ_ne_a.symm, lt_of_le_of_ne hγ2 hγ_ne_b,
      riemannZeta_eq_zero_of_gLine_eq_zero hγ0⟩
  choose γ hγ_lo hγ_hi hγ_zero using hex_zero
  let ρf : Fin 649 → ℂ := fun k => (1 / 2 : ℂ) + (γ k : ℂ) * Complex.I
  have ht_mono : ∀ {i j : ℕ} (hi : i < allPts.length) (hj : j < allPts.length), i ≤ j →
      tOf (allPts.get ⟨i, hi⟩).pt ≤ tOf (allPts.get ⟨j, hj⟩).pt := by
    intro i j hi hj hij
    induction hij with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hm1 : m < allPts.length := Nat.lt_of_succ_lt hj
      have h_pair := checkChain_get allPts_chain m hj
      exact (ih hm1).trans h_pair.1.le
  have hγ_strict : StrictMono γ := by
    intro i j hij
    have hi_le : i.1 + 1 ≤ j.1 := hij
    have h_mid : tOf (allPts.get ⟨i.1 + 1, by rw [allPts_len]; omega⟩).pt ≤
        tOf (allPts.get ⟨j.1, by rw [allPts_len]; omega⟩).pt :=
      ht_mono (by rw [allPts_len]; omega) (by rw [allPts_len]; omega) hi_le
    exact (hγ_hi i).trans_le (h_mid.trans (hγ_lo j).le)
  have hρ_inj : Function.Injective ρf := by
    intro i j hij
    have him := congr_arg Complex.im hij
    simp only [ρf, add_im, one_div, inv_im, im_ofNat, zero_div, neg_zero, zero_add,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero] at him
    exact hγ_strict.injective him
  let S_lo : Finset ℂ := Finset.univ.image ρf
  have hS_lo_card : S_lo.card = 649 := by
    rw [Finset.card_image_of_injective _ hρ_inj, Finset.card_fin]
  have hS_lo_prop : ∀ ρ ∈ S_lo, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ (65573390 : ℝ) / 65536 := by
    intro ρ hρ
    rw [Finset.mem_image] at hρ
    rcases hρ with ⟨k, _, rfl⟩
    have h0_le : tOf (allPts.get ⟨0, by simp [allPts_len]⟩).pt ≤ tOf (allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩).pt :=
      ht_mono (by simp [allPts_len]) (allPts_len ▸ (by omega : k.1 < 650)) (Nat.zero_le _)
    have h_pos_k : 0 < γ k := by
      have h0p := ht_pos ⟨0, by norm_num⟩
      have h0p' : 0 < tOf (allPts.get ⟨0, by simp [allPts_len]⟩).pt := h0p
      linarith [hγ_lo k]
    have h_hi_k : γ k ≤ (65573390 : ℝ) / 65536 := by
      have h_le_649 : tOf (allPts.get ⟨k.1 + 1, allPts_len ▸ (by omega : k.1 + 1 < 650)⟩).pt ≤
          tOf (allPts.get ⟨649, by simp [allPts_len]⟩).pt :=
        ht_mono (allPts_len ▸ (by omega : k.1 + 1 < 650)) (by simp [allPts_len]) (by omega)
      linarith [hγ_hi k, ht_le_bound]
    refine ⟨⟨hγ_zero k, ?_, ?_⟩, ?_, ?_⟩ <;> simp [ρf] <;> linarith
  -- Pigeonhole on V = W ∪ S_lo
  have hV_prop : ∀ ρ ∈ W ∪ S_lo, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ (65573390 : ℝ) / 65536 := by
    intro ρ hρ
    rw [Finset.mem_union] at hρ
    rcases hρ with hρW | hρS
    · have h := hW ρ hρW
      exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
    · exact hS_lo_prop ρ hρS
  have hV_sum : ∑ ρ ∈ W ∪ S_lo, RvM.zeroMult ρ ≤ 649 := zero_sum_le_649 (W ∪ S_lo) hV_prop
  have hS_mult_ge : ∀ ρ ∈ S_lo, 1 ≤ RvM.zeroMult ρ := fun ρ hρ =>
    zeroMult_pos_posIm ρ (hS_lo_prop ρ hρ).1 (hS_lo_prop ρ hρ).2.1
  have hS_sum_ge : 649 ≤ ∑ ρ ∈ S_lo, RvM.zeroMult ρ := by
    calc 649 = ∑ _ρ ∈ S_lo, (1 : ℕ) := by simp [hS_lo_card]
      _ ≤ ∑ ρ ∈ S_lo, RvM.zeroMult ρ := Finset.sum_le_sum hS_mult_ge
  have hsub : W ⊆ S_lo := by
    intro ρ hρW
    by_contra hnot
    have h_ins_sub : insert ρ S_lo ⊆ W ∪ S_lo := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzS
      · exact Finset.mem_union_left _ hρW
      · exact Finset.mem_union_right _ hzS
    have h_ins_ge : 650 ≤ ∑ z ∈ insert ρ S_lo, RvM.zeroMult z := by
      rw [Finset.sum_insert hnot]
      have hρ_pos : 1 ≤ RvM.zeroMult ρ :=
        zeroMult_pos_posIm ρ (hW ρ hρW).1 (hW ρ hρW).2.1
      omega
    have h_ins_le : ∑ z ∈ insert ρ S_lo, RvM.zeroMult z ≤ 649 :=
      (Finset.sum_le_sum_of_subset h_ins_sub).trans hV_sum
    omega
  have hS_mult_eq_one : ∀ ρ ∈ S_lo, RvM.zeroMult ρ = 1 := by
    intro ρ hρ
    have h_sum_le : ∑ z ∈ S_lo, RvM.zeroMult z ≤ 649 :=
      (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans hV_sum
    by_contra hne
    have hge2 : 2 ≤ RvM.zeroMult ρ := by have := hS_mult_ge ρ hρ; omega
    have h_rest : 648 ≤ ∑ z ∈ S_lo.erase ρ, RvM.zeroMult z := by
      calc 648 = ∑ _z ∈ S_lo.erase ρ, (1 : ℕ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hρ, hS_lo_card]; norm_num
        _ ≤ ∑ z ∈ S_lo.erase ρ, RvM.zeroMult z := Finset.sum_le_sum fun z hz =>
              hS_mult_ge z (Finset.erase_subset _ _ hz)
    have hsplit_er : ∑ z ∈ S_lo, RvM.zeroMult z = RvM.zeroMult ρ + ∑ z ∈ S_lo.erase ρ, RvM.zeroMult z :=
      (Finset.add_sum_erase S_lo RvM.zeroMult hρ).symm
    omega
  -- Compare reciprocal sum on W against S_lo and recipCeil
  calc (∑ ρ ∈ W, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im))
      ≤ ∑ ρ ∈ S_lo, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro ρ hρ _
        exact mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (hS_lo_prop ρ hρ).2.1.le)
    _ = ∑ ρ ∈ S_lo, (1 / ρ.im) := by
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [hS_mult_eq_one ρ hρ, Nat.cast_one, one_mul]
    _ = ∑ k : Fin 649, (1 / (γ k)) := by
        rw [Finset.sum_image (f := fun ρ : ℂ => (1 / ρ.im)) (fun x _ y _ h => hρ_inj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [ρf]
    _ ≤ ∑ k : Fin 649, (1 / tOf (allPts.get ⟨k.1, by rw [allPts_len]; omega⟩).pt) := by
        apply Finset.sum_le_sum
        intro k _
        have hpos_k : 0 < tOf (allPts.get ⟨k.1, by rw [allPts_len]; omega⟩).pt := by
          simpa using ht_pos ⟨k.1, by omega⟩
        exact one_div_le_one_div_of_le hpos_k (hγ_lo k).le
    _ ≤ ∑ k : Fin 649, ((recipCeil (allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩) : ℝ) / (10 ^ 12 : ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        set d := allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩
        have hd_pos : 0 < d.tn := hpts_pos_tn ⟨k.1, by omega⟩
        rw [tOf_pt, one_div_div, div_le_div_iff₀ (Nat.cast_pos.mpr hd_pos) (by positivity)]
        have hnat : 2 ^ d.tq * 10 ^ 12 ≤ recipCeil d * d.tn := by
          unfold recipCeil
          have hdiv := Nat.lt_div_mul_add (a := 2 ^ d.tq * 10 ^ 12 + d.tn - 1) hd_pos
          omega
        exact_mod_cast hnat
    _ = (((allPts.take 649).map recipCeil).sum : ℝ) / (10 ^ 12 : ℝ) := by
        have hsum_eq := list_take_sum_eq allPts allPts_len recipCeil
        rw [← Finset.sum_div, show (∑ k : Fin 649, (recipCeil (allPts.get ⟨k.1, allPts_len ▸ (by omega : k.1 < 650)⟩) : ℝ)) =
            (((allPts.take 649).map recipCeil).sum : ℝ) from by exact_mod_cast hsum_eq]
    _ ≤ (2028657 / 1000000 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hle : (((allPts.take 649).map recipCeil).sum : ℝ) ≤ (2028657 * 10 ^ 6 : ℝ) := by
          exact_mod_cast allPts_recip_sum_le
        linarith

end Row23LowZeroSol

theorem solution : ∀ W : Finset ℂ,
    (∀ ρ ∈ W, DusartSmoothing.RvM.IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ 1000) →
    (∑ ρ ∈ W, (DusartSmoothing.RvM.zeroMult ρ : ℝ) * (1 / ρ.im)) ≤ (2028657 / 1000000 : ℝ) :=
  Row23LowZeroSol.main

