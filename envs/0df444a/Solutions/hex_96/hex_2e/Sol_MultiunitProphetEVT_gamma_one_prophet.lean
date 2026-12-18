-- Prove2me | solution 1 for MultiunitProphetEVT.gamma_one_prophet
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:02.01049+00:00
-- url     : https://prove2.me/submissions/467c1bd2-fb55-4524-88c8-c78e974f3887

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_ff.hex_7d.Thm_MultiunitProphetEVT_prophet_layer_cake
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
import Theorems.hex_99.hex_b6.Thm_MultiunitProphetEVT_tail_integrable_of_mean
import Theorems.hex_79.hex_33.Thm_MultiunitProphetEVT_gamma_one_tail_ratio
import Theorems.hex_c6.hex_a5.Thm_MultiunitProphetEVT_gamma_one_U_negligible
open Finset Real

namespace BinomAux

/-- `G_{n,k}(p) = E[min(k, Bin(n,p))]`. -/
noncomputable def G (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)

lemma sum_one (n : ℕ) (p : ℝ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  exact Eq.trans (sum_congr rfl (fun m _ => by ring)) h

lemma w_nonneg {n m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma G_nonneg (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G n k p := by
  unfold G
  refine sum_nonneg (fun m _ => ?_)
  have := w_nonneg (n := n) (m := m) hp0 hp1
  have h2 : (0 : ℝ) ≤ ((min k m : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_nonneg h2 this
  linarith [show ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) =
    ((min k m : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) by ring]

lemma G_le_k (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : G n k p ≤ k := by
  unfold G
  calc ∑ m ∈ range (n + 1), ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)
      ≤ ∑ m ∈ range (n + 1), (k : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) := by
        refine sum_le_sum (fun m _ => ?_)
        have hw := w_nonneg (n := n) (m := m) hp0 hp1
        have h1 : ((min k m : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_left k m
        have := mul_le_mul_of_nonneg_right h1 hw
        linarith [show ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) =
          ((min k m : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) by ring]
    _ = k := by rw [← mul_sum, sum_one, mul_one]

lemma mean_eq (n : ℕ) (p : ℝ) :
    ∑ m ∈ range (n + 1), (m : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) = n * p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h := sum_one n p
    have : ∀ j ∈ range (n + 1), ((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) * p ^ (j + 1) *
        (1 - p) ^ (n + 1 - (j + 1)) =
        ((n : ℝ) + 1) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
      intro j _
      have hc : ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((n : ℝ) + 1) * (n.choose j : ℝ) := by
        have := Nat.add_one_mul_choose_eq n j
        have h' : (((n + 1) * n.choose j : ℕ) : ℝ) = (((n + 1).choose (j + 1) * (j + 1) : ℕ) : ℝ) := by
          rw [this]
        push_cast at h'
        linarith
      rw [show n + 1 - (j + 1) = n - j by omega]
      push_cast
      rw [pow_succ]
      have : ((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ) = ((n : ℝ) + 1) * (n.choose j : ℝ) := by
        rw [mul_comm]; exact hc
      calc ((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - j)
          = (((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ)) * p * (p ^ j * (1 - p) ^ (n - j)) := by
            ring
        _ = _ := by rw [this]; ring
    rw [sum_congr rfl this, ← mul_sum, h]
    push_cast
    ring

lemma G_le_np (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : G n k p ≤ n * p := by
  unfold G
  rw [← mean_eq n p]
  refine sum_le_sum (fun m _ => ?_)
  have hw := w_nonneg (n := n) (m := m) hp0 hp1
  have h1 : ((min k m : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_right k m
  have := mul_le_mul_of_nonneg_right h1 hw
  linarith [show ((min k m : ℕ) : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) =
      ((min k m : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) by ring,
    show (m : ℝ) * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) =
      (m : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) by ring]


end BinomAux

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set BinomAux

private lemma tailF_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ u, 0 ≤ tailF μ u) ∧ (∀ u, tailF μ u ≤ 1) ∧ Antitone (tailF μ) ∧ Measurable (tailF μ) := by
  have h1 : ∀ u, 0 ≤ tailF μ u := fun u => by unfold tailF; linarith [cdf_le_one μ u]
  have h2 : ∀ u, tailF μ u ≤ 1 := fun u => by unfold tailF; linarith [cdf_nonneg μ u]
  have h3 : Antitone (tailF μ) := fun a b hab => by unfold tailF; linarith [(cdf μ).mono hab]
  exact ⟨h1, h2, h3, h3.measurable⟩

private lemma G_cont (n k : ℕ) : Continuous (G n k) := by
  unfold G
  fun_prop
private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

/-- Below the quantile `U(t)`, the tail exceeds `1/t`. -/
private lemma tail_gt_of_lt_U (μ : Measure ℝ) [IsProbabilityMeasure μ] {t v : ℝ} (ht : 1 < t)
    (hv : v < U μ t) : 1 / t < tailF μ v := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                 linarith
  have h := (quantile_le_iff μ hp0 hp1 v).not.mp (not_le.mpr hv)
  unfold tailF
  push Not at h
  linarith


/-- At the quantile, `F̄(U(t)) ≤ 1/t`. -/
private lemma tail_U_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t) :
    tailF μ (U μ t) ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                 linarith
  have h := (quantile_le_iff μ hp0 hp1 (U μ t)).mp le_rfl
  unfold tailF
  linarith

/-- `n F̄(U(n)) → 1` in the Fréchet domain. -/
private lemma n_tail_U (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailF μ (U μ n)) atTop (nhds 1) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ hD
  have hU := U_tendsto_atTop_of_pos μ γ hγ hD
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l ≤ 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have := hpos (U μ n)
      have : 0 < (n : ℝ) * tailF μ (U μ n) := by positivity
      linarith
    push Not at hl0
    have hc : Tendsto (fun d : ℝ => d ^ (-1 / γ)) (nhds 1) (nhds 1) := by
      have := (Real.continuousAt_rpow_const 1 (-1 / γ) (Or.inl one_ne_zero)).tendsto
      rwa [Real.one_rpow] at this
    have hev : ∀ᶠ d in nhdsWithin (1 : ℝ) (Ioi 1), l < d ^ (-1 / γ) :=
      nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hl))
    obtain ⟨d, hdl, hd1⟩ := (hev.and self_mem_nhdsWithin).exists
    have hd1' : (1 : ℝ) < d := hd1
    have hd0 : 0 < d := lt_trans one_pos hd1'
    have hx : Tendsto (fun n : ℕ => d⁻¹ * U μ n) atTop atTop :=
      hU.const_mul_atTop (inv_pos.mpr hd0)
    have hr := (hrv d hd0).comp hx
    filter_upwards [hr.eventually (lt_mem_nhds hdl), hU.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 1] with n h1 h2 h3
    simp only [Function.comp_apply] at h1
    rw [show d * (d⁻¹ * U μ n) = U μ n by field_simp] at h1
    have hlt : d⁻¹ * U μ n < U μ n := by
      have : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1'
      nlinarith
    have hn1 : (1 : ℝ) < n := by exact_mod_cast h3
    have hn0 : (0 : ℝ) < n := by linarith
    have htail := tail_gt_of_lt_U μ hn1 hlt
    have hpd := hpos (d⁻¹ * U μ n)
    rw [lt_div_iff₀ hpd] at h1
    rw [div_lt_iff₀ hn0] at htail
    calc l = l * 1 := (mul_one l).symm
      _ < l * (tailF μ (d⁻¹ * U μ n) * n) := mul_lt_mul_of_pos_left htail hl0
      _ = (l * tailF μ (d⁻¹ * U μ n)) * n := by ring
      _ < tailF μ (U μ n) * n := mul_lt_mul_of_pos_right h1 hn0
      _ = n * tailF μ (U μ n) := mul_comm _ _
  · intro u hu
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have := tail_U_le μ hn'
    have hn0 : (0 : ℝ) < n := by linarith
    calc (n : ℝ) * tailF μ (U μ n) ≤ n * (1 / n) := mul_le_mul_of_nonneg_left this hn0.le
      _ = 1 := by field_simp
      _ < u := hu

/-- Pointwise limit: `n F̄(U(n) t) → t^{-1/γ}` for `t > 0`. -/
private lemma n_tail_scaled (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailF μ (U μ n * t)) atTop (nhds (t ^ (-1 / γ))) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ hD
  have hU := U_tendsto_atTop_of_pos μ γ hγ hD
  have h1 := (hrv t ht).comp hU
  have h2 := h1.mul (n_tail_U μ γ hγ hD)
  rw [mul_one] at h2
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [mul_comm (U μ n) t]
  have := (hpos (U μ n)).ne'
  field_simp


private lemma Gf_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (n k : ℕ) :
    Measurable (fun u => G n k (tailF μ u)) :=
  (G_cont n k).measurable.comp (tailF_facts μ).2.2.2

private lemma Gf_intOn (μ : Measure ℝ) [IsProbabilityMeasure μ] (n k : ℕ) (a b : ℝ) :
    IntegrableOn (fun u => G n k (tailF μ u)) (Ioc a b) := by
  obtain ⟨h0, h1, -, -⟩ := tailF_facts μ
  refine Measure.integrableOn_of_bounded (M := k) measure_Ioc_lt_top.ne
    (Gf_meas μ n k).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg n k (h0 u) (h1 u))]
  exact G_le_k n k (h0 u) (h1 u)


/-- `G_{n,k}(p) ≥ 1 − (1−p)^n` for `k ≥ 1`. -/
private lemma G_ge_one_sub (n k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - p) ^ n ≤ G n k p := by
  unfold G
  have h := sum_one n p
  rw [Finset.sum_range_succ'] at h
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.min_zero, Nat.cast_zero, zero_mul, add_zero] at h ⊢
  have hle : ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (n - (i + 1)) ≤
      ∑ i ∈ Finset.range n, ((min k (i + 1) : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) * p ^ (i + 1) *
        (1 - p) ^ (n - (i + 1)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hw := w_nonneg (n := n) (m := i + 1) hp0 hp1
    have h1 : (1 : ℝ) ≤ ((min k (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_min hk (Nat.succ_pos i)
    have := mul_le_mul_of_nonneg_right h1 hw
    linarith [show ((min k (i + 1) : ℕ) : ℝ) * (n.choose (i + 1) : ℝ) * p ^ (i + 1) *
        (1 - p) ^ (n - (i + 1)) = ((min k (i + 1) : ℕ) : ℝ) * ((n.choose (i + 1) : ℝ) *
        p ^ (i + 1) * (1 - p) ^ (n - (i + 1))) by ring]
  linarith

/-- `n p ≤ (1 − (1−p)^n)(1 + n p)` for `p ∈ [0, 1]`. -/
private lemma np_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    n * p ≤ (1 - (1 - p) ^ n) * (1 + n * p) := by
  have h1 : 1 + n * p ≤ (1 + p) ^ n := one_add_mul_le_pow (by linarith) n
  have h2 : (1 - p) ^ n * (1 + p) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  have h4 : (1 - p) ^ n * (1 + n * p) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1 h3) h2
  nlinarith

/-- A generic squeeze: `X_n / L_n → 1` from an upper bound `X ≤ K U + L` and a family of lower
bounds `L − (c−1) U ≤ X (1 + N_c)`, `N_c ≤ 3/c`, when `U = o(L)`. -/
private lemma ratio_tendsto_one {X U L : ℕ → ℝ} {K : ℝ} (N : ℝ → ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n) (hX : ∀ᶠ n in atTop, 0 ≤ X n)
    (hUL : Tendsto (fun n => U n / L n) atTop (nhds 0))
    (hup : ∀ᶠ n in atTop, X n ≤ K * U n + L n)
    (hN : ∀ c : ℝ, 2 ≤ c → ∀ᶠ n in atTop, N c n ≤ 3 / c)
    (hlow : ∀ c : ℝ, 2 ≤ c → ∀ᶠ n in atTop, L n - (c - 1) * U n ≤ X n * (1 + N c n)) :
    Tendsto (fun n => X n / L n) atTop (nhds 1) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 - l := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 + 12 / ε := ⟨_, rfl⟩
    have hc2 : 2 ≤ c := by rw [hc]; have : 0 < 12 / ε := by positivity
                           linarith
    have hc0 : 0 < c := by linarith
    have h3c : 3 / c ≤ ε / 4 := by
      rw [div_le_iff₀ hc0, hc]
      have : ε * (12 / ε) = 12 := by field_simp
      nlinarith
    have hr : Tendsto (fun n => (c - 1) * (U n / L n)) atTop (nhds 0) := by
      simpa using hUL.const_mul (c - 1)
    filter_upwards [hL, hX, hr.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)),
      hN c hc2, hlow c hc2] with n hLn hXn hrn hNn hlown
    rw [lt_div_iff₀ hLn]
    have e : (c - 1) * U n = (c - 1) * (U n / L n) * L n := by field_simp
    have hU' : (c - 1) * U n < ε / 4 * L n := by
      rw [e]; exact mul_lt_mul_of_pos_right hrn hLn
    have hXN : X n * (1 + N c n) ≤ X n * (1 + ε / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hXn
    have key : L n * (1 - ε / 4) < X n * (1 + ε / 4) := by nlinarith
    have hl' : l = 1 - ε := by rw [hε]; ring
    rw [hl']
    have h2 : (1 - ε) * L n * (1 + ε / 4) ≤ L n * (1 - ε / 4) := by nlinarith [mul_pos hLn hε0]
    have h4 : 0 < 1 + ε / 4 := by positivity
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon h4.le
    nlinarith
  · intro u hu
    have h0 : Tendsto (fun n => K * (U n / L n)) atTop (nhds 0) := by
      simpa using hUL.const_mul K
    filter_upwards [hL, hup, h0.eventually (gt_mem_nhds (show (0 : ℝ) < u - 1 by linarith))]
      with n hLn hupn hn
    rw [div_lt_iff₀ hLn]
    have e : K * U n = K * (U n / L n) * L n := by field_simp
    have := mul_lt_mul_of_pos_right hn hLn
    nlinarith

/-- `R(U) − R(cU) ≤ (c−1) U F̄(U)` for `U ≥ 0`, `c ≥ 1`. -/
private lemma R_diff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {u c : ℝ} (hu : 0 ≤ u) (hc : 1 ≤ c) :
    (∫ v in Ioi u, tailF μ v) - (c - 1) * u * tailF μ u ≤ ∫ v in Ioi (c * u), tailF μ v := by
  obtain ⟨h0, h1, hanti, hmeas⟩ := tailF_facts μ
  have hle : u ≤ c * u := by nlinarith
  have hsplit : ∫ v in Ioi u, tailF μ v =
      (∫ v in Ioc u (c * u), tailF μ v) + ∫ v in Ioi (c * u), tailF μ v := by
    rw [← Ioc_union_Ioi_eq_Ioi hle]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint _).mono_set Ioc_subset_Ioi_self) (hint _)
  have hbound : ∫ v in Ioc u (c * u), tailF μ v ≤ (c - 1) * u * tailF μ u := by
    calc ∫ v in Ioc u (c * u), tailF μ v ≤ ∫ v in Ioc u (c * u), tailF μ u :=
          setIntegral_mono_on ((hint _).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
            (fun v hv => hanti hv.1.le)
      _ = (c - 1) * u * tailF μ u := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
          ring
  linarith

/-- In `D_1` with finite mean, `µ_{n,k} ∼ n ∫_{U(n)}^∞ F̄` for every `k ≥ 1`. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => prophetVal μ n k / (n * ∫ u in Ioi (U μ n), tailF μ u)) atTop
      (nhds 1) := by
  obtain ⟨ht0, ht1, hanti, hmeas⟩ := tailF_facts μ
  obtain ⟨hpos, -⟩ := frechet_tail_regVar μ 1 one_pos hD
  have hU := U_tendsto_atTop_of_pos μ 1 one_pos hD
  have hint := tail_integrable_of_mean μ hmean
  obtain ⟨hRpos, -⟩ := gamma_one_tail_ratio μ hmean hD
  have hUL := gamma_one_U_negligible μ hmean hD
  -- split of the representation at `s ≥ 0`
  have hsplit : ∀ n : ℕ, k ≤ n → ∀ s : ℝ, 0 ≤ s →
      prophetVal μ n k = (∫ u in Ioc 0 s, G n k (tailF μ u)) + ∫ u in Ioi s, G n k (tailF μ u) ∧
      IntegrableOn (fun u => G n k (tailF μ u)) (Ioi s) := by
    intro n hkn s hs
    have hIs : IntegrableOn (fun u => G n k (tailF μ u)) (Ioi s) := by
      refine Integrable.mono' ((hint s).const_mul (n : ℝ)) (Gf_meas μ n k).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg n k (ht0 u) (ht1 u))]
      exact G_le_np n k (ht0 u) (ht1 u)
    refine ⟨?_, hIs⟩
    rw [prophet_layer_cake μ hμ n k hkn, ← Ioc_union_Ioi_eq_Ioi hs]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (Gf_intOn μ n k 0 s) hIs
  have hup : ∀ n : ℕ, k ≤ n → ∀ s : ℝ, 0 ≤ s →
      prophetVal μ n k ≤ k * s + n * ∫ u in Ioi s, tailF μ u := by
    intro n hkn s hs
    obtain ⟨heq, hIs⟩ := hsplit n hkn s hs
    rw [heq]
    have h1 : ∫ u in Ioc 0 s, G n k (tailF μ u) ≤ k * s := by
      calc ∫ u in Ioc 0 s, G n k (tailF μ u) ≤ ∫ u in Ioc 0 s, (k : ℝ) :=
            setIntegral_mono_on (Gf_intOn μ n k 0 s) (integrableOn_const measure_Ioc_lt_top.ne)
              measurableSet_Ioc (fun u _ => G_le_k n k (ht0 u) (ht1 u))
        _ = k * s := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hs, smul_eq_mul, sub_zero, mul_comm]
    have h2 : ∫ u in Ioi s, G n k (tailF μ u) ≤ n * ∫ u in Ioi s, tailF μ u := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hIs ((hint s).const_mul _) measurableSet_Ioi
        (fun u _ => G_le_np n k (ht0 u) (ht1 u))
    linarith
  have hlow : ∀ n : ℕ, k ≤ n → ∀ s : ℝ, 0 ≤ s →
      n * (∫ u in Ioi s, tailF μ u) ≤ prophetVal μ n k * (1 + n * tailF μ s) := by
    intro n hkn s hs
    obtain ⟨heq, hIs⟩ := hsplit n hkn s hs
    have hA : 0 ≤ ∫ u in Ioc 0 s, G n k (tailF μ u) :=
      setIntegral_nonneg measurableSet_Ioc (fun u _ => G_nonneg n k (ht0 u) (ht1 u))
    have hB : n * (∫ u in Ioi s, tailF μ u) ≤
        (1 + n * tailF μ s) * ∫ u in Ioi s, G n k (tailF μ u) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on ((hint s).const_mul _) (hIs.const_mul _) measurableSet_Ioi
        (fun u hu => ?_)
      have hp0 := ht0 u
      have hp1 := ht1 u
      have hmono : tailF μ u ≤ tailF μ s := hanti (le_of_lt hu)
      have h1 := np_le n hp0 hp1
      have h2 := G_ge_one_sub n k hk hp0 hp1
      have hG := G_nonneg n k hp0 hp1
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : (1 + n * tailF μ u) * G n k (tailF μ u) ≤
          (1 + n * tailF μ s) * G n k (tailF μ u) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hG
      have h4 : (1 - (1 - tailF μ u) ^ n) * (1 + n * tailF μ u) ≤
          G n k (tailF μ u) * (1 + n * tailF μ u) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      nlinarith
    have hPA : 0 ≤ 1 + n * tailF μ s := by have := ht0 s; positivity
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hA hPA]
  have hn_tail := n_tail_U μ 1 one_pos hD
  refine ratio_tendsto_one (K := k) (U := fun n : ℕ => U μ n)
    (fun c n => n * tailF μ (c * U μ n)) ?_ ?_ hUL ?_ ?_ ?_
  · filter_upwards [hU.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hUn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := hRpos _ hUn
    positivity
  · filter_upwards [eventually_ge_atTop k] with n hkn
    have := hup n hkn 0 le_rfl
    have := hlow n hkn 0 le_rfl
    have h0 : 0 ≤ ∫ u in Ioi (0 : ℝ), tailF μ u :=
      setIntegral_nonneg measurableSet_Ioi (fun u _ => ht0 u)
    have : 0 ≤ (1 + n * tailF μ 0) := by have := ht0 0; positivity
    by_contra hneg
    push Not at hneg
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 h0, mul_pos_of_neg_of_neg hneg (show -(1 + n * tailF μ 0) < 0 by
      nlinarith [ht0 0])]
  · filter_upwards [eventually_ge_atTop k, hU.eventually (eventually_gt_atTop 0)] with n hkn hUn
    exact hup n hkn _ hUn.le
  · intro c hc
    have h := n_tail_scaled μ 1 one_pos hD c (by linarith)
    have hlt : c ^ (-1 / (1 : ℝ)) < 3 / c := by
      rw [div_one, Real.rpow_neg_one, ← one_div]
      exact div_lt_div_of_pos_right (by norm_num) (by linarith)
    filter_upwards [h.eventually (gt_mem_nhds hlt)] with n hn
    rw [mul_comm c]
    exact hn.le
  · intro c hc
    filter_upwards [eventually_ge_atTop k, hU.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 1] with n hkn hUn hn1
    have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
    have hcU : 0 ≤ c * U μ n := by positivity
    have h1 := hlow n hkn _ hcU
    have h2 := R_diff μ hint hUn.le (show (1 : ℝ) ≤ c by linarith)
    have h3 : (n : ℝ) * tailF μ (U μ n) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (tail_U_le μ hn1') (show (0 : ℝ) ≤ n by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : (n : ℝ) * ((c - 1) * U μ n * tailF μ (U μ n)) ≤ (c - 1) * U μ n := by
      have hc1 : 0 ≤ (c - 1) * U μ n := by
        have : 0 ≤ c - 1 := by linarith
        positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hn0]
