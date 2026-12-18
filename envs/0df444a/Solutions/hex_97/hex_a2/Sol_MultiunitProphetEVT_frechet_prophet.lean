-- Prove2me | solution 1 for MultiunitProphetEVT.frechet_prophet
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:54:05.82777+00:00
-- url     : https://prove2.me/submissions/c612f440-00fd-4f7a-9c15-fba09e7ffb8c

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_ff.hex_7d.Thm_MultiunitProphetEVT_prophet_layer_cake
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
import Theorems.hex_fb.hex_54.Thm_MultiunitProphetEVT_poisson_min_integral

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

/-- `G_{n,k}(p) = k − Σ_{m<k} (k − m) P(Bin(n,p) = m)` for `k ≤ n`. -/
lemma G_eq_sub (n k : ℕ) (hkn : k ≤ n) (p : ℝ) :
    G n k p = k - ∑ m ∈ range k, ((k : ℝ) - m) *
      ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) := by
  have h2 : ∑ m ∈ range k, ((k : ℝ) - m) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) =
      ∑ m ∈ range (n + 1), ((k : ℝ) - ((min k m : ℕ) : ℝ)) *
        ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) := by
    refine sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro m hm
      simp only [mem_range] at hm ⊢
      omega
    · intro m hm
      simp only [mem_sdiff, mem_range, not_lt] at hm
      rw [min_eq_left hm.2, sub_self, zero_mul]
    · intro m hm
      simp only [mem_range] at hm
      rw [min_eq_right hm.le]
  rw [h2, eq_sub_iff_add_eq]
  unfold G
  rw [← sum_add_distrib]
  calc _ = ∑ m ∈ range (n + 1), (k : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) :=
        sum_congr rfl (fun m _ => by ring)
    _ = k := by rw [← mul_sum, sum_one, mul_one]

/-- Binomial-to-Poisson limit for `G`: if `n p_n → x` then
`G_{n,k}(p_n) → E[min(k, Poi(x))]`. -/
lemma G_tendsto (k : ℕ) {p : ℕ → ℝ} {x : ℝ}
    (hx : Filter.Tendsto (fun n : ℕ => (n : ℝ) * p n) Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n : ℕ => G n k (p n)) Filter.atTop
      (nhds ((k : ℝ) - ∑ m ∈ range k, ((k : ℝ) - m) * Real.exp (-x) * x ^ m /
        (m.factorial : ℝ))) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (k : ℝ) - ∑ m ∈ range k, ((k : ℝ) - m) *
      ((n.choose m : ℝ) * p n ^ m * (1 - p n) ^ (n - m))) Filter.atTop
      (nhds ((k : ℝ) - ∑ m ∈ range k, ((k : ℝ) - m) *
        (Real.exp (-x) * x ^ m / (m.factorial : ℝ)))) := by
    refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun m _ => ?_)
    exact (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop m hx).const_mul _
  have he : ∑ m ∈ range k, ((k : ℝ) - m) * (Real.exp (-x) * x ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ range k, ((k : ℝ) - m) * Real.exp (-x) * x ^ m / (m.factorial : ℝ) :=
    sum_congr rfl (fun m _ => by ring)
  rw [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (G_eq_sub n k hn (p n)).symm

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

/-- Uniform dyadic (Potter-type) bound: for some `β > 1` and all large `n`,
`n F̄(U(n) t) ≤ 2^β t^{-β}` for every `t ≥ 1`. -/
private lemma dyadic_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ β : ℝ, 1 < β ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t →
      (n : ℝ) * tailF μ (U μ n * t) ≤ 2 ^ β * t ^ (-β) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ.1 hD
  have hU := U_tendsto_atTop_of_pos μ γ hγ.1 hD
  have hanti : Antitone (tailF μ) := fun a b hab => by unfold tailF; linarith [(cdf μ).mono hab]
  have hγi : 1 < 1 / γ := by rw [lt_div_iff₀ hγ.1]; linarith [hγ.2]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 + 1 / γ) / 2 := ⟨_, rfl⟩
  have hβ1 : 1 < β := by rw [hβ]; linarith
  have hβγ : β < 1 / γ := by rw [hβ]; linarith
  have hlt : (2 : ℝ) ^ (-1 / γ) < 2 ^ (-β) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [neg_div]
    linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp ((hrv 2 two_pos).eventually (gt_mem_nhds hlt))
  refine ⟨β, hβ1, ?_⟩
  filter_upwards [hU.eventually (eventually_ge_atTop (max x0 1)), eventually_gt_atTop 1]
    with n hn hn1
  intro t ht
  have hUpos : 0 < U μ n := by linarith [le_max_right x0 1]
  have hρ0 : (0 : ℝ) < 2 ^ (-β) := by positivity
  have hstep : ∀ j : ℕ, tailF μ (U μ n * 2 ^ j) ≤ ((2 : ℝ) ^ (-β)) ^ j * tailF μ (U μ n) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hx : x0 ≤ U μ n * 2 ^ j :=
        le_trans (le_max_left _ _) (le_trans hn
          (le_mul_of_one_le_right hUpos.le (one_le_pow₀ (by norm_num))))
      have h := hx0 _ hx
      rw [div_lt_iff₀ (hpos _)] at h
      calc tailF μ (U μ n * 2 ^ (j + 1)) = tailF μ (2 * (U μ n * 2 ^ j)) := by ring_nf
        _ ≤ 2 ^ (-β) * tailF μ (U μ n * 2 ^ j) := h.le
        _ ≤ 2 ^ (-β) * (((2 : ℝ) ^ (-β)) ^ j * tailF μ (U μ n)) :=
            mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ((2 : ℝ) ^ (-β)) ^ (j + 1) * tailF μ (U μ n) := by ring
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 2)
  have hA : tailF μ (U μ n * t) ≤ tailF μ (U μ n * 2 ^ j) :=
    hanti (mul_le_mul_of_nonneg_left hj1 hUpos.le)
  have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hnU : (n : ℝ) * tailF μ (U μ n) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (tail_U_le μ hn1') hn0.le
    rwa [mul_one_div_cancel hn0.ne'] at this
  have hρj : (2 : ℝ) ^ (-β) * ((2 : ℝ) ^ (-β)) ^ j ≤ t ^ (-β) := by
    rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hj2.le (by linarith)
  have h2β : (2 : ℝ) ^ β * 2 ^ (-β) = 1 := by
    rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
  have hρj0 : 0 ≤ ((2 : ℝ) ^ (-β)) ^ j := by positivity
  calc (n : ℝ) * tailF μ (U μ n * t) ≤ n * (((2 : ℝ) ^ (-β)) ^ j * tailF μ (U μ n)) :=
        mul_le_mul_of_nonneg_left (hA.trans (hstep j)) hn0.le
    _ = ((2 : ℝ) ^ (-β)) ^ j * (n * tailF μ (U μ n)) := by ring
    _ ≤ ((2 : ℝ) ^ (-β)) ^ j * 1 := mul_le_mul_of_nonneg_left hnU hρj0
    _ = 2 ^ β * ((2 : ℝ) ^ (-β) * ((2 : ℝ) ^ (-β)) ^ j) := by rw [← mul_assoc, h2β]; ring
    _ ≤ 2 ^ β * t ^ (-β) := mul_le_mul_of_nonneg_left hρj (by positivity)

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (k : ℕ)
    (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => prophetVal μ n k / U μ n) atTop
      (nhds (Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k))) := by
  obtain ⟨ht0, ht1, hanti, hmeas⟩ := tailF_facts μ
  have hU := U_tendsto_atTop_of_pos μ γ hγ.1 hD
  obtain ⟨β, hβ, hdom⟩ := dyadic_bound μ γ hγ hD
  rw [← poisson_min_integral γ hγ k hk]
  have hrep : ∀ᶠ n : ℕ in atTop,
      prophetVal μ n k / U μ n = ∫ t in Ioi 0, G n k (tailF μ (U μ n * t)) := by
    filter_upwards [eventually_ge_atTop k, hU.eventually (eventually_gt_atTop 0)] with n hkn hUn
    rw [prophet_layer_cake μ hμ n k hkn]
    have := integral_comp_mul_left_Ioi (fun u => G n k (tailF μ u)) 0 hUn
    rw [mul_zero, smul_eq_mul] at this
    rw [this, div_eq_inv_mul]
    rfl
  refine Tendsto.congr' (EventuallyEq.symm hrep) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => if t ≤ 1 then (k : ℝ) else 2 ^ β * t ^ (-β)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      ((G_cont n k).measurable.comp (hmeas.comp (measurable_const_mul _))).aestronglyMeasurable
  · filter_upwards [hdom] with n hn
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have hp0 := ht0 (U μ n * t)
    have hp1 := ht1 (U μ n * t)
    rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg n k hp0 hp1)]
    split_ifs with h
    · exact G_le_k n k hp0 hp1
    · exact (G_le_np n k hp0 hp1).trans (hn t (le_of_not_ge h))
  · rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (k : ℝ)) measure_Ioc_lt_top.ne).congr_fun
        (fun t ht => (if_pos ht.2).symm) measurableSet_Ioc
    · refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -β) (by linarith)
        one_pos).const_mul (2 ^ β)) (fun t ht => (if_neg (not_le.mpr ht)).symm) measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    exact G_tendsto k (p := fun n => tailF μ (U μ n * t)) (n_tail_scaled μ γ hγ.1 hD t ht)
