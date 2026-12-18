-- Prove2me | solution 1 for MultiunitProphetEVT.prophet_tendsto_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:33:41.858403+00:00
-- url     : https://prove2.me/submissions/1d3af910-f77a-45bb-b677-1cfa4dfee6a8

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Theorems.hex_ff.hex_7d.Thm_MultiunitProphetEVT_prophet_layer_cake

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

/-- The constant `D_k = k 2^k k! e^k` of the lower bound. -/
noncomputable def D (k : ℕ) : ℝ := k * 2 ^ k * (k.factorial : ℝ) * Real.exp k

lemma D_nonneg (k : ℕ) : 0 ≤ D k := by unfold D; positivity

/-- A single binomial weight with `m < k ≤ n` is at most `2^k k! e^k e^{-np/2}`. -/
lemma w_small {n k m : ℕ} (hkn : k ≤ n) (hm : m < k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) ≤
      2 ^ k * (k.factorial : ℝ) * Real.exp k * Real.exp (-(n * p / 2)) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  -- C(n,m) ≤ n^m
  have h1 : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow n m
  -- (1-p)^(n-m) ≤ (1-p)^(n-k) ≤ exp(-p(n-k))
  have h2 : (1 - p) ^ (n - m) ≤ (1 - p) ^ (n - k) :=
    pow_le_pow_of_le_one hq0 hq1 (by omega)
  have h3 : (1 - p) ^ (n - k) ≤ Real.exp (-(p * ((n - k : ℕ) : ℝ))) := by
    have := Real.one_sub_le_exp_neg p
    calc (1 - p) ^ (n - k) ≤ Real.exp (-p) ^ (n - k) := pow_le_pow_left₀ hq0 this _
      _ = Real.exp (-(p * ((n - k : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn]
  rw [hcast] at h3
  have h4 : Real.exp (-(p * ((n : ℝ) - k))) ≤ Real.exp k * Real.exp (-(n * p)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : p * k ≤ k := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    linarith
  -- (np)^m ≤ 2^m m! e^{np/2}
  have hnp : 0 ≤ (n : ℝ) * p := by positivity
  have h5 : ((n : ℝ) * p) ^ m ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (n * p / 2) := by
    have := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (n : ℝ) * p / 2) m
    rw [div_le_iff₀ (by positivity), div_pow] at this
    have hm' : ((n : ℝ) * p) ^ m ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (n * p / 2) := by
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      rw [div_le_iff₀ h2m] at this
      linarith [this, show Real.exp ((n : ℝ) * p / 2) * (m.factorial : ℝ) * 2 ^ m =
        2 ^ m * (m.factorial : ℝ) * Real.exp ((n : ℝ) * p / 2) by ring]
    have h6 : (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ 2 ^ k * (k.factorial : ℝ) := by
      have a1 : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hm.le
      have a2 : (m.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hm.le
      exact mul_le_mul a1 a2 (by positivity) (by positivity)
    calc ((n : ℝ) * p) ^ m ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (n * p / 2) := hm'
      _ ≤ 2 ^ k * (k.factorial : ℝ) * Real.exp (n * p / 2) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
  calc (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)
      ≤ (n : ℝ) ^ m * p ^ m * ((1 - p) ^ (n - k)) := by
        have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hp0 m)
        exact mul_le_mul this h2 (pow_nonneg hq0 _) (by positivity)
    _ ≤ ((n : ℝ) * p) ^ m * (Real.exp k * Real.exp (-(n * p))) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ ≤ (2 ^ k * (k.factorial : ℝ) * Real.exp (n * p / 2)) * (Real.exp k * Real.exp (-(n * p))) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 2 ^ k * (k.factorial : ℝ) * Real.exp k * Real.exp (-(n * p / 2)) := by
        have : Real.exp (n * p / 2) * Real.exp (-(n * p)) = Real.exp (-(n * p / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (2 ^ k * (k.factorial : ℝ) * Real.exp (n * p / 2)) * (Real.exp k * Real.exp (-(n * p)))
            = 2 ^ k * (k.factorial : ℝ) * Real.exp k *
              (Real.exp (n * p / 2) * Real.exp (-(n * p))) := by ring
          _ = _ := by rw [this]

/-- Lower bound: `G_{n,k}(p) ≥ k (1 - D_k e^{-np/2})` for `k ≤ n`. -/
lemma G_ge (n k : ℕ) (hkn : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (k : ℝ) * (1 - D k * Real.exp (-(n * p / 2))) ≤ G n k p := by
  set w : ℕ → ℝ := fun m => (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => w_nonneg hp0 hp1
  -- min(k,m) ≥ k - k·1{m<k}
  have hG : (k : ℝ) - k * ∑ m ∈ range k, w m ≤ G n k p := by
    have hsub : range k ⊆ range (n + 1) := range_subset_range.mpr (by omega)
    have e1 : ∑ m ∈ range k, w m = ∑ m ∈ range (n + 1), if m < k then w m else 0 := by
      rw [← sum_filter]
      congr 1
      ext m; simp only [mem_filter, mem_range]; omega
    rw [e1]
    have e2 : (k : ℝ) = ∑ m ∈ range (n + 1), (k : ℝ) * w m := by
      rw [← mul_sum, hw, sum_one, mul_one]
    rw [e2, mul_sum, ← sum_sub_distrib]
    unfold G
    refine sum_le_sum (fun m _ => ?_)
    by_cases hmk : m < k
    · simp only [hmk, if_true]
      have : ((min k m : ℕ) : ℝ) = m := by rw [min_eq_right hmk.le]
      rw [this, hw]
      simp only
      have := hw0 m
      rw [hw] at this
      simp only at this
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    · simp only [hmk, if_false, mul_zero, sub_zero]
      have : ((min k m : ℕ) : ℝ) = k := by rw [min_eq_left (by omega)]
      rw [this, hw]
      simp only
      ring_nf
      exact le_refl _
  have hsmall : ∑ m ∈ range k, w m ≤ D k * Real.exp (-(n * p / 2)) := by
    calc ∑ m ∈ range k, w m
        ≤ ∑ m ∈ range k, 2 ^ k * (k.factorial : ℝ) * Real.exp k * Real.exp (-(n * p / 2)) :=
          sum_le_sum (fun m hm => w_small hkn (mem_range.mp hm) hp0 hp1)
      _ = D k * Real.exp (-(n * p / 2)) := by
          rw [sum_const, card_range, nsmul_eq_mul]; unfold D; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hsmall hk0]

lemma G_zero (n k : ℕ) : G n k 0 = 0 := by
  unfold G
  refine sum_eq_zero (fun m _ => ?_)
  cases m with
  | zero => simp
  | succ m => simp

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

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (xs : ℝ) (hxs : IsRightEndpoint μ xs) (k : ℕ) :
    Tendsto (fun n : ℕ => prophetVal μ n k) atTop (nhds (k * xs)) := by
  obtain ⟨ht0, ht1, hanti, -⟩ := tailF_facts μ
  have hxs0 : 0 ≤ xs := by
    by_contra h
    push Not at h
    have h1 := hxs.1
    rw [cdf_eq_real] at h1
    have h2 : μ.real (Iic xs) ≤ μ.real (Iio 0) := measureReal_mono (Iic_subset_Iio.mpr h)
    have h3 : μ.real (Iio (0 : ℝ)) = 0 := by simp [Measure.real, hμ]
    linarith
  have hzero : ∀ u, xs ≤ u → tailF μ u = 0 := by
    intro u hu
    have := ht0 u
    have h2 : cdf μ xs ≤ cdf μ u := (cdf μ).mono hu
    rw [hxs.1] at h2
    unfold tailF at this ⊢
    linarith [cdf_le_one μ u]
  -- representation on `(0, x*]`
  have hrep : ∀ n : ℕ, k ≤ n → prophetVal μ n k = ∫ u in Ioc 0 xs, G n k (tailF μ u) := by
    intro n hkn
    rw [prophet_layer_cake μ hμ n k hkn]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun u hu => ?_)
    have hu' : xs ≤ u := by
      obtain ⟨h1, h2⟩ := hu
      simp only [Set.mem_Ioi] at h1
      by_contra h; push Not at h
      exact h2 ⟨h1, h.le⟩
    show G n k (tailF μ u) = 0
    rw [hzero u hu', G_zero]
  have hup : ∀ n : ℕ, k ≤ n → prophetVal μ n k ≤ k * xs := by
    intro n hkn
    rw [hrep n hkn]
    calc ∫ u in Ioc 0 xs, G n k (tailF μ u) ≤ ∫ u in Ioc 0 xs, (k : ℝ) :=
          setIntegral_mono_on (Gf_intOn μ n k 0 xs) (integrableOn_const measure_Ioc_lt_top.ne)
            measurableSet_Ioc (fun u _ => G_le_k n k (ht0 u) (ht1 u))
      _ = k * xs := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hxs0, smul_eq_mul, sub_zero, mul_comm]
  have hlow : ∀ s, 0 ≤ s → s ≤ xs → ∀ n : ℕ, k ≤ n →
      s * ((k : ℝ) * (1 - D k * Real.exp (-(n * tailF μ s / 2)))) ≤ prophetVal μ n k := by
    intro s hs0 hsx n hkn
    rw [hrep n hkn]
    have hsub : ∫ u in Ioc 0 s, G n k (tailF μ u) ≤ ∫ u in Ioc 0 xs, G n k (tailF μ u) :=
      setIntegral_mono_set (Gf_intOn μ n k 0 xs)
        (Eventually.of_forall fun u => G_nonneg n k (ht0 u) (ht1 u))
        (Eventually.of_forall (Ioc_subset_Ioc_right hsx))
    refine le_trans ?_ hsub
    have := setIntegral_ge_of_const_le_real (μ := volume) (s := Ioc 0 s)
      (c := (k : ℝ) * (1 - D k * Real.exp (-(n * tailF μ s / 2))))
      (f := fun u => G n k (tailF μ u)) measurableSet_Ioc measure_Ioc_lt_top.ne
      (fun u hu => ?_) (Gf_intOn μ n k 0 s)
    · rw [Real.volume_real_Ioc_of_le hs0, sub_zero] at this
      linarith
    · refine le_trans ?_ (G_ge n k hkn (ht0 u) (ht1 u))
      have hmono : tailF μ s ≤ tailF μ u := hanti hu.2
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : Real.exp (-(n * tailF μ u / 2)) ≤ Real.exp (-(n * tailF μ s / 2)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hmono hn0
        linarith
      have := mul_le_mul_of_nonneg_left this (D_nonneg k)
      nlinarith
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l < 0
    · filter_upwards [eventually_ge_atTop k] with n hn
      have := hlow 0 le_rfl hxs0 n hn
      linarith
    push Not at hl0
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hl; simp at hl; linarith
      · exact h
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hxpos : 0 < xs := by
      by_contra h; push Not at h
      have : (k : ℝ) * xs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkr.le h
      linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (l / k + xs) / 2 := ⟨_, rfl⟩
    have hlk : l / k < xs := by rw [div_lt_iff₀ hkr]; linarith
    have hs1 : l / k < s := by rw [hs]; linarith
    have hs2 : s < xs := by rw [hs]; linarith
    have hs0 : 0 ≤ s := by have : 0 ≤ l / k := div_nonneg hl0 hkr.le
                           linarith
    have hp0 : 0 < tailF μ s := by
      unfold tailF; have := hxs.2 s hs2; linarith
    have hl' : l < s * k := by rw [div_lt_iff₀ hkr] at hs1; linarith
    -- s k (1 - D e^{-n p/2}) → s k
    have hlim : Tendsto (fun n : ℕ => s * ((k : ℝ) * (1 - D k * Real.exp (-(n * tailF μ s / 2)))))
        atTop (nhds (s * ((k : ℝ) * (1 - D k * 0)))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_const_nhds.mul ?_)))
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * tailF μ s / 2) atTop atTop := by
        have := tendsto_natCast_atTop_atTop.atTop_mul_const (r := tailF μ s / 2) (by positivity)
        refine this.congr (fun n => ?_)
        ring
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    rw [mul_zero, sub_zero, mul_one, mul_comm] at hlim
    rw [mul_comm] at hl'
    filter_upwards [hlim.eventually (lt_mem_nhds hl'), eventually_ge_atTop k] with n h1 h2
    exact lt_of_lt_of_le h1 (hlow s hs0 hs2.le n h2)
  · intro u hu
    filter_upwards [eventually_ge_atTop k] with n hn
    exact lt_of_le_of_lt (hup n hn) hu
