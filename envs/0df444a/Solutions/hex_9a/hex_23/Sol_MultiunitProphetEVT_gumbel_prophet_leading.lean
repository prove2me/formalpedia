-- Prove2me | solution 1 for MultiunitProphetEVT.gumbel_prophet_leading
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:33:43.317106+00:00
-- url     : https://prove2.me/submissions/db9d547f-bd17-4a6a-a4d5-f71711404be4

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_ff.hex_7d.Thm_MultiunitProphetEVT_prophet_layer_cake
import Theorems.hex_d7.hex_0e.Thm_MultiunitProphetEVT_gumbel_tail_integral
import Theorems.hex_e1.hex_03.Thm_MultiunitProphetEVT_gumbel_U_ratio
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos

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

private lemma quantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hp0 : 0 < p)
    (hq1 : q < 1) (hpq : p ≤ q) : ResAllocGaps.quantile μ p ≤ ResAllocGaps.quantile μ q := by
  rw [quantile_le_iff μ hp0 (lt_of_le_of_lt hpq hq1)]
  exact le_trans hpq ((quantile_le_iff μ (lt_of_lt_of_le hp0 hpq) hq1 _).mp le_rfl)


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

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) (k : ℕ) :
    Tendsto (fun n : ℕ => prophetVal μ n k / U μ n) atTop (nhds k) := by
  obtain ⟨ht0, ht1, hanti, hmeas⟩ := tailF_facts μ
  obtain ⟨hint, hneg⟩ := gumbel_tail_integral μ hμ hD
  have hratio := gumbel_U_ratio μ hμ hD
  have hUpos := U_eventually_pos μ hμ 0 hD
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
      s * ((k : ℝ) * (1 - D k * Real.exp (-(n * tailF μ s / 2)))) ≤ prophetVal μ n k := by
    intro n hkn s hs0
    obtain ⟨heq, hIs⟩ := hsplit n hkn s hs0
    rw [heq]
    have hpos : 0 ≤ ∫ u in Ioi s, G n k (tailF μ u) :=
      setIntegral_nonneg measurableSet_Ioi (fun u _ => G_nonneg n k (ht0 u) (ht1 u))
    have := setIntegral_ge_of_const_le_real (μ := volume) (s := Ioc 0 s)
      (c := (k : ℝ) * (1 - D k * Real.exp (-(n * tailF μ s / 2))))
      (f := fun u => G n k (tailF μ u)) measurableSet_Ioc measure_Ioc_lt_top.ne
      (fun u hu => ?_) (Gf_intOn μ n k 0 s)
    · rw [Real.volume_real_Ioc_of_le hs0, sub_zero] at this
      linarith
    · refine le_trans ?_ (G_ge n k hkn (ht0 u) (ht1 u))
      have hmono : tailF μ s ≤ tailF μ u := hanti hu.2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : Real.exp (-(n * tailF μ u / 2)) ≤ Real.exp (-(n * tailF μ s / 2)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hmono hn0
        linarith
      have := mul_le_mul_of_nonneg_left this (D_nonneg k)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  have hP0 : ∀ n : ℕ, k ≤ n → 0 ≤ prophetVal μ n k := by
    intro n hkn
    have := hlow n hkn 0 le_rfl
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l < 0
    · filter_upwards [eventually_ge_atTop k, hUpos] with n hn hU
      exact lt_of_lt_of_le hl0 (div_nonneg (hP0 n hn) hU.le)
    push Not at hl0
    have hkpos : (0 : ℝ) < k := lt_of_le_of_lt hl0 hl
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - l / k := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ, sub_pos, div_lt_one hkpos]; exact hl
    -- choose `c ≥ 2` with `D e^{-c/2} < δ/2`
    have hev : ∀ᶠ c : ℝ in atTop, D k * Real.exp (-(c / 2)) < δ / 2 := by
      have h1 : Tendsto (fun c : ℝ => D k * Real.exp (-(c / 2))) atTop (nhds (D k * 0)) :=
        tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_div_const two_pos))
      rw [mul_zero] at h1
      exact h1.eventually (gt_mem_nhds (by linarith))
    obtain ⟨c, hc1, hc2⟩ := (hev.and (eventually_ge_atTop 2)).exists
    have hcpos : 0 < c := by linarith
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - δ / 2) * ((k : ℝ) * (1 - δ / 2)) := ⟨_, rfl⟩
    have hAl : l < A := by
      rw [hA]
      have : l = k * (1 - δ) := by rw [hδ]; field_simp; ring
      rw [this]
      nlinarith [sq_nonneg δ]
    have hr := (hratio (1 / c) (by positivity)).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ => (1 - δ / 2) * (U μ (1 / c * n) / U μ n) *
        ((k : ℝ) * (1 - δ / 2))) atTop (nhds A) := by
      rw [hA]
      have := (hr.const_mul (1 - δ / 2)).mul_const ((k : ℝ) * (1 - δ / 2))
      rwa [mul_one] at this
    have hUc : ∀ᶠ n : ℕ in atTop, 0 < U μ (1 / c * n) := by
      have h2 := hr.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [h2, hUpos] with n h h'
      simp only [Function.comp_apply] at h
      exact (div_pos_iff_of_pos_right h').mp h
    have hbig : ∀ᶠ n : ℕ in atTop, 1 < 1 / c * n := by
      have : Tendsto (fun n : ℕ => 1 / c * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
      exact this.eventually (eventually_gt_atTop 1)
    filter_upwards [hlim.eventually (lt_mem_nhds hAl), eventually_ge_atTop k, hUpos, hUc, hbig]
      with n h1 hkn hU hUc' hb
    -- `s = (1 - δ/2) U(n/c)` lies below `U(n/c)`, so `n F̄(s) ≥ c`
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 - δ / 2) * U μ (1 / c * n) := ⟨_, rfl⟩
    have hδ2 : δ / 2 < 1 := by
      have : δ ≤ 1 := by rw [hδ]; have := div_nonneg hl0 hkpos.le; linarith
      linarith
    have hs0 : 0 ≤ s := by rw [hs]; have : 0 < 1 - δ / 2 := by linarith
                           positivity
    have hsU : s < U μ (1 / c * n) := by rw [hs]; nlinarith
    have htail := tail_gt_of_lt_U μ hb hsU
    have hn0 : (0 : ℝ) < n := by
      have : (0 : ℝ) < 1 / c * n := by linarith
      by_contra h; push Not at h
      have : 1 / c * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    have hcn : c ≤ n * tailF μ s := by
      have : 1 / (1 / c * (n : ℝ)) = c / n := by field_simp
      rw [this, div_lt_iff₀ hn0] at htail
      linarith
    have hexp : Real.exp (-(n * tailF μ s / 2)) ≤ Real.exp (-(c / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlow' := hlow n hkn s hs0
    have hD' : D k * Real.exp (-(n * tailF μ s / 2)) ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_left hexp (D_nonneg k)
      linarith
    have hge : (1 - δ / 2) * U μ (1 / c * n) * ((k : ℝ) * (1 - δ / 2)) ≤ prophetVal μ n k := by
      refine le_trans ?_ hlow'
      rw [← hs]
      have : (k : ℝ) * (1 - δ / 2) ≤ (k : ℝ) * (1 - D k * Real.exp (-(n * tailF μ s / 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0
      exact mul_le_mul_of_nonneg_left this hs0
    rw [lt_div_iff₀ hU]
    have : (1 - δ / 2) * (U μ (1 / c * n) / U μ n) * ((k : ℝ) * (1 - δ / 2)) * U μ n =
        (1 - δ / 2) * U μ (1 / c * n) * ((k : ℝ) * (1 - δ / 2)) := by
      field_simp
    have h1' := mul_lt_mul_of_pos_right h1 hU
    rw [this] at h1'
    linarith
  · intro u hu
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + (u - k) / (2 * (k + 1)) := ⟨_, rfl⟩
    have hk1 : (0 : ℝ) < k + 1 := by linarith
    have hc1 : 1 < c := by
      rw [hc]; have : 0 < (u - k) / (2 * (k + 1)) := div_pos (by linarith) (by positivity)
      linarith
    have hkc : (k : ℝ) * c < u := by
      rw [hc, mul_add, mul_one]
      have : (k : ℝ) * ((u - k) / (2 * (k + 1))) < u - k := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    filter_upwards [(hneg c hc1).eventually (gt_mem_nhds (show (0 : ℝ) < u - k * c by linarith)),
      eventually_ge_atTop k, hUpos] with n h1 hkn hU
    have h2 := hup n hkn (c * U μ n) (by positivity)
    rw [div_lt_iff₀ hU]
    rw [div_lt_iff₀ hU] at h1
    nlinarith
