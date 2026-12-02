-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_cstar
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:22:02.693379+00:00
-- url     : https://prove2.me/submissions/4557661f-68cb-44f6-a723-a6dbda3a6255
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_79.hex_11.Thm_OfflineStochMatch_Attenuation_side_lc_two
import Theorems.hex_93.hex_11.Thm_OfflineStochMatch_Attenuation_side_lc_ge3

namespace OfflineStochMatch.Attenuation.SplitAux

open intervalIntegral

noncomputable def I (i : ℕ) (K : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ i * Real.exp (-(v * K))

lemma int_exp_en0 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I i K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow]; ring

lemma int_exp_en1 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, v * Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I (i + 1) K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      v * Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow, pow_succ]; ring

lemma I_ibp (i : ℕ) (K : ℝ) : K * I (i + 1) K = (i + 1 : ℝ) * I i K - Real.exp (-K) := by
  have hF : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => v ^ (i + 1) * Real.exp (-(v * K)))
      ((i + 1 : ℝ) * (v ^ i * Real.exp (-(v * K))) - K * (v ^ (i + 1) * Real.exp (-(v * K)))) v := by
    intro v _
    have h1 := hasDerivAt_pow (i + 1) v
    have h2' : HasDerivAt (fun v : ℝ => -(v * K)) (-K) v := by
      exact (hasDerivAt_mul_const (x := v) K).fun_neg
    have h2 := h2'.exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have := integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  unfold I
  simp only [one_pow, one_mul, zero_pow (Nat.succ_ne_zero i), zero_mul, sub_zero] at this
  linarith

lemma I_ibp0 (K : ℝ) : K * I 0 K = 1 - Real.exp (-K) := by
  have hF : ∀ v ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => Real.exp (-(v * K)))
      (-(K * Real.exp (-(v * K)))) v := by
    intro v _
    have h2' : HasDerivAt (fun v : ℝ => -(v * K)) (-K) v := by
      exact (hasDerivAt_mul_const (x := v) K).fun_neg
    refine h2'.exp.congr_deriv ?_
    ring
  have := integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at this
  unfold I
  simp only [pow_zero, one_mul, zero_mul, neg_zero, Real.exp_zero] at this ⊢
  linarith

/-- Poisson integration-by-parts identity:
`1 - (1+K)Ψ + KΨ₁ - ΘΦ₁ + ΘΦ₀ = 0` in `I`-sum form, with `n = m + 1`. -/
lemma poisson_identity (K Θ : ℝ) (m : ℕ) :
    1 - (1 + K) * (∑ i ∈ Finset.range (m + 1), Θ ^ i / (i.factorial : ℝ) * I i K)
      + K * (∑ i ∈ Finset.range (m + 1), Θ ^ i / (i.factorial : ℝ) * I (i + 1) K)
      - Θ * (∑ i ∈ Finset.range m, Θ ^ i / (i.factorial : ℝ) * I (i + 1) K)
      + Θ * (∑ i ∈ Finset.range m, Θ ^ i / (i.factorial : ℝ) * I i K) = 0 := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero,
      add_zero]
    have h1 := I_ibp 0 K
    have h0 := I_ibp0 K
    simp only [Nat.cast_zero, zero_add, one_mul] at h1
    linarith
  | succ m ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    have h1 := I_ibp (m + 1) K
    have h2 := I_ibp m K
    have hf : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfz : (m.factorial : ℝ) ≠ 0 := by positivity
    obtain ⟨w, hw⟩ : ∃ w, w = Θ ^ m / (m.factorial : ℝ) := ⟨_, rfl⟩
    have hw1 : Θ ^ (m + 1) / ((m + 1).factorial : ℝ) = Θ * w / ((m : ℝ) + 1) := by
      rw [hf, pow_succ, hw]; field_simp
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have key : -(1 + K) * (Θ ^ (m + 1) / ((m + 1).factorial : ℝ) * I (m + 1) K)
        + K * (Θ ^ (m + 1) / ((m + 1).factorial : ℝ) * I (m + 1 + 1) K)
        - Θ * (w * I (m + 1) K)
        + Θ * (w * I m K) = 0 := by
      rw [hw1]
      push_cast at h1 h2
      field_simp
      linear_combination Θ * w * h1 - Θ * w * h2
    rw [← hw] at ih ⊢
    linear_combination ih + key

lemma prod_hasDerivAt {ι : Type} [DecidableEq ι] (D : Finset ι) (a : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∏ g ∈ D, (1 - t * a g))
      (-∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - t * a g)) t := by
  have h := HasDerivAt.fun_finsetProd (u := D) (f := fun g t => 1 - t * a g) (f' := fun g => -a g)
    (x := t) (fun g _ => by
      simpa using ((hasDerivAt_id t).mul_const (a g)).const_sub 1)
  refine h.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro f _
  simp only [smul_eq_mul]; ring

/-- `Σ_f r_f a_f ∫ Π_{g≠f}(1 - v a_g) = 1 - Π(1-a_g) - Σ_f p_f a_f ∫ Π_{g≠f}(1 - v a_g)`. -/
lemma B_identity {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) :
    ∑ f ∈ D, (1 - p f) * a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)
      = 1 - ∏ g ∈ D, (1 - a g)
        - ∑ f ∈ D, p f * a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
  have hint := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => prod_hasDerivAt D a t) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum
    (fun f _ => by apply Continuous.intervalIntegrable; fun_prop)] at hint
  simp only [one_mul, zero_mul, sub_zero, Finset.prod_const_one] at hint
  have e : ∀ f ∈ D, (1 - p f) * a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) =
      (∫ v in (0:ℝ)..1, a f * ∏ g ∈ D.erase f, (1 - v * a g))
        - p f * a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
    intro f _
    rw [intervalIntegral.integral_const_mul]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
  linarith

lemma filter_card_lt_one {ι : Type} [DecidableEq ι] (E : Finset ι) (x y : ι → ℝ) :
    ∑ F ∈ E.powerset.filter (fun F => F.card < 1), (∏ g ∈ F, x g) * ∏ g ∈ E \ F, y g
      = ∏ g ∈ E, y g := by
  have : E.powerset.filter (fun F => F.card < 1) = {∅} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
      Nat.lt_one_iff, Finset.card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
  rw [this, Finset.sum_singleton, Finset.prod_empty, one_mul, Finset.sdiff_empty]

/-- The local expression rewritten as "Bernoulli term − Poisson term + corrections". -/
lemma lc_form2 {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (c K Θ : ℝ) (m : ℕ)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2))) (B : ℝ) :
    1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (m + 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (m + 1), (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range m, (v * Θ) ^ i / (i.factorial : ℝ))
      + B
    = B - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range m, (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (m + 1), (v * Θ) ^ i / (i.factorial : ℝ))
        - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (m + 1), (v * Θ) ^ i / (i.factorial : ℝ))
           - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range m, (v * Θ) ^ i / (i.factorial : ℝ)))) := by
  have hid := poisson_identity K Θ m
  rw [← int_exp_en0, ← int_exp_en1, ← int_exp_en1, ← int_exp_en0] at hid
  set Ψ := ∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (m + 1), (v * Θ) ^ i / (i.factorial : ℝ)
  set Ψ1 := ∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (m + 1), (v * Θ) ^ i / (i.factorial : ℝ)
  set Φ1 := ∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range m, (v * Θ) ^ i / (i.factorial : ℝ)
  set Φ0 := ∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range m, (v * Θ) ^ i / (i.factorial : ℝ)
  have e1 : ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * Ψ
        - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (Ψ1 - c * (1 - p f) * Φ1)) =
      (K - ∑ f ∈ D, a f) * Ψ - (K - ∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) * Ψ1
        + (Θ - c * ∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) * Φ1 := by
    rw [hK, hΘ]
    simp only [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _; ring
  rw [e1]
  linear_combination hid

end OfflineStochMatch.Attenuation.SplitAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.SplitAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 2 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · obtain rfl : n = 2 := by omega
    have hc' : c = if R ≤ 1 then 1 else 1 / R := by rw [hc]; norm_num
    have key := side_lc_two D a p hp ha R c K Θ hR hc' hK hΘ hbud
    have hV : ∀ f ∈ D, (1 - p f) * a f *
        ∫ v in (0 : ℝ)..1,
          ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < 2 - 1),
            (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g)
        = (1 - p f) * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
      intro f _
      congr 1
      apply intervalIntegral.integral_congr
      intro v _
      exact filter_card_lt_one (D.erase f) (fun g => v * (1 - p g) * a g) (fun g => 1 - v * a g)
    rw [Finset.sum_congr rfl hV]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.add_sub_cancel]
    rw [lc_form2 D a p c K Θ 1 hK (by rw [hΘ, hR])]
    rw [B_identity]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
      mul_one] at key ⊢
    linarith
  · exact side_lc_ge3 D a p n h3 hp ha R c K Θ hR hc hK hΘ hbud
