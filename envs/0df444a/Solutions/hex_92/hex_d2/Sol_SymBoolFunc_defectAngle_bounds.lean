-- Prove2me | solution 1 for SymBoolFunc.defectAngle_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:47.170589+00:00
-- url     : https://prove2.me/submissions/7c23f53c-296e-4570-9744-ec59ba3ec862

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Theorems.hex_fc.hex_c1.Thm_SymBoolFunc_log_choose_middle_sub_le

section

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

theorem binomialWeight_eq (n k : ℕ) (p : ℝ) :
    binomialWeight n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  simp [binomialWeight, bernsteinPolynomial]

theorem binomialWeight_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ binomialWeight n k p := by
  rw [binomialWeight_eq]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset MeasureTheory ProbabilityTheory Set
open scoped unitInterval ProbabilityTheory

/-- Hoeffding's lemma for one Bernoulli trial, in explicit scalar form. -/
theorem bernoulli_exp_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  let q : I := ⟨p, hp⟩
  let μ := bernoulliMeasure (1 : ℝ) 0 q
  have hb : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q measurableSet_Icc.compl
      (by simp) (by simp)
  have hm : (∫ x, x ∂μ) = p := by
    simp [μ, integral_bernoulliMeasure, q]
  have h := hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ ↦ x)
    (by fun_prop : AEMeasurable (fun x : ℝ ↦ x) μ) hb
  have hbound := h.mgf_le t
  rw [hm] at hbound
  convert hbound using 1 <;>
    norm_num [mgf, μ, integral_bernoulliMeasure, q, neg_mul]; ring

/-- Exact centered moment-generating formula for a binomial distribution. -/
theorem binomial_exp_sum_centered (n : ℕ) (p t : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p * Real.exp (t * (k.val - n * p))) =
      (p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)) ^ n := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [binomialWeight_eq, mul_pow, mul_pow]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have he : (k.val : ℝ) * (t * (1 - p)) + ((n - k.val : ℕ) : ℝ) * (-t * p) =
      t * (k.val - n * p) := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
    ring
  rw [← he, Real.exp_add]
  ring

theorem binomial_exp_sum_le (n : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p * Real.exp (t * (k.val - n * p))) ≤
      Real.exp (n * t ^ 2 / 8) := by
  rw [binomial_exp_sum_centered]
  calc
    _ ≤ (Real.exp (t ^ 2 / 8)) ^ n := by
      gcongr
      · exact add_nonneg (mul_nonneg hp.1 (Real.exp_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_nonneg _))
      · exact bernoulli_exp_le hp t
    _ = Real.exp (n * t ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- A finite-sum Chernoff bound, with the exponential parameter allowed either sign. -/
theorem binomial_chernoff {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1)) (t u : ℝ)
    (hevent : ∀ k ∈ s, t * u ≤ t * (k - n * p)) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (n * t ^ 2 / 8 - t * u) := by
  have hmul : Real.exp (t * u) * (∑ k ∈ s, binomialWeight n k p) ≤
      Real.exp (n * t ^ 2 / 8) := by
    calc
      _ = ∑ k ∈ s, binomialWeight n k p * Real.exp (t * u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ k ∈ s, binomialWeight n k p * Real.exp (t * (k - n * p)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hevent k hk))
          (binomialWeight_nonneg n k hp)
      _ ≤ ∑ k ∈ Finset.range (n + 1),
          binomialWeight n k p * Real.exp (t * (k - n * p)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro k _ _
        exact mul_nonneg (binomialWeight_nonneg n k hp) (Real.exp_nonneg _)
      _ ≤ Real.exp (n * t ^ 2 / 8) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact binomial_exp_sum_le n hp t
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rwa [mul_comm]

/-- The left-tail bound with Hoeffding's exact exponent. -/
theorem binomial_lower_tail_bound {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1))
    {u : ℝ} (hu : 0 ≤ u) (hevent : ∀ k ∈ s, (k : ℝ) - n * p ≤ -u) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (-2 * u ^ 2 / n) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht : -4 * u / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hnr.le
  have h := binomial_chernoff hp s hs (-4 * u / n) (-u)
    (fun k hk ↦ mul_le_mul_of_nonpos_left (hevent k hk) ht)
  convert h using 1
  congr 1
  field_simp
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

theorem log_choose_endpoint_le {n t u : ℕ} (hn : 0 < n) (heq : 2 * t + u = n) :
    Real.log (n.choose t) ≤ (n : ℝ) * Real.log 2 - (u : ℝ) ^ 2 / (2 * n) := by
  have ht : t ≤ n := by omega
  have hnR : (2 : ℝ) * t + u = n := by exact_mod_cast heq
  have hb := binomial_lower_tail_bound hn (p := (1 / 2 : ℝ)) (by norm_num) {t}
    (by simpa using (show t < n + 1 by omega))
    (u := (u : ℝ) / 2) (by positivity) (by
      intro k hk
      have hk' : k = t := mem_singleton.mp hk
      rw [hk']
      linarith)
  simp only [sum_singleton, binomialWeight_eq,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hb
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ht] at hb
  have hc : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos ht
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have he := Real.log_le_log (mul_pos hc hp) hb
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  rw [Real.log_mul hc.ne' hp.ne', Real.log_pow, hl, Real.log_exp] at he
  have hid : -2 * ((u : ℝ) / 2) ^ 2 / n = -(u : ℝ) ^ 2 / (2 * n) := by ring
  rw [hid] at he
  simp only [mul_neg, neg_div] at he
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex
open scoped Real

/-- `(b² - a²)/2 ≤ log cos a - log cos b` for `0 ≤ a ≤ b < π/2`. -/
theorem log_cos_gain {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π / 2) :
    (b ^ 2 - a ^ 2) / 2 ≤ Real.log (Real.cos a) - Real.log (Real.cos b) := by
  let h : ℝ → ℝ := fun x ↦ -Real.log (Real.cos x) - x ^ 2 / 2
  have hcos : ∀ x ∈ Set.Ico 0 (π / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hderiv : ∀ x ∈ Set.Ico 0 (π / 2), HasDerivAt h (Real.tan x - x) x := by
    intro x hx
    have hc := hcos x hx
    have h1 : HasDerivAt (fun x ↦ Real.log (Real.cos x)) (-Real.sin x / Real.cos x) x := by
      have := (Real.hasDerivAt_cos x).log hc.ne'
      simpa [neg_div] using this
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    convert h1.neg.sub h2 using 1 <;> try with_reducible_and_instances rfl
    rw [Real.tan_eq_sin_div_cos]; ring
  have hmono : MonotoneOn h (Set.Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2))
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
      linarith [Real.le_tan hx.1.le hx.2]
  have := hmono ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab
  simp only [h] at this
  linarith

theorem choose_add_one_le_two_pow {n t : ℕ} (ht : t < n) : n.choose t + 1 ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose]
  have hsub : ({t, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have := Finset.sum_le_sum_of_subset (f := fun k ↦ n.choose k) hsub
  rw [Finset.sum_pair (by omega), Nat.choose_self] at this
  exact this

/-- The characterizing properties of the defect angle in Definition `def:defect-angle`. -/
theorem defectAngle_spec {n t : ℕ} (ht : 2 * t < n) :
    0 < defectAngle n t ∧ defectAngle n t < π ∧
      (2 * Real.cos (defectAngle n t / 2)) ^ n = n.choose t := by
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hC1 : (1 : ℝ) ≤ n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have hC2 : (n.choose t : ℝ) < 2 ^ n := by
    have := choose_add_one_le_two_pow (n := n) (t := t) (by omega)
    have h : ((n.choose t + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h; linarith
  set r := (n.choose t : ℝ) ^ (1 / (n : ℝ)) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hC1 (by positivity)
  have hr2 : r < 2 := by
    have h2 : ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 2 := by
      rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn.ne']
    rw [← h2]
    exact Real.rpow_lt_rpow (by positivity) hC2 (by positivity)
  have hv0 : 0 < r / 2 := by linarith
  have hv1 : r / 2 < 1 := by linarith
  have hhalf : defectAngle n t / 2 = Real.arccos (r / 2) := by
    rw [defectAngle, ← hr]; ring
  refine ⟨?_, ?_, ?_⟩
  · have := Real.arccos_pos.mpr hv1
    rw [defectAngle, ← hr]; linarith
  · have := Real.arccos_lt_pi_div_two.mpr hv0
    rw [defectAngle, ← hr]; linarith
  · rw [hhalf, Real.cos_arccos (by linarith) hv1.le, show 2 * (r / 2) = r by ring, hr, one_div,
      Real.rpow_inv_natCast_pow (by positivity) hn.ne']

set_option maxHeartbeats 1000000 in
/-- Lemma `lem:angles-and-weights`(d). -/
theorem defectAngle_bounds__sol {n t : ℕ} (hn : 2 ≤ n) (ht : 2 * t < n)
    (hu : ((n - 2 * t : ℕ) : ℝ) ≤ n / 128) :
    1.99 * ((n - 2 * t : ℕ) : ℝ) / n ≤ defectAngle n t ∧
      defectAngle n t ≤
        2.017 * ((n - 2 * t : ℕ) : ℝ) / n + Real.sqrt (8 * Real.log (n + 1) / n) := by
  obtain ⟨hα0, hαπ, hspec⟩ := defectAngle_spec ht
  set α := defectAngle n t
  set u := n - 2 * t with hudef
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hcpos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlogC : Real.log (n.choose t) = n * (Real.log 2 + Real.log (Real.cos (α / 2))) := by
    rw [← hspec, Real.log_pow, Real.log_mul (by norm_num) hcpos.ne']
  set x := (u : ℝ) / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 128 := by rw [hx, div_le_iff₀ hn0]; linarith
  constructor
  · -- lower bound via Hoeffding
    have hH := log_choose_endpoint_le (n := n) (t := t) (u := u) (by omega) (by omega)
    rw [hlogC] at hH
    set w := (u : ℝ) ^ 2 / (2 * n ^ 2) with hw
    have hlc : Real.log (Real.cos (α / 2)) ≤ -w := by
      rw [hw]
      have : (n : ℝ) * Real.log (Real.cos (α / 2)) ≤ -((u : ℝ) ^ 2 / (2 * n)) := by linarith
      rw [show -((u : ℝ) ^ 2 / (2 * n ^ 2)) = -((u : ℝ) ^ 2 / (2 * n)) / n by field_simp]
      rw [le_div_iff₀ hn0]; linarith
    have hcos_le : Real.cos (α / 2) ≤ Real.exp (-w) := by
      rw [← Real.exp_log hcpos]; exact Real.exp_le_exp.mpr hlc
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := by
      rw [hw, show (u : ℝ) ^ 2 / (2 * n ^ 2) = x ^ 2 / 2 by rw [hx]; field_simp]
      nlinarith
    have hexp : Real.exp (-w) ≤ 1 - w + 3 / 4 * w ^ 2 := by
      have := Real.exp_bound (x := -w) (by rw [abs_neg, abs_of_nonneg hw0]; exact hw1) (n := 2)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
        Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
        Nat.factorial_one, div_one, abs_neg, sq_abs, Nat.succ_eq_add_one, Nat.reduceAdd,
        Nat.cast_ofNat, Nat.factorial_two, abs_le, neg_le_sub_iff_le_add, add_neg_le_iff_le_add,
        tsub_le_iff_right] at this
      linarith [this.2]
    have hcosb := Real.one_sub_sq_div_two_le_cos (x := α / 2)
    have hα2 : (1.99 * x) ^ 2 ≤ α ^ 2 := by
      have hw' : w = x ^ 2 / 2 := by rw [hw, hx]; field_simp
      have h1 : w - 3 / 4 * w ^ 2 ≤ (α / 2) ^ 2 / 2 := by linarith [hcosb, hcos_le, hexp]
      rw [hw'] at h1
      have hxx : x ^ 2 ≤ 1 / 16384 := by nlinarith
      have h2 : x ^ 2 * x ^ 2 ≤ x ^ 2 * (1 / 16384) := mul_le_mul_of_nonneg_left hxx (sq_nonneg x)
      nlinarith
    have hle := (pow_le_pow_iff_left₀ (by positivity) hα0.le two_ne_zero).mp hα2
    rw [show 1.99 * (u : ℝ) / n = 1.99 * x by rw [hx]; ring]
    exact hle
  · -- upper bound via the central binomial coefficient
    have hmid : (2 : ℝ) ^ n ≤ (n + 1) * n.choose (n / 2) := by
      have h1 : ∑ k ∈ Finset.range (n + 1), n.choose k ≤
          ∑ k ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k n
      rw [Nat.sum_range_choose, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      exact_mod_cast h1
    have hcm : (0 : ℝ) < n.choose (n / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
    have hlogmid : n * Real.log 2 - Real.log (n + 1) ≤ Real.log (n.choose (n / 2)) := by
      have := Real.log_le_log (by positivity) hmid
      rw [Real.log_pow, Real.log_mul (by positivity) hcm.ne'] at this
      linarith
    have hratio := log_choose_middle_sub_le (n := n) (t := t) (u := u) (by omega)
    have hgain := log_cos_gain (a := 0) (b := α / 2) le_rfl (by linarith) (by linarith)
    rw [Real.cos_zero, Real.log_one] at hgain
    have ht1 : (n : ℝ) - u ≤ 2 * (t + 1) := by
      have : ((2 * t + u : ℕ) : ℝ) = n := by exact_mod_cast (show 2 * t + u = n by omega)
      push_cast at this; linarith
    have hnu : (0 : ℝ) < n - u := by nlinarith
    -- α²/8 ≤ log(n+1)/n + u²/(4n(t+1))
    have hkey : α ^ 2 / 8 ≤ Real.log (n + 1) / n + (u : ℝ) ^ 2 / (4 * (t + 1)) / n := by
      have h1 : -(n : ℝ) * Real.log (Real.cos (α / 2)) ≤
          Real.log (n + 1) + (u : ℝ) ^ 2 / (4 * (t + 1)) := by
        have := hlogC; linarith
      rw [← add_div, le_div_iff₀ hn0]
      nlinarith
    have hux : (u : ℝ) = x * n := by rw [hx]; field_simp
    have hterm : (u : ℝ) ^ 2 / (4 * (t + 1)) / n ≤ (2.017 * x) ^ 2 / 8 := by
      have h1 : (u : ℝ) ^ 2 / (4 * (t + 1)) ≤ (u : ℝ) ^ 2 / (2 * (n - u)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hx1' : 0 < 1 - x := by linarith
      have h2 : (u : ℝ) ^ 2 / (2 * (n - u)) / n = x ^ 2 / (2 * (1 - x)) := by
        rw [hux, show (n : ℝ) - x * n = n * (1 - x) by ring]
        field_simp
      have h3 : x ^ 2 / (2 * (1 - x)) ≤ (2.017 * x) ^ 2 / 8 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 0.136578 - 8.136578 * x)]
      calc _ ≤ (u : ℝ) ^ 2 / (2 * (n - u)) / n := div_le_div_of_nonneg_right h1 hn0.le
        _ = _ := h2
        _ ≤ _ := h3
    set A := 8 * Real.log (n + 1) / n with hA
    have hA0 : 0 ≤ A := by
      have : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith)
      positivity
    have hα2 : α ^ 2 ≤ A + (2.017 * x) ^ 2 := by
      rw [hA]
      have : 8 * Real.log (n + 1) / n = 8 * (Real.log (n + 1) / n) := by ring
      rw [this]; linarith
    have hsq : α ^ 2 ≤ (Real.sqrt A + 2.017 * x) ^ 2 := by
      have e : (Real.sqrt A + 2.017 * x) ^ 2 =
          A + 2 * (Real.sqrt A * (2.017 * x)) + (2.017 * x) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA0]; ring
      have hp : 0 ≤ Real.sqrt A * (2.017 * x) := mul_nonneg (Real.sqrt_nonneg A) (by positivity)
      rw [e]; linarith
    have hB : 0 ≤ Real.sqrt A + 2.017 * x := add_nonneg (Real.sqrt_nonneg A) (by positivity)
    have hle := (pow_le_pow_iff_left₀ hα0.le hB two_ne_zero).mp hsq
    have hx2 : 2.017 * (u : ℝ) / n = 2.017 * x := by rw [hx]; ring
    rw [hx2]
    linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.defectAngle_bounds__sol := @SymBoolFunc.defectAngle_bounds__sol
