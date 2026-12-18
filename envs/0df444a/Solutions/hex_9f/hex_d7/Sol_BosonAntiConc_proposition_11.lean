-- Prove2me | solution 1 for BosonAntiConc.proposition_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:02:53.934071+00:00
-- url     : https://prove2.me/submissions/c92eac74-116e-427b-81bc-3577b0b0fef4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
import Theorems.hex_6e.hex_48.Thm_BosonAntiConc_theorem_6
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace P11W312

/-! ### Pochhammer facts -/

lemma poch_succ_right (x : ℝ) (p : ℕ) : poch x (p + 1) = poch x p * (x + p) := by
  unfold poch
  rw [ascPochhammer_succ_eval]

lemma poch_zero (x : ℝ) : poch x 0 = 1 := by
  unfold poch; simp

lemma poch_pos (x : ℝ) (hx : 0 < x) (p : ℕ) : 0 < poch x p := by
  unfold poch
  exact ascPochhammer_pos p x hx

lemma Gamma_add_nat (x : ℝ) (hx : 0 < x) : ∀ j : ℕ, Real.Gamma (x + j) = Real.Gamma x * poch x j := by
  intro j
  induction j with
  | zero => simp [poch_zero]
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, poch_succ_right]
    ring

/-! ### Beta integrals -/

lemma integral_beta (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) = ProbabilityTheory.beta α β := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx1, hx₂⟩ ↦ ?_
    rw [show ((1 : ℂ) - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      show ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) by push_cast; ring,
      show ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hx1.le, ← Complex.ofReal_cpow (by linarith), ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  · have := Complex.betaIntegral_convergent (u := α) (v := β) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp)] at this
    exact this

lemma betaPDFReal_nonneg (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ ProbabilityTheory.betaPDFReal a b x := by
  unfold ProbabilityTheory.betaPDFReal
  split_ifs with h
  · exact (ProbabilityTheory.betaPDFReal_pos h.1 h.2 ha hb |>.le.trans_eq (by
      rw [ProbabilityTheory.betaPDFReal, if_pos h]))
  · exact le_rfl

/-- mixed moments of the Beta law -/
lemma beta_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (j l : ℕ) :
    ∫ x, x ^ j * (1 - x) ^ l ∂(ProbabilityTheory.betaMeasure a b) =
      ProbabilityTheory.beta (a + j) (b + l) / ProbabilityTheory.beta a b := by
  unfold ProbabilityTheory.betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (ProbabilityTheory.betaPDF a b) from
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_betaPDFReal a b))
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  have h1 : ∀ x, (ProbabilityTheory.betaPDF a b x).toReal • (x ^ j * (1 - x) ^ l) =
      Set.indicator (Set.Ioo 0 1) (fun x => 1 / ProbabilityTheory.beta a b *
        (x ^ (a + j - 1) * (1 - x) ^ (b + l - 1))) x := by
    intro x
    unfold ProbabilityTheory.betaPDF
    rw [ENNReal.toReal_ofReal (betaPDFReal_nonneg a b x ha hb), smul_eq_mul]
    unfold ProbabilityTheory.betaPDFReal
    by_cases hx : 0 < x ∧ x < 1
    · rw [if_pos hx, Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from hx)]
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      rw [show a + j - 1 = (a - 1) + j by ring, show b + l - 1 = (b - 1) + l by ring,
        Real.rpow_add hx0, Real.rpow_add hx1, Real.rpow_natCast, Real.rpow_natCast]
      ring
    · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ Set.Ioo (0 : ℝ) 1 from hx), zero_mul]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_beta (a + j) (b + l) (by positivity) (by positivity)]
  ring

lemma beta_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (j l : ℕ) :
    ProbabilityTheory.beta (a + j) (b + l) / ProbabilityTheory.beta a b =
      poch a j * poch b l / poch (a + b) (j + l) := by
  unfold ProbabilityTheory.beta
  rw [show a + j + (b + l) = (a + b) + ((j + l : ℕ) : ℝ) by push_cast; ring,
    Gamma_add_nat a ha, Gamma_add_nat b hb, Gamma_add_nat (a + b) (by positivity)]
  have h1 := Real.Gamma_pos_of_pos ha
  have h2 := Real.Gamma_pos_of_pos hb
  have h3 := Real.Gamma_pos_of_pos (add_pos ha hb)
  have h4 := poch_pos (a + b) (by positivity) (j + l)
  field_simp

end P11W312

namespace P11W312

lemma poch_succ_left (x : ℝ) (p : ℕ) : poch x (p + 1) = x * poch (x + 1) p := by
  unfold poch
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

lemma poch_reflect (y : ℝ) : ∀ p : ℕ, poch (-y) p = (-1) ^ p * poch (y - p + 1) p := by
  intro p
  induction p with
  | zero => simp [poch_zero]
  | succ p ih =>
    rw [poch_succ_right, ih, poch_succ_left (y - ((p + 1 : ℕ) : ℝ) + 1) p]
    push_cast
    have e : y - ((p : ℝ) + 1) + 1 + 1 = y - p + 1 := by ring
    rw [e, pow_succ]
    ring

lemma poch_split (x : ℝ) (i : ℕ) : ∀ j : ℕ, poch x (i + j) = poch x i * poch (x + i) j := by
  intro j
  induction j with
  | zero => simp [poch_zero]
  | succ j ih =>
    rw [← add_assoc, poch_succ_right, ih, poch_succ_right]
    push_cast
    ring

lemma beta_ae_bound (a b : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, 0 < x → x < 1 → |f x| ≤ C) (ha : 0 < a) (hb : 0 < b) :
    Integrable f (ProbabilityTheory.betaMeasure a b) := by
  haveI := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  unfold ProbabilityTheory.betaMeasure
  rw [ae_withDensity_iff (show Measurable (ProbabilityTheory.betaPDF a b) from
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_betaPDFReal a b))]
  refine ae_of_all _ (fun x hx => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : 0 < x ∧ x < 1
  · exact hC x h.1 h.2
  · exfalso; apply hx
    rw [ProbabilityTheory.betaPDF_eq, if_neg h, ENNReal.ofReal_zero]

lemma moment_int (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (j l : ℕ) :
    Integrable (fun x : ℝ => x ^ j * (1 - x) ^ l) (ProbabilityTheory.betaMeasure a b) := by
  apply beta_ae_bound a b _ (by fun_prop) 1 _ ha hb
  intro x hx0 hx1
  rw [abs_of_nonneg (by positivity)]
  have h1 : x ^ j ≤ 1 := pow_le_one₀ hx0.le hx1.le
  have h2 : (1 - x) ^ l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : 0 ≤ (1 - x) ^ l := pow_nonneg (by linarith) _
  nlinarith [pow_nonneg hx0.le j]

/-- (E83) -/
lemma Tk_sum (m n k : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) (hmk : 2 ≤ m + k) :
    Tk m n k = ∑ p ∈ Finset.range (k + 1), (-1 : ℝ) ^ p * (k.choose p : ℝ) *
      (poch ((n : ℝ) - k + 1) p * poch ((m : ℝ) + k - 1) (k - p) / poch ((m : ℝ) + n) k) := by
  unfold Tk hyp2F1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  have hpk : p ≤ k := by omega
  have hrefl := poch_reflect ((m : ℝ) + 2 * k - 2) p
  rw [show -((m : ℝ) + 2 * k - 2) = 2 - (m : ℝ) - 2 * k by ring] at hrefl
  rw [hrefl]
  have hsplit := poch_split ((m : ℝ) + k - 1) (k - p) p
  rw [show k - p + p = k by omega] at hsplit
  rw [hsplit]
  have e : (m : ℝ) + 2 * k - 2 - p + 1 = (m : ℝ) + k - 1 + ((k - p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpk]; ring
  rw [e]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpk' : (p : ℝ) ≤ k := by exact_mod_cast hpk
  have hmk' : (2 : ℝ) ≤ m + k := by exact_mod_cast hmk
  have hP1 : 0 < poch ((m : ℝ) + k - 1 + ((k - p : ℕ) : ℝ)) p := by
    apply poch_pos; rw [Nat.cast_sub hpk]; linarith
  have hP2 : 0 < poch ((m : ℝ) + n) k := poch_pos _ (by positivity) k
  have h1 : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp

/-- **Part 1** -/
theorem part1 (m n k : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) (hmk : 2 ≤ m + k) :
    Tk m n k = ∫ x, (1 - 2 * x) ^ k
      ∂(ProbabilityTheory.betaMeasure ((n : ℝ) - k + 1) ((m : ℝ) + k - 1)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hmk' : (2 : ℝ) ≤ m + k := by exact_mod_cast hmk
  have ha : 0 < (n : ℝ) - k + 1 := by linarith
  have hb : 0 < (m : ℝ) + k - 1 := by linarith
  rw [Tk_sum m n k hm hk hmk]
  have hexp : (fun x : ℝ => (1 - 2 * x) ^ k) = fun x => ∑ p ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ p * (k.choose p : ℝ) * (x ^ p * (1 - x) ^ (k - p)) := by
    funext x
    rw [show 1 - 2 * x = -x + (1 - x) by ring, add_pow]
    apply Finset.sum_congr rfl
    intro p _
    rw [neg_pow]
    ring
  rw [hexp, integral_finsetSum _ (fun p _ => ((moment_int _ _ ha hb p (k - p)).const_mul _))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  rw [integral_const_mul, beta_moment _ _ ha hb, beta_ratio _ _ ha hb]
  rw [show p + (k - p) = k by omega,
    show (n : ℝ) - k + 1 + ((m : ℝ) + k - 1) = (m : ℝ) + n by ring]

end P11W312

namespace P11W312

/-! ### The Chebyshev sum `S_n(t) = Σ_j C(n+j+1, 2j+1) (-2t)^j` -/

noncomputable def Sn (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((n + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ j

lemma Sn_ext (n : ℕ) (t : ℝ) (K : ℕ) (hK : n + 1 ≤ K) :
    Sn n t = ∑ j ∈ Finset.range K, ((n + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ j := by
  unfold Sn
  apply Finset.sum_subset (Finset.range_subset_range.mpr hK)
  intro j hj hj'
  simp only [Finset.mem_range] at hj hj'
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma coeff_rec (n j : ℕ) :
    ((n + (j + 1) + 2 + 1).choose (2 * (j + 1) + 1) : ℝ) =
      2 * ((n + (j + 1) + 1 + 1).choose (2 * (j + 1) + 1) : ℝ) +
        ((n + j + 1 + 1).choose (2 * j + 1) : ℝ) -
        ((n + (j + 1) + 1).choose (2 * (j + 1) + 1) : ℝ) := by
  have e1 : n + (j + 1) + 2 + 1 = (n + j + 3) + 1 := by ring
  have e2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by ring
  have e3 : n + (j + 1) + 1 + 1 = (n + j + 2) + 1 := by ring
  have e4 : n + (j + 1) + 1 = n + j + 2 := by ring
  have e5 : n + j + 1 + 1 = n + j + 2 := by ring
  rw [e1, e2, e3, e4, e5, Nat.choose_succ_succ (n + j + 3), Nat.choose_succ_succ (n + j + 2) (2 * j + 2),
    show n + j + 3 = (n + j + 2) + 1 by ring, Nat.choose_succ_succ (n + j + 2) (2 * j + 1),
    show 2 * j + 2 = (2 * j + 1) + 1 by ring]
  push_cast
  ring

lemma Sn_rec (n : ℕ) (t : ℝ) : Sn (n + 2) t = 2 * (1 - t) * Sn (n + 1) t - Sn n t := by
  rw [Sn_ext (n + 1) t (n + 3) (by omega), Sn_ext n t (n + 3) (by omega)]
  unfold Sn
  rw [show n + 2 + 1 = n + 3 by ring]
  -- split `2(1-t) = 2 + (-2t)` and shift the second sum
  have hsplit : 2 * (1 - t) * ∑ j ∈ Finset.range (n + 3),
      ((n + 1 + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ j =
      2 * ∑ j ∈ Finset.range (n + 3), ((n + 1 + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ j +
      ∑ j ∈ Finset.range (n + 3), ((n + 1 + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ (j + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit]
  -- peel off `j = 0` in the sums with `(-2t)^j`, and the last term of the shifted sum
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 2),
    Finset.sum_range_succ' (fun j => ((n + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ j) (n + 2),
    Finset.sum_range_succ (fun j => ((n + 1 + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ (j + 1))
      (n + 2)]
  have hlast : ((n + 1 + (n + 2) + 1).choose (2 * (n + 2) + 1) : ℝ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hlast, zero_mul, add_zero]
  simp only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one, zero_add]
  have hterm : ∀ j ∈ Finset.range (n + 2),
      ((n + 2 + (j + 1) + 1).choose (2 * (j + 1) + 1) : ℝ) * (-2 * t) ^ (j + 1) =
      2 * (((n + 1 + (j + 1) + 1).choose (2 * (j + 1) + 1) : ℝ) * (-2 * t) ^ (j + 1)) +
        ((n + 1 + j + 1).choose (2 * j + 1) : ℝ) * (-2 * t) ^ (j + 1) -
        ((n + (j + 1) + 1).choose (2 * (j + 1) + 1) : ℝ) * (-2 * t) ^ (j + 1) := by
    intro j _
    have h := coeff_rec n j
    rw [show n + 2 + (j + 1) + 1 = n + (j + 1) + 2 + 1 by ring,
      show n + 1 + (j + 1) + 1 = n + (j + 1) + 1 + 1 by ring,
      show n + 1 + j + 1 = n + j + 1 + 1 by ring, h]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ((n + 2 + 1).choose 1 : ℝ) = 2 * ((n + 1 + 1).choose 1 : ℝ) - ((n + 1).choose 1 : ℝ) := by
    simp only [Nat.choose_one_right]; push_cast; ring
  rw [h0]
  ring

lemma Sn_eval (n : ℕ) (x : ℝ) : Sn n (1 - x) = (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Sn, Polynomial.Chebyshev.U_zero]
    | 1, _ =>
      simp [Sn, Finset.sum_range_succ, Polynomial.Chebyshev.U_one]
      ring
    | n + 2, ih =>
      rw [Sn_rec, ih (n + 1) (by omega), ih n (by omega)]
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.U_add_two]
      push_cast
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring

lemma Sn_cos (n : ℕ) (θ : ℝ) : Sn n (1 - Real.cos θ) * Real.sin θ = Real.sin ((n + 1) * θ) := by
  rw [Sn_eval]
  have := Polynomial.Chebyshev.U_real_cos θ (n : ℤ)
  push_cast at this
  exact this

/-! ### An upper Vandermonde identity -/

lemma upper_vandermonde (p : ℕ) : ∀ N q : ℕ,
    ∑ a ∈ Finset.range (N + 1), a.choose p * (N - a).choose q = (N + 1).choose (p + q + 1) := by
  intro N
  induction N with
  | zero =>
    intro q
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hp; subst hq; simp
      · rw [Nat.choose_eq_zero_of_lt hq, mul_zero, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [Nat.choose_eq_zero_of_lt hp, zero_mul, Nat.choose_eq_zero_of_lt (by omega)]
  | succ N ih =>
    intro q
    rw [Finset.sum_range_succ, Nat.sub_self]
    cases q with
    | zero =>
      have h0 := ih 0
      simp only [Nat.choose_zero_right, mul_one] at h0 ⊢
      rw [h0, show p + 0 + 1 = p + 1 by ring, Nat.choose_succ_succ (N + 1) p, add_comm]
    | succ q =>
      have hstep : ∑ a ∈ Finset.range (N + 1), a.choose p * (N + 1 - a).choose (q + 1) =
          ∑ a ∈ Finset.range (N + 1), a.choose p * (N - a).choose q +
            ∑ a ∈ Finset.range (N + 1), a.choose p * (N - a).choose (q + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mem_range] at ha
        rw [show N + 1 - a = (N - a) + 1 by omega, Nat.choose_succ_succ]
        ring
      rw [hstep, ih q, ih (q + 1), Nat.choose_zero_succ, mul_zero, add_zero,
        show p + (q + 1) + 1 = (p + q + 1) + 1 by ring, Nat.choose_succ_succ (N + 1)]

lemma vandermonde_use (n j : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k.choose j * (n - k + j).choose j : ℕ) =
      (n + j + 1).choose (2 * j + 1) := by
  have h := upper_vandermonde j (n + j) j
  rw [show j + j + 1 = 2 * j + 1 by ring] at h
  rw [← h]
  symm
  rw [show n + j + 1 = (n + 1) + j by ring, Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range j, (n + 1 + x).choose j * (n + j - (n + 1 + x)).choose j = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Nat.choose_eq_zero_of_lt (show n + j - (n + 1 + x) < j by omega), mul_zero]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show n + j - k = n - k + j by omega]

end P11W312

namespace P11W312

lemma poch_nat (N k : ℕ) : poch (N : ℝ) k = ((N.ascFactorial k : ℕ) : ℝ) := by
  unfold poch
  rw [← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]

/-- moment form of `T_k` (E93)–(E95) -/
lemma Tk_moment (m n k : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) (hmk : 2 ≤ m + k ∨ k = 0) :
    Tk m n k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-2 : ℝ) ^ j *
      (poch ((n : ℝ) - k + 1) j / poch ((m : ℝ) + n) j) := by
  rcases hmk with hmk | hk0
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hmk' : (2 : ℝ) ≤ m + k := by exact_mod_cast hmk
    have ha : 0 < (n : ℝ) - k + 1 := by linarith
    have hb : 0 < (m : ℝ) + k - 1 := by linarith
    rw [part1 m n k hm hk hmk]
    have hexp : (fun x : ℝ => (1 - 2 * x) ^ k) = fun x => ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-2 : ℝ) ^ j * (x ^ j * (1 - x) ^ 0) := by
      funext x
      rw [show 1 - 2 * x = -2 * x + 1 by ring, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_pow, mul_one, pow_zero, mul_one, mul_pow]
      ring
    rw [hexp, integral_finsetSum _ (fun j _ => ((moment_int _ _ ha hb j 0).const_mul _))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, beta_moment _ _ ha hb, beta_ratio _ _ ha hb, poch_zero, mul_one,
      Nat.add_zero, show (n : ℝ) - k + 1 + ((m : ℝ) + k - 1) = (m : ℝ) + n by ring]
  · subst hk0
    simp [Tk, hyp2F1, poch_zero]

lemma poch_choose (n k j : ℕ) (hk : k ≤ n) :
    poch ((n : ℝ) - k + 1) j = (j.factorial : ℝ) * ((n - k + j).choose j : ℝ) := by
  rw [show (n : ℝ) - k + 1 = ((n - k + 1 : ℕ) : ℝ) by
    rw [Nat.cast_add, Nat.cast_sub hk]; push_cast; ring, poch_nat]
  have F1 : (n - k).factorial * (n - k + 1).ascFactorial j = (n - k + j).factorial :=
    Nat.factorial_mul_ascFactorial (n - k) j
  have F2 : (n - k + j).choose j * j.factorial * (n - k).factorial = (n - k + j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ n - k + j by omega)
    rwa [show n - k + j - j = n - k by omega] at this
  have hf : (0 : ℝ) < ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have F1r : ((n - k).factorial : ℝ) * (((n - k + 1).ascFactorial j : ℕ) : ℝ) =
      ((n - k + j).factorial : ℝ) := by exact_mod_cast F1
  have F2r : (((n - k + j).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((n - k).factorial : ℝ) =
      ((n - k + j).factorial : ℝ) := by exact_mod_cast F2
  have : ((n - k).factorial : ℝ) * ((((n - k + 1).ascFactorial j : ℕ) : ℝ) -
      (j.factorial : ℝ) * (((n - k + j).choose j : ℕ) : ℝ)) = 0 := by
    rw [mul_sub, F1r]; linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hf.ne'
  · linarith

/-- (E97) -/
lemma sum_Tk (m n : ℕ) (hnm : n ≤ m) (h2 : 2 ≤ n + m) :
    ∑ k ∈ Finset.range (n + 1), Tk m n k =
      ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j * (j.factorial : ℝ) *
        ((n + j + 1).choose (2 * j + 1) : ℝ) / poch ((m : ℝ) + n) j := by
  have hm : 1 ≤ m := by omega
  have h1 : ∀ k ∈ Finset.range (n + 1), Tk m n k = ∑ j ∈ Finset.range (n + 1),
      (k.choose j : ℝ) * (-2 : ℝ) ^ j * (poch ((n : ℝ) - k + 1) j / poch ((m : ℝ) + n) j) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Tk_moment m n k hm (by omega) (by omega)]
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have h2' : ∀ k ∈ Finset.range (n + 1), (k.choose j : ℝ) * (-2 : ℝ) ^ j *
      (poch ((n : ℝ) - k + 1) j / poch ((m : ℝ) + n) j) =
      (-2 : ℝ) ^ j * (j.factorial : ℝ) / poch ((m : ℝ) + n) j *
        ((k.choose j * (n - k + j).choose j : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [poch_choose n k j (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2', ← Finset.mul_sum, ← Nat.cast_sum, vandermonde_use]
  ring

/-- (E98) -/
lemma fact_div_poch (m n j : ℕ) (h2 : 2 ≤ n + m) :
    (j.factorial : ℝ) / poch ((m : ℝ) + n) j =
      ((n : ℝ) + m - 1) * ∫ t in Set.Ioo (0 : ℝ) 1, t ^ j * (1 - t) ^ (n + m - 2) := by
  set N : ℝ := (n : ℝ) + m - 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ n + m := by exact_mod_cast h2
    linarith
  have hNpos : 0 < N := by linarith
  have hint := integral_beta ((j : ℝ) + 1) N (by positivity) hNpos
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((j : ℝ) + 1 - 1) * (1 - t) ^ (N - 1) =
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ j * (1 - t) ^ (n + m - 2) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only
    rw [show (j : ℝ) + 1 - 1 = (j : ℝ) by ring, Real.rpow_natCast,
      show N - 1 = ((n + m - 2 : ℕ) : ℝ) by
        rw [hN, Nat.cast_sub h2]; push_cast; ring, Real.rpow_natCast]
  rw [← hcongr, hint]
  unfold ProbabilityTheory.beta
  have hG1 : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := Real.Gamma_nat_eq_factorial j
  have hG2 : Real.Gamma ((j : ℝ) + 1 + N) = N * Real.Gamma N * poch (N + 1) j := by
    rw [show (j : ℝ) + 1 + N = (N + 1) + j by ring, Gamma_add_nat (N + 1) (by positivity),
      Real.Gamma_add_one hNpos.ne']
  rw [hG1, hG2, show (m : ℝ) + n = N + 1 by rw [hN]; ring]
  have hGN := Real.Gamma_pos_of_pos hNpos
  have hP := poch_pos (N + 1) (by positivity) j
  field_simp

end P11W312

namespace P11W312

lemma Sn_cont (n : ℕ) : Continuous (Sn n) := by
  unfold Sn
  fun_prop

/-- (E99) -/
lemma sum_to_integral (m n : ℕ) (h2 : 2 ≤ n + m) :
    ∑ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j * (j.factorial : ℝ) *
        ((n + j + 1).choose (2 * j + 1) : ℝ) / poch ((m : ℝ) + n) j =
      ((n : ℝ) + m - 1) * ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (n + m - 2) * Sn n t := by
  have h1 : ∀ j ∈ Finset.range (n + 1), (-2 : ℝ) ^ j * (j.factorial : ℝ) *
      ((n + j + 1).choose (2 * j + 1) : ℝ) / poch ((m : ℝ) + n) j =
      ((n : ℝ) + m - 1) * ∫ t in Set.Ioo (0 : ℝ) 1,
        ((n + j + 1).choose (2 * j + 1) : ℝ) * (-2 : ℝ) ^ j * (t ^ j * (1 - t) ^ (n + m - 2)) := by
    intro j _
    rw [integral_const_mul,
      show (-2 : ℝ) ^ j * (j.factorial : ℝ) * ((n + j + 1).choose (2 * j + 1) : ℝ) /
        poch ((m : ℝ) + n) j = ((n + j + 1).choose (2 * j + 1) : ℝ) * (-2 : ℝ) ^ j *
          ((j.factorial : ℝ) / poch ((m : ℝ) + n) j) by ring,
      fact_div_poch m n j h2]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← integral_finsetSum]
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    simp only
    unfold Sn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  · intro j _
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self

/-- (E101)–(E102): the substitution `t = 1 - cos θ` -/
lemma integral_sub (n m : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (n + m - 2) * Sn n t =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (n + m - 2) * Real.sin (((n : ℝ) + 1) * θ) := by
  set g : ℝ → ℝ := fun t => (1 - t) ^ (n + m - 2) * Sn n t with hg
  have hgc : Continuous g := by
    rw [hg]; exact (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ (n + m - 2)).mul (Sn_cont n)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi / 2)
    (f := fun θ => 1 - Real.cos θ) (f' := Real.sin) (g := g)
    (fun x _ => by simpa using ((Real.hasDerivAt_cos x).const_sub 1))
    Real.continuous_sin.continuousOn hgc
  simp only [Real.cos_zero, sub_self, Real.cos_pi_div_two, sub_zero] at hsub
  rw [← intervalIntegral.integral_of_le zero_le_one |>.trans (integral_Ioc_eq_integral_Ioo),
    ← hsub]
  · apply intervalIntegral.integral_congr
    intro θ _
    simp only [Function.comp, hg]
    rw [show 1 - (1 - Real.cos θ) = Real.cos θ by ring, mul_assoc, Sn_cos]

end P11W312

open P11W312 in
theorem solution :
    (∀ m n k : ℕ, 1 ≤ m → k ≤ n → 2 ≤ m + k →
      Tk m n k = ∫ x, (1 - 2 * x) ^ k
        ∂(ProbabilityTheory.betaMeasure ((n : ℝ) - k + 1) ((m : ℝ) + k - 1))) ∧
    (∀ m n : ℕ, n ≤ m → 2 ≤ n + m →
      P2 m n = ((n : ℝ) + m - 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (n + m - 2) * Real.sin (((n : ℝ) + 1) * θ)) := by
  refine ⟨fun m n k hm hk hmk => part1 m n k hm hk hmk, fun m n hnm h2 => ?_⟩
  rw [BosonAntiConc.theorem_6 m n hnm]
  change ∑ k ∈ Finset.range (n + 1), Tk m n k = _
  rw [sum_Tk m n hnm h2, sum_to_integral m n h2, integral_sub n m]
