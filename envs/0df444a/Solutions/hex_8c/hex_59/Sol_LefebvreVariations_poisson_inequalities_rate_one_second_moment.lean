-- Prove2me | solution 1 for LefebvreVariations.poisson_inequalities_rate_one_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:21:39.066841+00:00
-- url     : https://prove2.me/submissions/350e9620-d742-45e9-adec-acb6ca5b527b

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory NNReal Real
open scoped Nat

namespace PoiW

noncomputable def w (n : ℕ) : ℝ := Real.exp (-1) / (n ! : ℝ)

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

lemma hw : HasSum w 1 := by
  have := hasSum_one_poissonMeasure 1
  show HasSum (fun n : ℕ => Real.exp (-1) / (n ! : ℝ)) 1
  simpa using this

lemma w_succ (n : ℕ) : ((n : ℝ) + 1) * w (n + 1) = w n := by
  unfold w
  rw [Nat.factorial_succ]; push_cast
  field_simp

lemma hw1 : HasSum (fun n : ℕ => (n : ℝ) * w n) 1 := by
  have h : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * w (n + 1)) 1 := by
    rw [show (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * w (n + 1)) = w from
      funext fun n => by push_cast; exact w_succ n]
    exact hw
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa using h

lemma hw2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * w n) 2 := by
  have h2' : HasSum (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * w (n + 2)) 1 := by
    rw [show (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * w (n + 2)) = w from
      funext fun n => by
        have e1 := w_succ (n + 1)
        have e0 := w_succ n
        push_cast at e1 ⊢
        calc ((n : ℝ) + 2) * ((n : ℝ) + 2 - 1) * w (n + 2)
            = ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) * w (n + 1 + 1)) := by ring
          _ = w n := by rw [e1, e0]]
    exact hw
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * w n) 1 := by
    refine (hasSum_nat_add_iff' 2).mp ?_
    simpa [Finset.sum_range_succ] using h2'
  have := hw1.add h2
  rw [show (fun n : ℕ => (n : ℝ) ^ 2 * w n) = (fun n : ℕ => (n : ℝ) * w n + (n : ℝ) * ((n : ℝ) - 1) * w n)
    from funext fun n => by ring]
  norm_num at this ⊢
  exact this

lemma integrable_sq : Integrable (fun x : ℕ => (x : ℝ) ^ 2) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  have := hw2.summable
  convert this using 1
  funext n
  simp [w, Real.norm_eq_abs, mul_comm]

lemma integral_sq : ∫ x : ℕ, (x : ℝ) ^ 2 ∂(poissonMeasure 1) = 2 := by
  rw [integral_poissonMeasure]
  rw [← hw2.tsum_eq]
  congr 1; funext n; simp [w, smul_eq_mul, mul_comm]

lemma measure_eq (S : Set ℕ) : (poissonMeasure 1) S = ENNReal.ofReal (∑' n, S.indicator w n) := by
  rw [poissonMeasure, Measure.sum_apply _ (Set.Countable.measurableSet (Set.to_countable S))]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => Set.indicator_nonneg (fun m _ => w_nonneg m) n)
    (hw.summable.indicator S)]
  congr 1; funext n
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.to_countable S))]
  by_cases h : n ∈ S
  · simp [h, Set.indicator_of_mem, w]
  · simp [h, Set.indicator_of_notMem]

end PoiW

open PoiW in
theorem solution (lam : ℝ≥0) (hlam : lam = 1) (q : ℕ) (hq : q = 2)
    (u v : ℝ) (hu : 0 < u) (hv0 : 0 < v) (hv1 : v < 1) :
    let μ := poissonMeasure lam
    let ν := μ.prod μ
    Integrable (fun x : ℕ => (x : ℝ) ^ q) μ ∧
    Integrable (fun x : ℕ => |(x : ℝ) - (lam : ℝ)| ^ q) μ ∧
    Integrable (fun xy : ℕ × ℕ => (1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q) ν ∧
    (∫ x : ℕ, (x : ℝ) ^ q ∂μ) ≤ (q : ℝ) ^ q * max (lam : ℝ) ((lam : ℝ) ^ q) ∧
    ((1 : ℝ) ≤ lam → (∫ x : ℕ, |(x : ℝ) - (lam : ℝ)| ^ q ∂μ) ≤
      (2 * q : ℝ) ^ q * Real.rpow lam ((q : ℝ) / 2)) ∧
    (∫ xy : ℕ × ℕ, (1 + (xy.1 : ℝ) + xy.2 + (lam : ℝ)) ^ q ∂ν) ≤
      (4 * q : ℝ) ^ q * (1 + (lam : ℝ)) ^ q ∧
    μ {x : ℕ | (1 + u) * (lam : ℝ) ≤ x} ≤
      ENNReal.ofReal (Real.rpow (Real.exp u / Real.rpow (1 + u) (1 + u)) lam) ∧
    μ {x : ℕ | (x : ℝ) ≤ (1 - v) * (lam : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(v ^ 2) * lam / 2)) := by
  subst hlam hq
  intro μ ν
  simp only [NNReal.coe_one, Nat.cast_ofNat]
  have hI2 := integrable_sq
  have hI1 : Integrable (fun _ : ℕ => (1 : ℝ)) (poissonMeasure 1) := integrable_const _
  have hIabs : Integrable (fun x : ℕ => |(x : ℝ) - 1| ^ 2) (poissonMeasure 1) := by
    refine (hI2.add hI1).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq_abs]
    have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    simp only [Pi.add_apply]; nlinarith
  have hIprod : Integrable (fun xy : ℕ × ℕ => (1 + (xy.1 : ℝ) + xy.2 + 1) ^ 2) ν := by
    have a := hI2.comp_fst (poissonMeasure 1)
    have b := hI2.comp_snd (poissonMeasure 1)
    refine ((((a.add b).add (integrable_const (4 : ℝ))).const_mul 3)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun xy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((xy.1 : ℝ) - xy.2), sq_nonneg ((xy.1 : ℝ) - 2), sq_nonneg ((xy.2 : ℝ) - 2)]
  refine ⟨hI2, hIabs, hIprod, ?_, ?_, ?_, ?_, ?_⟩
  · show ∫ x : ℕ, (x : ℝ) ^ 2 ∂(poissonMeasure 1) ≤ _
    rw [integral_sq]; norm_num
  · intro _
    show ∫ x : ℕ, |(x : ℝ) - 1| ^ 2 ∂(poissonMeasure 1) ≤ _
    have hle : ∫ x : ℕ, |(x : ℝ) - 1| ^ 2 ∂(poissonMeasure 1) ≤
        ∫ x : ℕ, ((x : ℝ) ^ 2 + 1) ∂(poissonMeasure 1) := by
      refine integral_mono hIabs (hI2.add hI1) (fun x => ?_)
      have : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      simp only [sq_abs]; nlinarith
    rw [integral_add hI2 hI1, integral_sq] at hle
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle
    have : Real.rpow 1 ((2 : ℝ) / 2) = 1 := by simp
    rw [this]; linarith
  · show ∫ xy : ℕ × ℕ, (1 + (xy.1 : ℝ) + xy.2 + 1) ^ 2 ∂ν ≤ _
    have a := hI2.comp_fst (poissonMeasure 1)
    have b := hI2.comp_snd (poissonMeasure 1)
    have hle : ∫ xy : ℕ × ℕ, (1 + (xy.1 : ℝ) + xy.2 + 1) ^ 2 ∂ν ≤
        ∫ xy : ℕ × ℕ, 3 * (((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 4) ∂ν := by
      refine integral_mono hIprod (((a.add b).add (integrable_const (4 : ℝ))).const_mul 3) (fun xy => ?_)
      simp only
      nlinarith [sq_nonneg ((xy.1 : ℝ) - xy.2), sq_nonneg ((xy.1 : ℝ) - 2), sq_nonneg ((xy.2 : ℝ) - 2)]
    have e : ∫ xy : ℕ × ℕ, 3 * (((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) + 4) ∂ν = 24 := by
      rw [integral_const_mul, integral_add (f := fun xy : ℕ × ℕ => (xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)
        (g := fun _ => (4 : ℝ)) (a.add b) (integrable_const _),
        integral_add (f := fun xy : ℕ × ℕ => (xy.1 : ℝ) ^ 2) (g := fun xy : ℕ × ℕ => (xy.2 : ℝ) ^ 2) a b,
        integral_fun_fst (fun x : ℕ => (x : ℝ) ^ 2), integral_fun_snd (fun x : ℕ => (x : ℝ) ^ 2),
        integral_sq]
      simp; norm_num
    rw [e] at hle
    norm_num
    linarith
  · -- upper Chernoff tail
    show (poissonMeasure 1) {x : ℕ | (1 + u) * 1 ≤ (x : ℝ)} ≤ _
    rw [measure_eq]
    apply ENNReal.ofReal_le_ofReal
    set a := 1 + u with ha
    have ha1 : 1 < a := by linarith
    have hexp : HasSum (fun n : ℕ => a ^ n / (n ! : ℝ)) (Real.exp a) := by
      have := NormedSpace.expSeries_div_hasSum_exp (a : ℝ)
      rwa [← Real.exp_eq_exp_ℝ] at this
    have hap : 0 < a ^ a := Real.rpow_pos_of_pos (by linarith) _
    have hB : HasSum (fun n : ℕ => w n * (a ^ n / a ^ a)) (Real.exp (-1) * Real.exp a / a ^ a) := by
      have := hexp.mul_left (Real.exp (-1) / a ^ a)
      rw [show (fun n : ℕ => w n * (a ^ n / a ^ a)) = (fun n : ℕ => Real.exp (-1) / a ^ a * (a ^ n / (n ! : ℝ)))
        from funext fun n => by simp only [w]; field_simp]
      rw [show Real.exp (-1) * Real.exp a / a ^ a = Real.exp (-1) / a ^ a * Real.exp a by ring]
      exact this
    have hle : ∑' n, {x : ℕ | (1 + u) * 1 ≤ (x : ℝ)}.indicator w n ≤
        ∑' n, w n * (a ^ n / a ^ a) := by
      refine Summable.tsum_le_tsum (fun n => ?_) (hw.summable.indicator _) hB.summable
      by_cases hn : n ∈ {x : ℕ | (1 + u) * 1 ≤ (x : ℝ)}
      · rw [Set.indicator_of_mem hn]
        simp only [Set.mem_setOf_eq, mul_one] at hn
        have hpow : a ^ a ≤ a ^ n := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le ha1.le (by rw [ha]; exact hn)
        have : 1 ≤ a ^ n / a ^ a := by rw [le_div_iff₀ hap]; linarith
        nlinarith [w_nonneg n]
      · rw [Set.indicator_of_notMem hn]
        exact mul_nonneg (w_nonneg n) (div_nonneg (pow_nonneg (by linarith) _)
          (Real.rpow_nonneg (by linarith) _))
    rw [hB.tsum_eq] at hle
    refine hle.trans (le_of_eq ?_)
    rw [show Real.rpow (Real.exp u / Real.rpow (1 + u) (1 + u)) 1 = Real.exp u / Real.rpow (1 + u) (1 + u) by
      simp]
    rw [← ha, show (Real.rpow a a) = a ^ a from rfl, ← Real.exp_add]
    congr 2; rw [ha]; ring
  · -- lower tail: only x = 0
    show (poissonMeasure 1) {x : ℕ | (x : ℝ) ≤ (1 - v) * 1} ≤ _
    have hset : {x : ℕ | (x : ℝ) ≤ (1 - v) * 1} = {0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, mul_one]
      constructor
      · intro h
        by_contra hx
        have : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
        linarith
      · rintro rfl; simp; linarith
    rw [hset, poissonMeasure_singleton]
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_one, one_pow, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    apply Real.exp_le_exp.mpr
    nlinarith
