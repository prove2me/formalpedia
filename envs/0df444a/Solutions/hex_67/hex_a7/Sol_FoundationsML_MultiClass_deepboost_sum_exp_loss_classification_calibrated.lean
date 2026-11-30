-- Prove2me | solution 1 for FoundationsML.MultiClass.deepboost_sum_exp_loss_classification_calibrated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:31.096859+00:00
-- url     : https://prove2.me/submissions/b94f09ae-381e-462e-b0ef-f590136e10d2

import Mathlib

open Finset Real

namespace KSCAux

lemma ksc_cs {k : ℕ} (q u : Fin k → ℝ) (hq : ∀ z, 0 ≤ q z) (hu : ∀ z, 0 < u z) :
    (∑ z, Real.sqrt (q z)) ^ 2 ≤ (∑ z, u z) * ∑ z, q z / u z := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun z => Real.sqrt (u z))
    (fun z => Real.sqrt (q z / u z))
  have e1 : ∀ z, Real.sqrt (u z) * Real.sqrt (q z / u z) = Real.sqrt (q z) := by
    intro z
    rw [← Real.sqrt_mul (hu z).le, mul_div_cancel₀ _ (hu z).ne']
  have e2 : ∀ z, Real.sqrt (u z) ^ 2 = u z := fun z => Real.sq_sqrt (hu z).le
  have e3 : ∀ z, Real.sqrt (q z / u z) ^ 2 = q z / u z :=
    fun z => Real.sq_sqrt (div_nonneg (hq z) (hu z).le)
  simp only [e1, e2, e3] at h
  exact h

lemma ksc_split2 {k : ℕ} (f : Fin k → ℝ) (t m : Fin k) (htm : t ≠ m) :
    ∑ z, f z = f t + f m + ∑ z ∈ (univ.erase t).erase m, f z := by
  rw [← Finset.add_sum_erase univ f (mem_univ t),
    ← Finset.add_sum_erase (univ.erase t) f (mem_erase.2 ⟨htm.symm, mem_univ m⟩)]
  ring

end KSCAux

open KSCAux in
theorem solution (k : ℕ) (p : Fin k → ℝ) (hp : ∀ y, 0 < p y) (hp1 : ∑ y, p y = 1) :
    let C : (Fin k → ℝ) → ℝ := fun s =>
      ∑ y, p y * ∑ z, (if z = y then 0 else Real.exp (1 - (s y - s z)))
    let sStar : Fin k → ℝ := fun z => Real.log (p z) / 2
    (∀ s, C s = Real.exp 1 *
      ((∑ z, Real.exp (s z)) * (∑ y, p y * Real.exp (-s y)) - 1)) ∧
    C sStar = Real.exp 1 * ((∑ z, Real.sqrt (p z)) ^ 2 - 1) ∧
    (∀ s, C sStar ≤ C s) ∧
    (∀ t m : Fin k, p t < p m → ∀ s, s m ≤ s t →
      C sStar + Real.exp 1 * ((∑ z, Real.sqrt (p z) - Real.sqrt (p t) - Real.sqrt (p m) +
          Real.sqrt (2 * (p t + p m))) ^ 2 - (∑ z, Real.sqrt (p z)) ^ 2) ≤ C s ∧
      0 < (∑ z, Real.sqrt (p z) - Real.sqrt (p t) - Real.sqrt (p m) +
          Real.sqrt (2 * (p t + p m))) ^ 2 - (∑ z, Real.sqrt (p z)) ^ 2) := by
  intro C sStar
  have hform : ∀ s, C s = Real.exp 1 *
      ((∑ z, Real.exp (s z)) * (∑ y, p y * Real.exp (-s y)) - 1) := by
    intro s
    have hin : ∀ y, ∑ z, (if z = y then 0 else Real.exp (1 - (s y - s z))) =
        Real.exp 1 * (Real.exp (-s y) * ∑ z, Real.exp (s z) - 1) := by
      intro y
      have : ∀ z, (if z = y then 0 else Real.exp (1 - (s y - s z))) =
          Real.exp 1 * Real.exp (-s y) * Real.exp (s z) -
            (if z = y then Real.exp 1 else 0) := by
        intro z
        split_ifs with h
        · subst h; rw [mul_assoc, ← Real.exp_add]; simp
        · rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [sum_congr rfl fun z _ => this z, sum_sub_distrib, ← mul_sum, sum_ite_eq']
      simp only [mem_univ, if_true]; ring
    simp only [C, hin]
    have hy : ∀ y, p y * (Real.exp 1 * (Real.exp (-s y) * ∑ z, Real.exp (s z) - 1)) =
        Real.exp 1 * (∑ z, Real.exp (s z)) * (p y * Real.exp (-s y)) - Real.exp 1 * p y :=
      fun y => by ring
    rw [sum_congr rfl fun y _ => hy y, sum_sub_distrib, ← mul_sum, ← mul_sum, hp1]
    ring
  -- C(sStar)
  have hsq : ∀ z, Real.exp (sStar z) = Real.sqrt (p z) := by
    intro z
    simp only [sStar]
    rw [Real.sqrt_eq_rpow, ← Real.exp_log (hp z), ← Real.exp_mul, Real.log_exp]
    ring_nf
  have hsq' : ∀ z, p z * Real.exp (-sStar z) = Real.sqrt (p z) := by
    intro z
    rw [Real.exp_neg, hsq, ← div_eq_mul_inv]
    have h0 : 0 < Real.sqrt (p z) := Real.sqrt_pos.2 (hp z)
    rw [div_eq_iff h0.ne', Real.mul_self_sqrt (hp z).le]
  have hstar : C sStar = Real.exp 1 * ((∑ z, Real.sqrt (p z)) ^ 2 - 1) := by
    rw [hform]; simp only [hsq, hsq']; ring
  -- general lower bound via Cauchy-Schwarz
  have hAB : ∀ s : Fin k → ℝ, (∑ z, Real.sqrt (p z)) ^ 2 ≤
      (∑ z, Real.exp (s z)) * ∑ y, p y * Real.exp (-s y) := by
    intro s
    have := ksc_cs p (fun z => Real.exp (s z)) (fun z => (hp z).le) (fun z => Real.exp_pos _)
    convert this using 2
    refine sum_congr rfl fun y _ => ?_
    rw [Real.exp_neg, div_eq_mul_inv]
  refine ⟨hform, hstar, fun s => ?_, fun t m htm s hst => ?_⟩
  · rw [hstar, hform]
    have := hAB s
    have he := Real.exp_pos 1
    nlinarith
  · have htm' : t ≠ m := fun h => by rw [h] at htm; exact lt_irrefl _ htm
    set u : Fin k → ℝ := fun z => Real.exp (s z) with hu
    have hupos : ∀ z, 0 < u z := fun z => Real.exp_pos _
    set P := p t + p m with hP
    set w := (u t + u m) / 2 with hw
    have hwpos : 0 < w := by have := hupos t; have := hupos m; positivity
    set q' : Fin k → ℝ := fun z => if z = t ∨ z = m then P / 2 else p z with hq'
    set u' : Fin k → ℝ := fun z => if z = t ∨ z = m then w else u z with hu'
    have hq'0 : ∀ z, 0 ≤ q' z := by
      intro z; simp only [hq']; split_ifs
      · have := hp t; have := hp m; positivity
      · exact (hp z).le
    have hu'0 : ∀ z, 0 < u' z := by
      intro z; simp only [hu']; split_ifs
      · exact hwpos
      · exact hupos z
    have hcs := ksc_cs q' u' hq'0 hu'0
    -- rest sums
    have hrest : ∀ (f g : Fin k → ℝ), (∀ z, z ≠ t → z ≠ m → f z = g z) →
        ∑ z ∈ (univ.erase t).erase m, f z = ∑ z ∈ (univ.erase t).erase m, g z := by
      intro f g hfg
      refine sum_congr rfl fun z hz => ?_
      have h1 := (mem_erase.1 hz); have h2 := mem_erase.1 h1.2
      exact hfg z h2.1 h1.1
    have hnt : ∀ z, z ≠ t → z ≠ m → ¬ (z = t ∨ z = m) := by tauto
    have hA : ∑ z, u' z = ∑ z, u z := by
      rw [ksc_split2 u' t m htm', ksc_split2 u t m htm',
        hrest u' u fun z h1 h2 => by simp only [hu', if_neg (hnt z h1 h2)]]
      simp only [hu', true_or, or_true, if_true, hw]; ring
    have hB : ∑ z, q' z / u' z ≤ ∑ z, p z / u z := by
      rw [ksc_split2 (fun z => q' z / u' z) t m htm', ksc_split2 (fun z => p z / u z) t m htm',
        hrest (fun z => q' z / u' z) (fun z => p z / u z)
          fun z h1 h2 => by simp only [hq', hu', if_neg (hnt z h1 h2)]]
      simp only [hq', hu', true_or, or_true, if_true]
      have hut := hupos t; have hum := hupos m
      have hst' : u m ≤ u t := Real.exp_le_exp.2 hst
      have hpt := hp t; have hpm := hp m
      -- p_t/u_t + p_m/u_m ≥ 2P/(u_t+u_m)
      have key : P / 2 / w + P / 2 / w ≤ p t / u t + p m / u m := by
        rw [hw, hP]
        rw [div_add_div _ _ hut.ne' hum.ne', ← add_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 0 ≤ u t - u m := sub_nonneg.2 hst'
        have h2 : 0 ≤ p m * u t - p t * u m := by nlinarith
        nlinarith [mul_nonneg h1 h2]
      linarith
    have hSq : ∑ z, Real.sqrt (q' z) = ∑ z, Real.sqrt (p z) - Real.sqrt (p t) -
        Real.sqrt (p m) + Real.sqrt (2 * (p t + p m)) := by
      have e := ksc_split2 (fun z => Real.sqrt (p z)) t m htm'
      rw [ksc_split2 (fun z => Real.sqrt (q' z)) t m htm',
        hrest (fun z => Real.sqrt (q' z)) (fun z => Real.sqrt (p z))
          fun z h1 h2 => by simp only [hq', if_neg (hnt z h1 h2)]]
      simp only [hq', true_or, or_true, if_true]
      have : Real.sqrt (P / 2) + Real.sqrt (P / 2) = Real.sqrt (2 * (p t + p m)) := by
        rw [← two_mul, hP]
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        rw [← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      linarith
    have hpos : 0 < (∑ z, Real.sqrt (p z) - Real.sqrt (p t) - Real.sqrt (p m) +
        Real.sqrt (2 * (p t + p m))) ^ 2 - (∑ z, Real.sqrt (p z)) ^ 2 := by
      set S := ∑ z, Real.sqrt (p z)
      have hS : Real.sqrt (p t) + Real.sqrt (p m) ≤ S := by
        have e := ksc_split2 (fun z => Real.sqrt (p z)) t m htm'
        have : 0 ≤ ∑ z ∈ (univ.erase t).erase m, Real.sqrt (p z) :=
          sum_nonneg fun z _ => Real.sqrt_nonneg _
        linarith
      have ht := Real.sqrt_pos.2 (hp t); have hm := Real.sqrt_pos.2 (hp m)
      have h2 : Real.sqrt (p t) + Real.sqrt (p m) < Real.sqrt (2 * (p t + p m)) := by
        rw [Real.lt_sqrt (by positivity)]
        have hne : Real.sqrt (p t) ≠ Real.sqrt (p m) := by
          intro h
          have := congrArg (fun x => x ^ 2) h
          simp only [Real.sq_sqrt (hp t).le, Real.sq_sqrt (hp m).le] at this
          linarith
        have := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
        nlinarith [Real.sq_sqrt (hp t).le, Real.sq_sqrt (hp m).le]
      nlinarith
    refine ⟨?_, hpos⟩
    rw [hstar, hform s]
    have hmain : (∑ z, Real.sqrt (p z) - Real.sqrt (p t) - Real.sqrt (p m) +
        Real.sqrt (2 * (p t + p m))) ^ 2 ≤
        (∑ z, Real.exp (s z)) * ∑ y, p y * Real.exp (-s y) := by
      rw [← hSq]
      have hB' : ∑ z, q' z / u' z ≤ ∑ y, p y * Real.exp (-s y) := by
        refine hB.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
        simp only [hu]; rw [Real.exp_neg, div_eq_mul_inv]
      have hApos : 0 < ∑ z, Real.exp (s z) := by
        have : Nonempty (Fin k) := ⟨t⟩
        exact sum_pos (fun z _ => Real.exp_pos _) univ_nonempty
      calc _ ≤ (∑ z, u' z) * ∑ z, q' z / u' z := hcs
        _ ≤ (∑ z, Real.exp (s z)) * ∑ y, p y * Real.exp (-s y) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left hB' hApos.le
    have he := Real.exp_pos 1
    nlinarith
