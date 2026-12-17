-- Prove2me | solution 1 for Sublemma.MO.mo_337793
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:35.941767+00:00
-- url     : https://prove2.me/submissions/f9be4b8d-56a6-4ec1-ae4d-b0cf089f3bac

import Mathlib

set_option autoImplicit false


namespace OMA.Aux337793

lemma term_eq (n : ℕ) :
    Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)) := by
  have h5 : (0:ℝ) < Real.sqrt 5 := by positivity
  have hF := Real.coe_fib_eq (3 * n)
  have hev : 2 ∣ Nat.fib (3 * n) := by
    have := Nat.fib_dvd 3 (3 * n) (dvd_mul_right 3 n)
    have h3 : Nat.fib 3 = 2 := by decide
    rwa [h3] at this
  obtain ⟨k, hk⟩ := hev
  have hphi : Real.goldenRatio ^ (3 * n) =
      Real.goldenConj ^ (3 * n) + Real.sqrt 5 * (Nat.fib (3 * n) : ℝ) := by
    rw [hF]; field_simp; ring
  have : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
      Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℝ) * (2 * Real.pi) := by
    rw [hphi, hk]; push_cast; field_simp
  rw [this, Real.cos_add_nat_mul_two_pi]

end OMA.Aux337793

theorem solution : Filter.Tendsto
    (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)))
    Filter.atTop (nhds 1) := by
  simp only [OMA.Aux337793.term_eq]
  have h1 : Filter.Tendsto (fun n : ℕ => Real.goldenConj ^ (3 * n)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun m : ℕ => Real.goldenConj ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
        rw [abs_lt]; exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩)
    exact h.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num))
  have h2 := (Real.continuous_cos.tendsto (Real.pi / Real.sqrt 5 * 0)).comp (h1.const_mul (Real.pi / Real.sqrt 5))
  simpa only [Function.comp_def, mul_zero, Real.cos_zero] using h2
