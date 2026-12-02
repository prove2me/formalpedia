-- Prove2me | solution 1 for HKOT23.GKKT.independent_sum_chernoff
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:28.006026+00:00
-- url     : https://prove2.me/submissions/53bbf61e-754d-4748-8509-4d662297b1bf

import Mathlib
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23.GKKT

/-- Independence converts the exponential of a sum into a product of MGFs. -/
theorem independent_sum_exp_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (t : ℝ) (n : ℕ) :
    (∫ x : Fin n → Ω, Real.exp (t*∑ i, Y (x i)) ∂Measure.pi (fun _ : Fin n => μ)) =
      (∫ ω, Real.exp (t*Y ω) ∂μ)^n := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  simpa using integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ)
    (fun _ : Fin n => fun ω => Real.exp (t*Y ω))





end HKOT23.GKKT

end
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (n : ℕ)
    (t r : ℝ) (ht : 0 < t) (he : Integrable (fun ω => Real.exp (t*Y ω)) μ) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | r ≤ ∑ i, Y (x i)} ≤
      Real.exp (-t*r)*(∫ ω, Real.exp (t*Y ω) ∂μ)^n := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hI : Integrable (fun x : Fin n → Ω => Real.exp (t*∑ i, Y (x i))) ν := by
    simp_rw [Finset.mul_sum,Real.exp_sum]
    exact Integrable.fintype_prod (fun _ : Fin n => he)
  have hs : {x : Fin n → Ω | r ≤ ∑ i, Y (x i)} ⊆
      {x | Real.exp (t*r) ≤ Real.exp (t*∑ i, Y (x i))} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le)
  calc
    _ ≤ ν.real {x | Real.exp (t*r) ≤ Real.exp (t*∑ i, Y (x i))} :=
      measureReal_mono hs (measure_ne_top ν _)
    _ ≤ (∫ x, Real.exp (t*∑ i, Y (x i)) ∂ν)/Real.exp (t*r) := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)) hI (Real.exp (t*r))
    _ = _ := by
      rw [HKOT23.GKKT.independent_sum_exp_integral μ Y t n,div_eq_mul_inv,← Real.exp_neg]
      ring
