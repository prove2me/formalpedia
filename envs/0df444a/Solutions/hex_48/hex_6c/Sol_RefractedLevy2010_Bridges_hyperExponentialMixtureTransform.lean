-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hyperExponentialMixtureTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:28.208114+00:00
-- url     : https://prove2.me/submissions/73677265-ea68-4b76-868d-591afdd51e2b

import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

theorem solution {n : ℕ} (l θ : ℝ) (A α : Fin (n+1) → ℝ)
    (hα : ∀ i, 0 < α i) (hθ : 0 ≤ θ) :
    let f (t : ℝ) := l*∑ i,A i*α i*Real.exp (α i*t)
    IntegrableOn (fun t => f t*Real.exp (θ*t)) (Iio 0) ∧
    (∫ t in Iio (0:ℝ),f t*Real.exp (θ*t)) = l*∑ i,A i*α i/(α i+θ) := by
  intro f
  let F (i : Fin (n+1)) (t : ℝ) := A i*α i*Real.exp ((α i+θ)*t)
  have hi (i : Fin (n+1)) : IntegrableOn (F i) (Iio (0:ℝ)) := by
    apply Integrable.mono_measure ?_ (Measure.restrict_mono Iio_subset_Iic_self le_rfl)
    exact (integrableOn_exp_mul_Iic (add_pos_of_pos_of_nonneg (hα i) hθ) 0).const_mul _
  have hE : (fun t => f t*Real.exp (θ*t)) = fun t => l*∑ i,F i t := by
    funext t
    simp only [f,F]
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi'
    rw [add_mul,Real.exp_add]
    ring
  have hSum : IntegrableOn (fun t => ∑ i,F i t) (Iio (0:ℝ)) :=
    integrable_finsetSum Finset.univ fun i _ => hi i
  rw [hE]
  refine ⟨hSum.const_mul l,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi'
  have p : 0 < α i+θ := add_pos_of_pos_of_nonneg (hα i) hθ
  have h : (∫ t in Iio (0:ℝ),Real.exp ((α i+θ)*t)) = (α i+θ)⁻¹ := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic,integral_exp_mul_Iic p]
    simp [one_div]
  simp only [F,integral_const_mul,h,div_eq_mul_inv]
