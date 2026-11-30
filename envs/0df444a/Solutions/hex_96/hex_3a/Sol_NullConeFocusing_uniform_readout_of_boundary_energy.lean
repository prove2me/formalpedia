-- Prove2me | solution 1 for NullConeFocusing.uniform_readout_of_boundary_energy
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:14:27.799764+00:00
-- url     : https://prove2.me/submissions/b693660b-0c11-4a77-b7fd-394778b33ac2

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology


namespace NullConeFocusing
open Filter
open scoped Topology
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
/-- A first-moment bound for boundary frequencies bounds the total mass
outside a finite sublevel even when there are infinitely many coefficients. -/
theorem finite_energy_readings {I : Type*} (S : Finset I) (w rate : I → ℝ)
    {W E Λ : ℝ} (positive : ∀ i, 0 ≤ w i) (mass : HasSum w W) (hΛ : 0 < Λ)
    (cost : ∀ T : Finset I, ∑ i ∈ T, rate i * w i ≤ E)
    (outside : ∀ i ∉ S, Λ ≤ rate i) :
    W - E/Λ ≤ ∑ i ∈ S, w i := by
  classical
  have limit : W ≤ ∑ i ∈ S, w i + E/Λ := by
    apply le_of_tendsto mass
    filter_upwards [eventually_ge_atTop S] with T hT
    have tail : Λ * ∑ i ∈ T \ S, w i ≤ E := calc
      _ = ∑ i ∈ T \ S, Λ * w i := Finset.mul_sum ..
      _ ≤ ∑ i ∈ T \ S, rate i * w i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (outside i (Finset.mem_sdiff.mp hi).2) (positive i)
      _ ≤ E := cost _
    have ht := (le_div_iff₀ hΛ).2 (by simpa [mul_comm] using tail)
    have split := Finset.sum_sdiff (f := w) hT
    linarith
  linarith

variable {I : Type*}

/-- Read the retained boundary and radiative coefficients as a single vector
of scalar amplitudes, with their actual squared-norm sum. -/
def readings (S : Finset I) (A : I → H →L[ℂ] ℂ) : H →L[ℂ] EuclideanSpace ℂ S :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : S => A i.val)

theorem readings_norm (S : Finset I) (A : I → H →L[ℂ] ℂ) (x : H) :
    ‖readings S A x‖^2 = ∑ i ∈ S, ‖A i x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_coe_sort S (fun i => ‖A i x‖^2)

/-- A global open boundary energy estimate yields a fixed finite readout.
The data and the cutoff are the same for every vector in the prepared span. -/
theorem checked_uniform_readout_of_boundary_energy (S : Finset I) (A : I → H →L[ℂ] ℂ)
    (costs : I → ℝ) (prepared : Set H) (dense : Dense prepared)
    {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a) (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2) :
    0 < a - E / Λ ∧ ∀ x : H, (a - E/Λ) * ‖x‖^2 ≤ ‖readings S A x‖^2 := by
  refine ⟨sub_pos.mpr gap, fun x => dense.induction ?_ ?_ x⟩
  · intro y hy
    obtain ⟨W, total, lower, cost⟩ := physical y hy
    have bound := finite_energy_readings S (fun i => ‖A i y‖^2) costs
      (fun i => sq_nonneg _) total hΛ cost outside
    rw [readings_norm]
    calc
      (a - E/Λ) * ‖y‖^2 = a * ‖y‖^2 - (E*‖y‖^2)/Λ := by ring
      _ ≤ W - (E*‖y‖^2)/Λ := sub_le_sub_right lower _
      _ ≤ _ := bound
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((readings S A).continuous.norm.pow 2)

end
end NullConeFocusing

theorem solution {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset I) (A : I → H →L[ℂ] ℂ)
    (costs : I → ℝ) (prepared : Set H) (dense : Dense prepared)
    {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a) (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2) :
    let R : H →L[ℂ] EuclideanSpace ℂ S :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => ℂ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : S => A i.val)
    0 < a - E / Λ ∧ ∀ x : H, (a - E/Λ) * ‖x‖^2 ≤ ‖R x‖^2 := by
  exact NullConeFocusing.checked_uniform_readout_of_boundary_energy S A costs prepared dense hΛ gap outside physical
