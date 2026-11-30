-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_uniform_cell_bias_sum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:20:57.270782+00:00
-- url     : https://prove2.me/submissions/2aad2d70-ec73-42b3-9206-72ab3b6c89a9

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
open Filter
open scoped Topology
set_option autoImplicit false

/-- Sum the uniform cell error and use the total length T of the partition. -/
theorem solution
    (T : ℝ) (hT : 0 ≤ T) (A B : ℕ → ℕ → ℝ)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ i ∈ Finset.range (n+1), |A n i-B n i| ≤ T/((n : ℝ)+1)*ε) :
    Tendsto (fun n => (∑ i ∈ Finset.range (n+1), A n i) -
      ∑ i ∈ Finset.range (n+1), B n i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / (T + 1) := div_pos hε (by linarith)
  filter_upwards [h (ε / (T + 1)) hp] with n hn
  rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ Finset.range (n+1), (A n i-B n i)| ≤
        ∑ i ∈ Finset.range (n+1), |A n i-B n i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n+1), T/((n : ℝ)+1)*(ε/(T+1)) :=
      Finset.sum_le_sum hn
    _ = T*(ε/(T+1)) := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
      field_simp
    _ < ε := by
      have he := (div_mul_cancel₀ ε (show T + 1 ≠ 0 by linarith))
      nlinarith
