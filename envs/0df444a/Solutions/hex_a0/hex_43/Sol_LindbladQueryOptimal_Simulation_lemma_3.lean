-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:04:03.535967+00:00
-- url     : https://prove2.me/submissions/8163f873-ad65-4996-a21d-d545d0b3a4f7

import Definitions.hex_2c.hex_0c.Def_LindbladQueryOptimal_Simulation_Local
import Theorems.hex_94.hex_ac.Thm_LindbladQueryOptimal_Simulation_corollary_4

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open LindbladQueryOptimal.Simulation
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (n a : ℕ) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
      (ha : n ≤ a) (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ),
    0 ≤ δ → δ ≤ 1/2 →
    RandomDimReduction.Channel.diamond (fun X => localChannel L α δ X -
      dissipativeEvolution L (δ / α^2) X) ≤ ENNReal.ofReal (C * δ^2) := by
  obtain ⟨C, hC, h⟩ := corollary_4
  refine ⟨C, hC, fun n a L α O ha hA δ hδ0 hδ1 => ?_⟩
  have hα : 0 < α := hA.1
  have hα2 : 0 < α ^ 2 := by positivity
  have ht : 0 ≤ δ / α ^ 2 := div_nonneg hδ0 hα2.le
  have hr : 2 * α ^ 2 * (δ / α ^ 2) ≤ ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, mul_assoc, mul_div_cancel₀ δ hα2.ne']
    linarith
  have key := h n a L α O ha hA (δ / α ^ 2) 1 ht one_pos hr
  have e1 : α ^ 2 * (δ / α ^ 2) / ((1 : ℕ) : ℝ) = δ := by
    rw [Nat.cast_one, div_one, mul_div_cancel₀ δ hα2.ne']
  have e2 : C * α ^ 4 * (δ / α ^ 2) ^ 2 / ((1 : ℕ) : ℝ) = C * δ ^ 2 := by
    rw [Nat.cast_one, div_one]
    field_simp
  rw [e1, e2] at key
  simpa only [Function.iterate_one] using key
