-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P13.diagonalS_inTetrahedron
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:42.453171+00:00
-- url     : https://prove2.me/submissions/95f027c4-8c31-49cc-af39-a363160491c4

import Definitions.hex_18.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P13
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
noncomputable section
open QAlgorithms.Papers.Independent.Intakethird100.P13

theorem solution (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    (fun i : Fin 3 => sCoordinate p i i.succ) ∈ pauliTetrahedron := by
  let w : Fin 4 × Fin 4 → ℝ := fun kl => p kl.2 kl.1 / 4
  let z : Fin 4 × Fin 4 → BlochCoordinates := fun kl i =>
    (-1 : ℝ) ^ (labelKroneckerDelta kl.1 0 + labelKroneckerDelta i.succ 2 +
      labelKroneckerDelta i.succ 0 + labelKroneckerDelta kl.1 i.succ +
      labelKroneckerDelta i.succ kl.2 + labelKroneckerDelta 0 kl.2)
  have hw0 : ∀ kl, 0 ≤ w kl := fun kl => div_nonneg ((hp kl.1).1 kl.2) (by norm_num)
  have hw1 : ∑ kl, w kl = 1 := by
    simp only [w, Fintype.sum_prod_type, ← Finset.sum_div]
    have hh : ∀ k, ∑ l, p l k = 1 := fun k => (hp k).2
    simp_rw [hh]
    norm_num
  have hz : ∀ kl, z kl ∈ Set.range bellVertex := by
    rintro ⟨k,l⟩
    fin_cases k <;> fin_cases l
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨3, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨1, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    · refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [z, bellVertex, labelKroneckerDelta, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  apply mem_convexHull_of_exists_fintype w z hw0 hw1 hz
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  unfold sCoordinate
  simp only [w, z]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring
