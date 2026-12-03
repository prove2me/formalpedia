-- Prove2me | solution 1 for DiagLinesLDT.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:22.082017+00:00
-- url     : https://prove2.me/submissions/cc0c6184-7f96-46ca-99b9-d181dbdd2dec

import Definitions.hex_1f.hex_08.Def_DiagLinesLDT_Gamma
import Mathlib.Tactic.NormNum

open scoped BigOperators Kronecker
open DiagLinesLDT Matrix

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    star (maxEnt ι) ⬝ᵥ ((M ⊗ₖ N).mulVec (maxEnt ι)) =
      (Fintype.card ι : ℂ)⁻¹ * (M * N.transpose).trace := by
  classical
  have hsqrt :
      (((Real.sqrt (Fintype.card ι : ℝ) : ℝ) : ℂ)) ^ 2 = (Fintype.card ι : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)
  have hscale :
      (((Real.sqrt (Fintype.card ι : ℝ) : ℝ) : ℂ))⁻¹ *
        (((Real.sqrt (Fintype.card ι : ℝ) : ℝ) : ℂ))⁻¹ = (Fintype.card ι : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsqrt]
  simp [apply_ite, ite_mul, maxEnt, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = ((((Real.sqrt (Fintype.card ι : ℝ) : ℝ) : ℂ))⁻¹ *
      (((Real.sqrt (Fintype.card ι : ℝ) : ℝ) : ℂ))⁻¹) * (M i j * N i j) := by ac_rfl
    _ = _ := by rw [hscale]
