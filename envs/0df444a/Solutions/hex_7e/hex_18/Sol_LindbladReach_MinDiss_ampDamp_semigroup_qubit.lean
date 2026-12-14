-- Prove2me | solution 1 for LindbladReach.MinDiss.ampDamp_semigroup_qubit
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:21.648624+00:00
-- url     : https://prove2.me/submissions/894e4104-07b6-4590-9e22-43072ff976b5

import Mathlib
import Definitions.hex_7a.hex_1d.Def_LindbladReach_MinDiss_Setting

open LindbladReach.MinDiss
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

private theorem exp_on_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (v : E) (c : ℂ) (h : A v = c • v) :
    NormedSpace.exp A v = Complex.exp c • v := by
  have hp (n : ℕ) : (A ^ n) v = c ^ n • v := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ n ih =>
      rw [pow_succ]
      change (A ^ n) (A v) = _
      rw [h, map_smul, ih, smul_smul, pow_succ']
  rw [Complex.exp_eq_exp_ℂ]
  have hs := (ContinuousLinearMap.apply ℂ E v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  apply hs.unique
  simpa only [ContinuousLinearMap.apply_apply, smul_apply, hp,
    smul_smul, smul_eq_mul] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v

theorem solution (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp ((t : ℂ) • dissipator (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ρ =
      !![ρ 0 0 + (1 - (Real.exp (-2 * t) : ℂ)) * ρ 1 1, (Real.exp (-t) : ℂ) * ρ 0 1;
         (Real.exp (-t) : ℂ) * ρ 1 0, (Real.exp (-2 * t) : ℂ) * ρ 1 1] := by
  let A := (t : ℂ) • dissipator (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![ρ 0 0 + ρ 1 1, 0; 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, ρ 0 1; ρ 1 0, 0]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![-ρ 1 1, 0; 0, ρ 1 1]
  have hρ : ρ = X + Y + Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, Z]
  have hA (M : Matrix (Fin 2) (Fin 2) ℂ) :
      A M = (t : ℂ) • !![2 * M 1 1, -M 0 1; -M 1 0, -2 * M 1 1] := by
    unfold A
    rw [smul_apply, dissipator_apply]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp
    ring
  have hX : A X = (0 : ℂ) • X := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hY : A Y = ((-t : ℝ) : ℂ) • Y := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hZ : A Z = ((-2 * t : ℝ) : ℂ) • Z := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z] <;> ring
  refine (congrArg (fun M => NormedSpace.exp A M) hρ).trans ?_
  rw [map_add, map_add, exp_on_component A X _ hX, exp_on_component A Y _ hY,
    exp_on_component A Z _ hZ, Complex.exp_zero, one_smul, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y, Z]
  ring
