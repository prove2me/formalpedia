-- Prove2me | solution 1 for BN.MX_z0_z0_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:46:40.869887+00:00
-- url     : https://prove2.me/submissions/bfc5f1dc-c831-4463-a98a-8a93bc40623c

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem solution (hs : ∀ i, 0 < s i) (hx : ∀ j, 0 ≤ x j) :
    0 < M (Xconfig s t ρ x) idxZ0 idxZ0 := by
  have hX : Xconfig s t ρ x idxZ0 idxZ0 = 1 := by
    simp [Xconfig, configVec, idxZ0, z0, dotProduct, Fin.sum_univ_two]
  have hlap : ∀ (X : Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ) i j, 0 ≤ laplacianCoeff X i j := by
    intro X i j; unfold laplacianCoeff; split_ifs <;> positivity
  unfold M
  simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, hX]
  have : 0 ≤ ∑ i, ∑ j, laplacianCoeff (Xconfig s t ρ x) i j *
      ((e i - e j) idxZ0 * (e i - e j) idxZ0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hlap _ _ _) (mul_self_nonneg _)
  linarith

