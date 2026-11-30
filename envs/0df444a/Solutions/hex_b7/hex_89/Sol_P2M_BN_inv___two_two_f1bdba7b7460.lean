-- Prove2me | solution 1 for P2M_BN_inv___two_two_f1bdba7b7460
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:23:39.822071+00:00
-- url     : https://prove2.me/submissions/3477db73-da03-429e-920b-c11540c98b80

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
theorem _root_.solution (hq : ∀ i, 0 < q i) :
    (𝒜 t q)⁻¹ 2 2 = D2 t q / Δ t q  := by
  have e : ∀ a b : Fin 3, 𝒜 t q a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b + ∑ i, q i * (v (t i) a * v (t i) b) := fun a b => by
    simp [𝒜, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have hadj : (𝒜 t q).adjugate 2 2 = D2 t q := by
    have e00 : 𝒜 t q 0 0 = a0 t q := by simp [e, v, a0, m]
    have e11 : 𝒜 t q 1 1 = 1 + 2 * m t q 2 := by
      rw [e]; simp only [v, m, Finset.mul_sum, Matrix.one_apply_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp; linear_combination (q i * t i ^ 2) * h2
    have e01 : 𝒜 t q 0 1 = -Real.sqrt 2 * m t q 1 := by
      rw [e]; simp only [v, m, Finset.mul_sum, pow_one, Matrix.one_apply, Fin.isValue]
      simp
      exact Finset.sum_congr rfl fun i _ => by ring
    have e10 : 𝒜 t q 1 0 = -Real.sqrt 2 * m t q 1 := by
      rw [← e01, e, e]
      simp [mul_comm]
    rw [Matrix.adjugate_fin_three]
    simp [e00, e11, e01, e10, D2]
    linear_combination (m t q 1 ^ 2) * h2
  rw [hadj, Δ]; ring



