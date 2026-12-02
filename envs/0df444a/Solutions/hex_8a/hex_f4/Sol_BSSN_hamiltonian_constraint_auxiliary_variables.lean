-- Prove2me | solution 1 for BSSN.hamiltonian_constraint_auxiliary_variables
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:51:21.709323+00:00
-- url     : https://prove2.me/submissions/d54a4d88-a41e-4474-8b5e-2e06f0f5207b

import Definitions.hex_42.hex_5d.Def_BSSN
set_option autoImplicit false

open BSSN Matrix

theorem solution (D : BSSN.BSSNData) :
    BSSN.KijKij D = BSSN.AijSq D + (BSSN.traceK D) ^ 2 / 3 := by
  have hA : D.gamma⁻¹ * Aij D = D.gamma⁻¹ * D.K - ((1/3 : ℝ) * traceK D) • 1 := by
    simp only [Aij, Matrix.mul_sub, Matrix.mul_smul, gamma_inv_mul_self, smul_smul]
  have ht : (D.gamma⁻¹ * D.K).trace = traceK D :=
    (gTrace_eq_trace_of_symm D.hKsymm).symm
  have hAs : (Aij D)ᵀ = Aij D := (Aij_symm D).eq
  have hKs : D.Kᵀ = D.K := D.hKsymm.eq
  unfold KijKij AijSq
  rw [hAs, hKs]
  have hgroup (X : Matrix (Fin 3) (Fin 3) ℝ) :
      D.gamma⁻¹ * X * D.gamma⁻¹ * X = (D.gamma⁻¹ * X) * (D.gamma⁻¹ * X) := by
    simp only [Matrix.mul_assoc]
  rw [hgroup, hgroup, hA]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.trace_sub, Matrix.trace_smul, ht,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ring

#print axioms solution
