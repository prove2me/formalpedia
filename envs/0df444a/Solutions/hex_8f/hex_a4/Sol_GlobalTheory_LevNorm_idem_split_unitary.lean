-- Prove2me | solution 1 for GlobalTheory.LevNorm.idem_split_unitary
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:35:29.678896+00:00
-- url     : https://prove2.me/submissions/e8e9495a-6fd7-458c-99ce-a1efc2483608

import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_89.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponent
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.LevNorm
variable {R : Type} [CommRing R] {n : ℕ}
theorem _root_.solution (τ : R →+* R) (hτ : ∀ x, τ (τ x) = x) (a b : R) (ha : a * a = a) (hb : b * b = b)
    (hab : a * b = 0) (hτa : τ a = b)
    (G Gi X Xi : Matrix (Fin n) (Fin n) R) (hG : G * Gi = 1) (hXi : Xi * X = 1) (hGh : cT τ G = G) :
    cT τ (a • X + b • (Gi * cT τ Xi * G) + (1 - a - b) • (1 : Matrix (Fin n) (Fin n) R)) * G *
      (a • X + b • (Gi * cT τ Xi * G) + (1 - a - b) • (1 : Matrix (Fin n) (Fin n) R)) = G  := by
  have hcTs : ∀ (r : R) (M : Matrix (Fin n) (Fin n) R), cT τ (r • M) = τ r • cT τ M := by
    intro r M; ext i j; simp [cT]
  have hcTa : ∀ (M N : Matrix (Fin n) (Fin n) R), cT τ (M + N) = cT τ M + cT τ N := by
    intro M N; ext i j; simp [cT]
  have hcT1 : cT τ (1 : Matrix (Fin n) (Fin n) R) = 1 := by
    simp [cT]
  have hcTm : ∀ M N : Matrix (Fin n) (Fin n) R, cT τ (M * N) = cT τ N * cT τ M := by
    intro M N; simp [cT, Matrix.map_mul, Matrix.transpose_mul]
  have hcTc : ∀ M : Matrix (Fin n) (Fin n) R, cT τ (cT τ M) = M := by
    intro M; ext i j; simp [cT, hτ]
  have hτb : τ b = a := by rw [← hτa, hτ]
  have hba : b * a = 0 := by rw [mul_comm]; exact hab
  generalize hcdef : 1 - a - b = c
  have hτc : τ c = c := by
    rw [← hcdef, map_sub, map_sub, map_one, hτa, hτb]; ring
  have hcc : c * c = c := by rw [← hcdef]; linear_combination ha + hb + 2 * hab
  have hac : a * c = 0 := by rw [← hcdef]; linear_combination (-1 : R) * ha - hab
  have hca : c * a = 0 := by rw [mul_comm]; exact hac
  have hbc : b * c = 0 := by rw [← hcdef]; linear_combination (-1 : R) * hb - hab
  have hcb : c * b = 0 := by rw [mul_comm]; exact hbc
  have habc : a + b + c = 1 := by linear_combination (-1 : R) * hcdef
  have hGiG : cT τ Gi * G = 1 := by
    have := congrArg (cT τ) hG
    rw [hcTm, hGh, hcT1] at this
    exact this
  have hPY : cT τ X * cT τ Xi = 1 := by
    have := congrArg (cT τ) hXi
    rw [hcTm, hcT1] at this
    exact this
  have e1 : cT τ X * G * (Gi * cT τ Xi * G) = G := by
    calc cT τ X * G * (Gi * cT τ Xi * G) = cT τ X * (G * Gi) * (cT τ Xi * G) := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hG, Matrix.mul_one, ← Matrix.mul_assoc, hPY, Matrix.one_mul]
  have e2 : G * (Xi * cT τ Gi) * G * X = G := by
    calc G * (Xi * cT τ Gi) * G * X = G * Xi * (cT τ Gi * G) * X := by simp only [Matrix.mul_assoc]
      _ = G := by rw [hGiG, Matrix.mul_one, Matrix.mul_assoc, hXi, Matrix.mul_one]
  have hU : cT τ (a • X + b • (Gi * cT τ Xi * G) + c • (1 : Matrix (Fin n) (Fin n) R))
      = b • cT τ X + a • (G * (Xi * cT τ Gi)) + c • (1 : Matrix (Fin n) (Fin n) R) := by
    rw [hcTa, hcTa, hcTs, hcTs, hcTs, hcT1, hτa, hτb, hτc, hcTm, hcTm]
    simp only [hGh, hcTc, Matrix.mul_assoc]
  rw [hU]
  have h1 : (a + b + c) • G = G := by rw [habc, one_smul]
  refine Eq.trans ?_ h1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.one_mul,
    Matrix.mul_one, ha, hb, hcc, hab, hba, hac, hca, hbc, hcb, zero_smul, add_zero, zero_add, e1, e2]
  simp only [add_smul]

