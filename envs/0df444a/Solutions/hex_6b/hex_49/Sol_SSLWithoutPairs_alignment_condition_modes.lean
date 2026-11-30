-- Prove2me | solution 1 for SSLWithoutPairs.alignment_condition_modes
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:50:20.09358+00:00
-- url     : https://prove2.me/submissions/fae78bc3-0093-4261-ae1c-8294a8f306c1

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution {d : ℕ} (αp σ η τ : ℝ) (hαp : 0 < αp) (hη : 0 ≤ η)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (p s : Fin d → ℝ) (hinv : ∀ j, s j = αp⁻¹ * p j ^ 2) :
    (alignK αp σ η τ
        ((U : Matrix (Fin d) (Fin d) ℝ) * diagonal s * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ)
        ((U : Matrix (Fin d) (Fin d) ℝ) * diagonal p * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ)).PosDef ↔
      ∀ j, modeDelta σ η τ (p j) < (αp * (1 + σ ^ 2) * s j + η) / 2 := by
  classical
  let A : Matrix (Fin d) (Fin d) ℝ := U
  have leftInv : Aᵀ * A = 1 := by simpa [A, Matrix.star_eq_conjTranspose] using U.property.1
  have rightInv : A * Aᵀ = 1 := by simpa [A, Matrix.star_eq_conjTranspose] using U.property.2
  let C := fun (M : Matrix (Fin d) (Fin d) ℝ) => A * M * Aᵀ
  have cm (M N : Matrix (Fin d) (Fin d) ℝ) : C M * C N = C (M * N) := by
    dsimp [C]
    calc
      _ = A * M * (Aᵀ * A) * N * Aᵀ := by noncomm_ring
      _ = _ := by rw [leftInv]; simp [mul_assoc]
  have ca (M N : Matrix (Fin d) (Fin d) ℝ) : C M + C N = C (M+N) := by simp [C, mul_add, add_mul]
  have cd (M N : Matrix (Fin d) (Fin d) ℝ) : C M - C N = C (M-N) := by simp [C, mul_sub, sub_mul]
  have cs (r : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : r • C M = C (r • M) := by simp [C]
  have co : C 1 = 1 := by simpa [C] using rightInv
  change (alignK αp σ η τ (C (diagonal s)) (C (diagonal p))).PosDef ↔ _
  unfold alignK
  rw [cs, cm, ca, cs, cd, cs, ← co, cs, ca]
  have unitA : IsUnit A := (Unitary.toUnits U).isUnit
  have equiv (M : Matrix (Fin d) (Fin d) ℝ) : (C M).PosDef ↔ M.PosDef := by
    simpa [C, Matrix.star_eq_conjTranspose] using (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := M) unitA)
  rw [equiv, diagonal_mul_diagonal, ← diagonal_smul, diagonal_add, ← diagonal_smul, diagonal_sub, ← diagonal_smul, ← diagonal_one', ← diagonal_smul, diagonal_add, posDef_diagonal_iff]
  apply forall_congr'
  intro j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, modeDelta]
  have h : 1 + σ ^ 2 ≠ 0 := by positivity
  have cancel : (1 + σ ^ 2) * (τ / (1 + σ ^ 2)) = τ := by field_simp
  rw [mul_sub, ← mul_assoc (1 + σ ^ 2) (τ / (1 + σ ^ 2)), cancel]
  constructor <;> intro hyp <;> linarith only [hyp]

end SSLWithoutPairs
