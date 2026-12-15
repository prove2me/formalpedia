-- Prove2me | solution 1 for QDriftCompiler.eq_D1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:30:10.005883+00:00
-- url     : https://prove2.me/submissions/2bac2c8d-1f97-4fe9-a623-7630bf99be30

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

open QDriftCompiler

namespace EqD1Aux

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma proj0_mul_proj0 : proj0 * proj0 = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.mul_apply, Fin.sum_univ_two]

lemma proj1_mul_proj1 : proj1 * proj1 = proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.mul_apply, Fin.sum_univ_two]

lemma proj0_mul_proj1 : proj0 * proj1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

lemma proj1_mul_proj0 : proj1 * proj0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

lemma proj0_add_proj1 : proj0 + proj1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1]

/-- `(A, B) ↦ |0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B` as a ring hom. -/
def blockHom (d : ℕ) : (Op d × Op d) →+* Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ where
  toFun p := proj0 ⊗ₖ p.1 + proj1 ⊗ₖ p.2
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one]
    rw [← Matrix.add_kronecker, proj0_add_proj1, Matrix.one_kronecker_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
      proj0_mul_proj0, proj1_mul_proj1, proj0_mul_proj1, proj1_mul_proj0, Matrix.zero_kronecker,
      add_zero, zero_add]
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.kronecker_add]; abel

lemma blockHom_continuous (d : ℕ) : Continuous (blockHom d) := by
  have : (blockHom d : Op d × Op d → _) =
      fun p => proj0 ⊗ₖ p.1 + proj1 ⊗ₖ p.2 := rfl
  rw [this]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]
  fun_prop

lemma part1 {d : ℕ} (X : Op d) :
    controlled (NormedSpace.exp X) = NormedSpace.exp (proj1 ⊗ₖ X) := by
  have : CompleteSpace (Op d) := FiniteDimensional.complete ℂ _
  have : CompleteSpace (Op d × Op d) := @CompleteSpace.prod _ _ _ _ this this
  have h := @NormedSpace.map_exp (Op d × Op d) _ _ _ (by exact this) _ _ _ _ _ (blockHom d) (blockHom_continuous d) ((0 : Op d), X)
  have e1 : NormedSpace.exp ((0 : Op d), X) = (1, NormedSpace.exp X) := by
    ext1
    · erw [Prod.fst_exp]; simp
    · erw [Prod.snd_exp]; rfl
  erw [e1] at h
  have e2 : blockHom d ((0 : Op d), X) = proj1 ⊗ₖ X := by
    show proj0 ⊗ₖ (0 : Op d) + proj1 ⊗ₖ X = _
    simp
  rw [e2] at h
  exact h

lemma part2 {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) :
    proj1 ⊗ₖ hamiltonian h Hs = hamiltonian h (fun j => proj1 ⊗ₖ Hs j) := by
  ext p q
  simp [hamiltonian, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum, mul_left_comm]

/-- The isometry `|ψ⟩ ↦ |1⟩ ⊗ |ψ⟩`. -/
def embed (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
  Matrix.of fun p k => if p.1 = 1 ∧ p.2 = k then 1 else 0

lemma embed_conj_mul (d : ℕ) (A : Op d) : embed d * A * (embed d)ᴴ = proj1 ⊗ₖ A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;>
    simp [embed, proj1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

lemma embed_isometry (d : ℕ) : (embed d)ᴴ * embed d = 1 := by
  ext a b
  simp [embed, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, eq_comm]

attribute [-instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open scoped Matrix.Norms.L2Operator in
lemma part3 {d : ℕ} (A : Op d) : opNorm (proj1 ⊗ₖ A) = opNorm A := by
  have hV : ‖embed d‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (embed d)
    rw [embed_isometry] at h1
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Op d)
    simp only [Matrix.conjTranspose_one, mul_one] at h2
    have h3 : ‖(1 : Op d)‖ ≤ 1 := by
      rcases mul_eq_zero.mp (show ‖(1 : Op d)‖ * (‖(1 : Op d)‖ - 1) = 0 by linarith) with h | h
      · linarith
      · linarith
    nlinarith [norm_nonneg (embed d)]
  have hVt : ‖(embed d)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hV
  show ‖proj1 ⊗ₖ A‖ = ‖A‖
  apply le_antisymm
  · rw [← embed_conj_mul]
    calc ‖embed d * A * (embed d)ᴴ‖ ≤ ‖embed d * A‖ * ‖(embed d)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖embed d‖ * ‖A‖ * ‖(embed d)ᴴ‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := by ring
  · have hA : A = (embed d)ᴴ * (proj1 ⊗ₖ A) * embed d := by
      rw [← embed_conj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, embed_isometry, Matrix.one_mul,
        Matrix.mul_assoc, embed_isometry, Matrix.mul_one]
    calc ‖A‖ = ‖(embed d)ᴴ * (proj1 ⊗ₖ A) * embed d‖ := by rw [← hA]
      _ ≤ ‖(embed d)ᴴ * (proj1 ⊗ₖ A)‖ * ‖embed d‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(embed d)ᴴ‖ * ‖proj1 ⊗ₖ A‖ * ‖embed d‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖proj1 ⊗ₖ A‖ * 1 := by gcongr
      _ = ‖proj1 ⊗ₖ A‖ := by ring

end EqD1Aux

theorem solution {d : ℕ} :
    (∀ (H : Op d), H.IsHermitian → ∀ t : ℝ,
      controlled (NormedSpace.exp (((t : ℂ) * Complex.I) • H)) =
        NormedSpace.exp (((t : ℂ) * Complex.I) • (proj1 ⊗ₖ H))) ∧
    (∀ (L : ℕ) (h : Fin L → ℝ) (Hs : Fin L → Op d),
      proj1 ⊗ₖ hamiltonian h Hs = hamiltonian h (fun j => proj1 ⊗ₖ Hs j)) ∧
    (∀ A : Op d, opNorm (proj1 ⊗ₖ A) = opNorm A) := by
  refine ⟨fun H _ t => ?_, fun L h Hs => EqD1Aux.part2 h Hs, fun A => EqD1Aux.part3 A⟩
  rw [EqD1Aux.part1, Matrix.kronecker_smul]
