-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TransM.unitary_of_Qm
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:11:02.050503+00:00
-- url     : https://prove2.me/submissions/9b7a8653-639e-4888-8e77-846b6b78fce8

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_44.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JTransMB
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open ReciprocityTheory.ChartRestriction.DS.Mult1.TransM Matrix Formalism.QuantumDeterminants

theorem aux_Hpk_left {k r : ℕ} (i j : Fin (2 * r + k + 1)) (hi : pK k r i) :
    Hpk k r i j = if i = j then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hi
  simp only [Hpk, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | omega

theorem aux_Hpk_right {k r : ℕ} (i j : Fin (2 * r + k + 1)) (hj : pK k r j) :
    Hpk k r i j = if i = j then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hj
  simp only [Hpk, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | omega

theorem aux_Qm_mul {k r : ℕ} (a c : Matrix {i // pK k r i} {i // pK k r i} ℂ)
    (b d : Matrix {i // ¬pK k r i} {i // ¬pK k r i} ℂ) : Qm a b * Qm c d = Qm (a * c) (b * d) := by
  unfold Qm
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem aux_Qm_conj {k r : ℕ} (a : Matrix {i // pK k r i} {i // pK k r i} ℂ)
    (b : Matrix {i // ¬pK k r i} {i // ¬pK k r i} ℂ) : (Qm a b)ᴴ = Qm aᴴ bᴴ := by
  unfold Qm
  simp only [Matrix.reindex_apply]
  rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  simp

theorem aux_Qm_inj {k r : ℕ} (a c : Matrix {i // pK k r i} {i // pK k r i} ℂ)
    (b d : Matrix {i // ¬pK k r i} {i // ¬pK k r i} ℂ) (h : Qm a b = Qm c d) : a = c := by
  unfold Qm at h
  simp only [Matrix.reindex_apply] at h
  ext x y
  have h1 := congrFun (congrFun h x.1) y.1
  simp only [Matrix.submatrix_apply, Equiv.sumCompl_symm_apply_of_pos x.2, Equiv.sumCompl_symm_apply_of_pos y.2,
    Matrix.fromBlocks_apply₁₁] at h1
  exact h1

theorem aux_Hpk_eq_Qm {k r : ℕ} :
    Hpk k r = Qm 1 ((Hpk k r).submatrix Subtype.val Subtype.val) := by
  ext i j
  unfold Qm
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : pK k r i <;> by_cases hj : pK k r j
  · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_pos hj]
    simp [aux_Hpk_left i j hi, Matrix.one_apply, Subtype.ext_iff]
  · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_neg hj]
    rw [aux_Hpk_left i j hi]
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [this]
  · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_pos hj]
    rw [aux_Hpk_right i j hj]
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [this]
  · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_neg hj]
    simp
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.TransM
variable {k r : ℕ}
theorem _root_.solution (m : Matrix {i // pK k r i} {i // pK k r i} ℂ) (hx : Qm m 1 ∈ UH (Hpk k r)) : mᴴ * m = 1  := by
  have h1 : (Qm m 1)ᴴ * Hpk k r * Qm m 1 = Hpk k r := hx
  have hH := aux_Hpk_eq_Qm (k := k) (r := r)
  generalize (Hpk k r).submatrix Subtype.val Subtype.val = H' at hH
  rw [hH, aux_Qm_conj, aux_Qm_mul, aux_Qm_mul] at h1
  have := aux_Qm_inj _ _ _ _ h1
  simpa using this

