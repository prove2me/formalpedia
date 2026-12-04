-- Prove2me | solution 1 for GlobalTheory.GLq.Opp.res_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:24:12.225178+00:00
-- url     : https://prove2.me/submissions/470b9a75-077e-42da-9313-1cc12a34eace

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Opp
variable {g : ℕ} [Fact g.Prime] {k l n : ℕ}
theorem solution (σ : Fin k ⊕ Fin l ≃ Fin n) (χ : Gn g n → ℂ) (hχ : IsClass χ) (x : Gn g k) (y : Gn g l) :
    res k l χ x y = ((g : ℂ) ^ (k * l))⁻¹ * ∑ B, χ (par σ x B y) := by
  have hn : k + l = n := by simpa using Fintype.card_congr σ
  subst hn
  set τ : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv with hτ
  have hτl : ∀ i : Fin k, ((τ (.inl i) : Fin (k + l)) : ℕ) = i := fun i => by simp [hτ]
  have hτr : ∀ i : Fin l, ((τ (.inr i) : Fin (k + l)) : ℕ) = k + i := fun i => by simp [hτ]
  have hpar : ∀ (σ' : Fin k ⊕ Fin l ≃ Fin (k + l)) (B : Matrix (Fin k) (Fin l) (ZMod g)) (a b : Fin k ⊕ Fin l),
      ((par σ' x B y : Gn g (k + l)) : Mt g (k + l)) (σ' a) (σ' b) =
        Matrix.fromBlocks (x : Mt g k) B 0 (y : Mt g l) a b := by
    intro σ' B a b
    simp [par, Matrix.reindex_apply]
  have htl : ∀ (M : Mt g (k + l)) (i j : Fin k), tl k M i j = M (τ (.inl i)) (τ (.inl j)) := by
    intro M i j
    simp only [tl, entN]
    rw [dif_pos ⟨by omega, by omega⟩]
    congr 1 <;> exact Fin.ext (hτl _).symm
  have hbr : ∀ (M : Mt g (k + l)) (i j : Fin l), br k l M i j = M (τ (.inr i)) (τ (.inr j)) := by
    intro M i j
    simp only [br, entN]
    rw [dif_pos ⟨by omega, by omega⟩]
    congr 1 <;> exact Fin.ext (hτr _).symm
  have hconj : ∀ B, χ (par σ x B y) = χ (par τ x B y) := by
    intro B
    let e : Fin (k + l) ≃ Fin (k + l) := σ.symm.trans τ
    let Q : Gn g (k + l) := ⟨e.symm.toPEquiv.toMatrix, e.toPEquiv.toMatrix,
      by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
        PEquiv.toMatrix_refl],
      by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
        PEquiv.toMatrix_refl]⟩
    have hQ : par τ x B y = Q * par σ x B y * Q⁻¹ := by
      apply Units.ext
      show ((par τ x B y : Gn g (k + l)) : Mt g (k + l)) =
        e.symm.toPEquiv.toMatrix * ((par σ x B y : Gn g (k + l)) : Mt g (k + l)) * e.toPEquiv.toMatrix
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      ext i j
      obtain ⟨a, rfl⟩ := τ.surjective i
      obtain ⟨b, rfl⟩ := τ.surjective j
      rw [hpar]
      simp only [Matrix.submatrix_apply, id]
      have h1 : ∀ c, e.symm (τ c) = σ c := fun c => by simp [e]
      rw [h1, h1, hpar]
    rw [hQ]; exact (hχ _ _).symm
  unfold res
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z : Gn g (k + l) => Matrix.of fun i j => (z : Mt g (k + l)) (τ (.inl i)) (τ (.inr j)))
    (fun B => par τ x B y) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro B _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro i j hj hi
      obtain ⟨a, rfl⟩ := τ.surjective i
      obtain ⟨b, rfl⟩ := τ.surjective j
      rw [hpar]
      rcases a with a | a <;> rcases b with b | b
      · rw [hτl] at hi; exact absurd a.isLt (by omega)
      · rw [hτr] at hj; omega
      · rfl
      · rw [hτr] at hj; omega
    · ext i j; rw [htl, hpar]; rfl
    · ext i j; rw [hbr, hpar]; rfl
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hP, htlz, hbrz⟩ := hz
    apply Units.ext
    ext i j
    obtain ⟨a, rfl⟩ := τ.surjective i
    obtain ⟨b, rfl⟩ := τ.surjective j
    rw [hpar]
    rcases a with a | a <;> rcases b with b | b
    · rw [Matrix.fromBlocks_apply₁₁, ← htlz, htl]
    · rw [Matrix.fromBlocks_apply₁₂]; rfl
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact (hP _ _ (by rw [hτl]; exact b.isLt) (by rw [hτr]; omega)).symm
    · rw [Matrix.fromBlocks_apply₂₂, ← hbrz, hbr]
  · intro B _
    ext i j
    simp only [Matrix.of_apply]
    rw [hpar]; rfl
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨hP, htlz, hbrz⟩ := hz
    rw [hconj]
    congr 1
    symm
    apply Units.ext
    ext i j
    obtain ⟨a, rfl⟩ := τ.surjective i
    obtain ⟨b, rfl⟩ := τ.surjective j
    rw [hpar]
    rcases a with a | a <;> rcases b with b | b
    · rw [Matrix.fromBlocks_apply₁₁, ← htlz, htl]
    · rw [Matrix.fromBlocks_apply₁₂]; rfl
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact (hP _ _ (by rw [hτl]; exact b.isLt) (by rw [hτr]; omega)).symm
    · rw [Matrix.fromBlocks_apply₂₂, ← hbrz, hbr]
