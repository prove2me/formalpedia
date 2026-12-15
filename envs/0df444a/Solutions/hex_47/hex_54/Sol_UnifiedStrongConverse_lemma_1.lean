-- Prove2me | solution 1 for UnifiedStrongConverse.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:00:41.851833+00:00
-- url     : https://prove2.me/submissions/f5033ad8-2a8b-4345-9148-47200dcb3672

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

lemma idTensor_isCPTP (A : Type) {B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (E : MatrixMap B C ℂ) (hE : IsCPTP E) :
    IsCPTP (idTensor A E) :=
  ⟨MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hE.1,
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hE.2⟩

lemma idTensor_kron {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (E : MatrixMap B C ℂ) (X : Matrix A A ℂ)
    (Y : Matrix B B ℂ) : idTensor A E (X ⊗ₖ Y) = X ⊗ₖ E Y := by
  unfold idTensor
  rw [MatrixMap.kron_map_of_kron_state]
  rfl

lemma ptrB_idTensor {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (E : MatrixMap B C ℂ)
    (hE : E.IsTracePreserving) (ρ : Matrix (A × B) (A × B) ℂ) :
    ptrB (idTensor A E ρ) = ptrB ρ := by
  ext i i'
  have ht : ∀ c₁ c₂ : B, ∑ j, E (single c₁ c₂ 1) j j = if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂
    have h := hE (single c₁ c₂ (1 : ℂ))
    simp only [Matrix.trace, Matrix.diag] at h
    rw [h]
    split_ifs with hc
    · subst hc; simp [Matrix.single_apply]
    · refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Matrix.single_apply]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hc rfl
  simp only [ptrB, idTensor, Matrix.of_apply, MatrixMap.kron_def]
  simp [Matrix.single_apply, ite_and]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ht]
  simp

lemma density_map {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (E : MatrixMap B C ℂ) (hE : IsCPTP E) (σ : Matrix B B ℂ) (hσ : IsDensity σ) :
    IsDensity (E σ) :=
  ⟨hE.1.IsPositive hσ.1, (hE.2 σ).trans hσ.2⟩

lemma ptrB_psd {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptrB ρ).PosSemidef := by
  have h : ptrB ρ = ∑ j : B, ρ.submatrix (fun i => (i, j)) (fun i => (i, j)) := by
    ext i i'
    simp [ptrB, Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun j _ => hρ.submatrix _

lemma reindex_isCPTP {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) : IsCPTP (MatrixMap.submatrix ℂ e.symm) := by
  refine ⟨MatrixMap.IsCompletelyPositive.submatrix _, fun x => ?_⟩
  change (x.submatrix e.symm e.symm).trace = x.trace
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => x i i)

lemma ptrB_assoc {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ)
    (ρC : Matrix C C ℂ) (hC : ρC.trace = 1) :
    ptrB (Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (ρ ⊗ₖ ρC)) =
      ptrB ρ := by
  ext i i'
  have h : ∑ c, ρC c c = 1 := hC
  simp only [ptrB, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
    ← Finset.mul_sum, h, mul_one]

end UnifiedStrongConverse

open Matrix MatrixMap RegChannelRenyi UnifiedStrongConverse in
theorem solution (D : GenDiv) :
    (Prop1 D → ∀ (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ) (E : MatrixMap B C ℂ),
      IsDensity ρ → IsCPTP E → Kc D (idTensor A E ρ) ≤ Kc D ρ) ∧
    (Prop1 D → ∀ (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ) (E : MatrixMap B C ℂ),
      IsDensity ρ → IsCPTP E → Kq D (idTensor A E ρ) ≤ Kq D ρ) ∧
    (Prop1 D → Prop2 D → ∀ (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B]
      [DecidableEq B] [Fintype C] [DecidableEq C] (ρ : Matrix (A × B) (A × B) ℂ)
      (ρC : Matrix C C ℂ), IsDensity ρ → IsDensity ρC →
      Kc D (Matrix.reindex (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) (ρ ⊗ₖ ρC)) ≤
        Kc D ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 A B C _ _ _ _ _ _ ρ E hρ hE
    unfold Kc
    refine le_iInf₂ fun σ hσ => ?_
    have h := h1 _ _ (idTensor A E) (idTensor_isCPTP A E hE) ρ (ptrB ρ ⊗ₖ σ) hρ.1
      ((ptrB_psd ρ hρ.1).kronecker hσ.1)
    rw [idTensor_kron] at h
    refine (iInf₂_le (E σ) (density_map E hE σ hσ)).trans ?_
    rw [ptrB_idTensor E hE.2 ρ]
    exact h
  · intro h1 A B C _ _ _ _ _ _ ρ E hρ hE
    unfold Kq
    refine le_iInf₂ fun σ hσ => ?_
    have h := h1 _ _ (idTensor A E) (idTensor_isCPTP A E hE) ρ ((1 : Matrix A A ℂ) ⊗ₖ σ) hρ.1
      (Matrix.PosSemidef.one.kronecker hσ.1)
    rw [idTensor_kron] at h
    exact (iInf₂_le (E σ) (density_map E hE σ hσ)).trans h
  · intro h1 h2 A B C _ _ _ _ _ _ ρ ρC hρ hC
    set e := Equiv.prodAssoc A B C
    unfold Kc
    refine le_iInf₂ fun σ hσ => ?_
    have hσC : IsDensity (σ ⊗ₖ ρC) :=
      ⟨hσ.1.kronecker hC.1, by rw [Matrix.trace_kronecker, hσ.2, hC.2, one_mul]⟩
    refine (iInf₂_le (σ ⊗ₖ ρC) hσC).trans ?_
    rw [ptrB_assoc ρ ρC hC.2, ← Matrix.kronecker_assoc]
    have h := h1 _ _ (MatrixMap.submatrix ℂ e.symm) (reindex_isCPTP e) (ρ ⊗ₖ ρC)
      (ptrB ρ ⊗ₖ σ ⊗ₖ ρC) (hρ.1.kronecker hC.1)
      (((ptrB_psd ρ hρ.1).kronecker hσ.1).kronecker hC.1)
    rw [← h2 _ _ ρ (ptrB ρ ⊗ₖ σ) ρC hρ.1 ((ptrB_psd ρ hρ.1).kronecker hσ.1) hC]
    exact h
