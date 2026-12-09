-- Prove2me | solution 1 for HKOT23.FiniteSampler.continuous_two_level_special_unitary_embedding
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:17:41.698826+00:00
-- url     : https://prove2.me/submissions/4b995387-d8e7-4764-b30b-d879dc46044e

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

def twoLevelEmbedding {n : ℕ} (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialUnitaryGroup (Fin (2+n)) ℂ where
  toFun U := ⟨Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1), by
    obtain ⟨hU,hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_,?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      have h : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      change Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1) *
        (Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1))ᴴ = 1
      have main : (Matrix.fromBlocks U.val (0 : Matrix (Fin 2) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin 2) ℂ) 1) *
          (Matrix.fromBlocks U.val (0 : Matrix (Fin 2) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin 2) ℂ) 1)ᴴ = 1 := by
        rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
        simpa [h] using
          (Matrix.fromBlocks_one (l := Fin 2) (m := Fin n) (α := ℂ))
      have Hr : (Matrix.reindex e e (Matrix.fromBlocks U.val (0 : Matrix (Fin 2) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin 2) ℂ) 1))ᴴ =
          Matrix.reindex e e (Matrix.fromBlocks U.val (0 : Matrix (Fin 2) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin 2) ℂ) 1)ᴴ := by
        ext i j; rfl
      rw [Hr]
      change (Matrix.reindexRingEquiv ℂ e _) * (Matrix.reindexRingEquiv ℂ e _) = _
      rw [← map_mul,main,map_one]
    · rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,hdet,Matrix.det_one,mul_one]⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.reindex e e (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one]
    exact (Matrix.reindexRingEquiv ℂ e).map_one
  map_mul' U V := by
    apply Subtype.ext
    change Matrix.reindex e e (Matrix.fromBlocks (U.val*V.val) 0 0 1) =
      Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1) * Matrix.reindex e e (Matrix.fromBlocks V.val 0 0 1)
    change (Matrix.reindexRingEquiv ℂ e) _ = (Matrix.reindexRingEquiv ℂ e) _ * (Matrix.reindexRingEquiv ℂ e) _
    rw [← map_mul,Matrix.fromBlocks_multiply]
    simp

theorem solution (n : ℕ) (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) :
    ∃ E : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialUnitaryGroup (Fin (2+n)) ℂ,
      Continuous E ∧
        ∀ U, (E U).val = Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1) := by
  refine ⟨twoLevelEmbedding e,continuous_induced_rng.mpr ?_,fun _ => rfl⟩
  apply continuous_matrix
  intro i j
  change Continuous (fun U : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
    Matrix.fromBlocks U.val (0 : Matrix (Fin 2) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin 2) ℂ) 1 (e.symm i) (e.symm j))
  generalize e.symm i = ii
  generalize e.symm j = jj
  cases ii <;> cases jj
  · simp only [Matrix.fromBlocks_apply₁₁]
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  all_goals simp only [Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]; exact continuous_const
