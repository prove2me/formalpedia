-- Prove2me | solution 1 for HKOT23.FiniteSampler.two_level_givens_action
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:12:52.853852+00:00
-- url     : https://prove2.me/submissions/75173708-4b93-463e-bc86-7d29d6c41c80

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

private theorem continuous_two_level_embedding (n : ℕ) (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) :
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

open Matrix Complex
open scoped ComplexConjugate

private theorem two_coordinate_givens_rotation (a b : ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      U.val *ᵥ ![a,b] = ![(Real.sqrt (Complex.normSq a+Complex.normSq b) : ℂ),0] := by
  let t := Real.sqrt (Complex.normSq a+Complex.normSq b)
  have ht2 : t^2 = Complex.normSq a+Complex.normSq b :=
    Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  by_cases ht : t = 0
  · have H : Complex.normSq a+Complex.normSq b = 0 := by simpa [ht] using ht2.symm
    have H₁ : Complex.normSq a = 0 := by linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b]
    have H₂ : Complex.normSq b = 0 := by linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b]
    have ha := Complex.normSq_eq_zero.mp H₁
    have hb := Complex.normSq_eq_zero.mp H₂
    exact ⟨1,by simp [ha,hb,← show Real.sqrt (Complex.normSq a+Complex.normSq b) = t from rfl,ht]⟩
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have ht2C : (t:ℂ)^2 = (Complex.normSq a:ℂ)+(Complex.normSq b:ℂ) := by exact_mod_cast ht2
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    !![conj a/(t:ℂ),conj b/(t:ℂ);-b/(t:ℂ),a/(t:ℂ)]
  have conj_div_t (z : ℂ) : conj (z/(t:ℂ)) = conj z/(t:ℂ) := by simp
  have hnormA : a * conj a = (Complex.normSq a:ℂ) := Complex.mul_conj _
  have hnormB : b * conj b = (Complex.normSq b:ℂ) := Complex.mul_conj _
  have hu : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [U,Fin.sum_univ_two,Matrix.mul_apply,Matrix.star_apply,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
          Matrix.cons_val_fin_one,Matrix.empty_val',Matrix.one_apply,
          conj_div_t,map_neg,starRingEnd_self_apply] <;> norm_num <;>
        field_simp [hc] <;> first | linear_combination hnormA+hnormB-ht2C | ring
    · rw [show U.det = _ from Matrix.det_fin_two_of ..]
      field_simp [hc]
      linear_combination hnormA+hnormB-ht2C
  refine ⟨⟨U,hu⟩,?_⟩
  change U *ᵥ ![a,b] = ![(t:ℂ),0]
  funext i
  fin_cases i <;> simp [U,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> field_simp [hc] <;>
    first | linear_combination hnormA+hnormB-ht2C | ring

open Matrix

theorem solution (n : ℕ) (e : Fin 2 ⊕ Fin n ≃ Fin (2+n)) (v : Fin (2+n) → ℂ) :
    ∃ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      let a := v (e (Sum.inl 0))
      let b := v (e (Sum.inl 1))
      let W := Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1)
      W ∈ Matrix.specialUnitaryGroup (Fin (2+n)) ℂ ∧
        (W *ᵥ v) (e (Sum.inl 0)) = (Real.sqrt (Complex.normSq a+Complex.normSq b) : ℂ) ∧
        (W *ᵥ v) (e (Sum.inl 1)) = 0 ∧
        ∀ j, (W *ᵥ v) (e (Sum.inr j)) = v (e (Sum.inr j)) := by
  let a := v (e (Sum.inl 0))
  let b := v (e (Sum.inl 1))
  obtain ⟨U,hU⟩ := two_coordinate_givens_rotation a b
  refine ⟨U,?_⟩
  dsimp only
  refine ⟨(twoLevelEmbedding e U).property,?_⟩
  have H (j : Fin 2 ⊕ Fin n) :
      ((Matrix.reindex e e (Matrix.fromBlocks U.val 0 0 1)) *ᵥ v) (e j) =
        Sum.elim (U.val *ᵥ (v ∘ e ∘ Sum.inl)) (v ∘ e ∘ Sum.inr) j := by
    let D : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℂ := Matrix.fromBlocks U.val 0 0 1
    change (Matrix.submatrix D e.symm e.symm *ᵥ v) (e j) = _
    rw [Matrix.submatrix_mulVec_equiv D v e.symm e.symm]
    change (Matrix.fromBlocks U.val 0 0 1 *ᵥ (v ∘ e)) (e.symm (e j)) = _
    simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply,Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec,Matrix.one_mulVec,zero_add,add_zero]
    rfl
  have hf : v ∘ e ∘ Sum.inl = ![a,b] := by ext i; fin_cases i <;> rfl
  simp only [H,hf,hU,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,Function.comp_apply]
  simp [a,b]
