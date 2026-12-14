-- Prove2me | solution 1 for CompNonlocal.lemma_1_rank_one_effects
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:33:15.146688+00:00
-- url     : https://prove2.me/submissions/b81c8695-d7a6-41fc-996e-37526c344c8b

import Mathlib
import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity

set_option autoImplicit false

open scoped Matrix
open QAlgorithms.Complexity

theorem w14_CompNonlocal_lemma_1_rank_one_effects_rank0 {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A.rank = 0) : A = 0 := by
  unfold Matrix.rank at h
  have h1 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  have h2 : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp h1
  ext i j
  have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
  simpa using this

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (nW : ℕ)
    (U : Matrix (ι × Bits nW) (ι × Bits nW) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ι × Bits nW) ℂ) :
    let E : ι × Bits nW → Matrix ι ι ℂ := fun a =>
      Matrix.of fun i j => star (U a (i, fun _ => false)) * U a (j, fun _ => false)
    (∑ a, E a = 1) ∧
      ∀ a, E a ≠ 0 →
        (E a).rank = 1 ∧
          ∃ P : Matrix ι ι ℂ, P * P = P ∧ Pᴴ = P ∧ P.rank = 1 ∧ E a = (E a).trace • P := by
  intro E
  constructor
  · ext i j
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    have h2 := congrFun (congrFun h (i, fun _ => false)) (j, fun _ => false)
    simp only [Matrix.mul_apply, Matrix.star_apply] at h2
    rw [Matrix.sum_apply]
    simp only [E, Matrix.of_apply]
    rw [h2]
    simp [Matrix.one_apply]
  · intro a ha
    set v : ι → ℂ := fun j => U a (j, fun _ => false) with hv
    have hE : E a = Matrix.vecMulVec (star v) v := by
      ext i j; simp [E, Matrix.vecMulVec_apply, hv]
    have hle : ∀ c : ℂ, (c • E a).rank ≤ 1 := by
      intro c
      have : c • E a = Matrix.vecMulVec (c • star v) v := by
        rw [hE]; ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
      rw [this]; exact Matrix.rank_vecMulVec_le _ _
    have hrk : ∀ c : ℂ, c ≠ 0 → (c • E a).rank = 1 := by
      intro c hc
      refine le_antisymm (hle c) ?_
      rcases Nat.eq_zero_or_pos (c • E a).rank with h | h
      · exfalso; apply ha
        have := w14_CompNonlocal_lemma_1_rank_one_effects_rank0 _ h
        exact (smul_eq_zero.mp this).resolve_left hc
      · exact h
    have hr : (E a).rank = 1 := by simpa using hrk 1 one_ne_zero
    refine ⟨hr, ?_⟩
    set s : ℂ := (E a).trace with hs
    have hs' : s = ∑ i, star (v i) * v i := by
      simp [hs, E, Matrix.trace, hv]
    have hsreal : star s = s := by
      rw [hs']; simp [mul_comm]
    have hEE : E a * E a = s • E a := by
      ext i j
      simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hs', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hv]; ring
    have hs0 : s ≠ 0 := by
      intro h0
      apply ha
      have : ∀ i, v i = 0 := by
        have h1 : ∑ i, ((‖v i‖^2 : ℝ) : ℂ) = 0 := by
          rw [← h0, hs']; congr 1; ext i
          rw [Complex.ofReal_pow, ← Complex.conj_mul']; rfl
        have h2 : ∑ i, ‖v i‖^2 = 0 := by exact_mod_cast h1
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h2 i (Finset.mem_univ _)
        simpa using this
      rw [hE]; ext i j; simp [Matrix.vecMulVec_apply, this]
    refine ⟨s⁻¹ • E a, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, hEE, smul_smul, smul_smul]
      congr 1; field_simp
    · rw [Matrix.conjTranspose_smul]
      have : (E a)ᴴ = E a := by
        ext i j; simp [E, Matrix.conjTranspose_apply, mul_comm]
      rw [this, star_inv₀, hsreal]
    · exact hrk _ (inv_ne_zero hs0)
    · rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
