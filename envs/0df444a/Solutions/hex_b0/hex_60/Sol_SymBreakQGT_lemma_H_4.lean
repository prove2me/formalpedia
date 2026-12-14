-- Prove2me | solution 1 for SymBreakQGT.lemma_H_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:41:32.985588+00:00
-- url     : https://prove2.me/submissions/57a33e15-3baa-4183-904e-b77836a1d2a8

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Split a linear map onto its image, then extend the section to the ambient space. -/
private theorem innerInverse {h : Type*} [Fintype h] [DecidableEq h]
    (A : Matrix h h ℂ) : ∃ G : Matrix h h ℂ, A * G * A = A := by
  let f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L, hL⟩ := g.exists_extend
  refine ⟨Matrix.toLin'.symm L, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  have he : L (f x) = g (f.rangeRestrict x) := DFunLike.congr_fun hL (f.rangeRestrict x)
  change f (L (f x)) = f x
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))

/-- Construct the orthogonal projection onto the column space of D in the form D W. -/
private theorem projectionFactor {h k : Type*} [Fintype h] [DecidableEq h]
    [Fintype k] [DecidableEq k] (D : Matrix k h ℂ) :
    ∃ W : Matrix h k ℂ, D * W * D = D ∧ (1 - (D * W)ᴴ * (D * W)).PosSemidef := by
  obtain ⟨G, hG⟩ := innerInverse (Dᴴ * D)
  let W := G * Dᴴ
  have hs : D * W * D = D := by
    have h0 : D * (W * D - 1) = 0 := by
      apply (conjTranspose_mul_self_mul_eq_zero D _).mp
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
      simpa only [W, Matrix.mul_assoc] using hG
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at h0
  let P := D * W
  have hpp : P * Pᴴ = Pᴴ := by
    have he : P * D = D := hs
    change P * (D * (G * Dᴴ))ᴴ = (D * (G * Dᴴ))ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  have hp : Pᴴ = P := by
    have he := congrArg Matrix.conjTranspose hpp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hpp] at he
    exact he
  refine ⟨W, hs, ?_⟩
  change (1 - Pᴴ * P).PosSemidef
  have hi : P * P = P := by rwa [hp] at hpp
  have hp' := posSemidef_conjTranspose_mul_self (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at hp'
  rwa [hp, hi]

/-- Gram domination is preserved by right multiplication with the same matrix. -/
private theorem restrictGram {h k₁ k₂ l : Type*} [Fintype h] [Fintype k₁]
    [Fintype k₂] [Fintype l] {A : Matrix k₁ h ℂ} {B : Matrix k₂ h ℂ}
    (hAB : (Aᴴ * A - Bᴴ * B).PosSemidef) (T : Matrix h l ℂ) :
    ((A * T)ᴴ * (A * T) - (B * T)ᴴ * (B * T)).PosSemidef := by
  simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
    hAB.conjTranspose_mul_mul_same T

theorem solution {h k₁ k₂ : Type*} [Fintype h] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    (D₁ : Matrix k₁ h ℂ) (D₂ : Matrix k₂ h ℂ) :
    (∃ K : Matrix k₂ k₁ ℂ, (1 - Kᴴ * K).PosSemidef ∧ D₂ = K * D₁) ↔
      (D₁ᴴ * D₁ - D₂ᴴ * D₂).PosSemidef := by
  constructor
  · rintro ⟨K, hK, rfl⟩
    simpa only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc] using hK.conjTranspose_mul_mul_same D₁
  · intro hD
    classical
    obtain ⟨W, hs, hp⟩ := projectionFactor D₁
    -- The Gram bound forces D₂ to vanish on the kernel of D₁.
    let T := 1 - W * D₁
    have ht : D₁ * T = 0 := by
      rw [show T = 1 - W * D₁ from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hs, sub_self]
    have hz : D₂ * T = 0 := by
      apply conjTranspose_mul_self_eq_zero.mp
      apply le_antisymm _ (posSemidef_conjTranspose_mul_self _).nonneg
      have hb := restrictGram hD T
      rw [ht, Matrix.mul_zero] at hb
      exact hb
    refine ⟨D₂ * W, ?_, ?_⟩
    · exact le_trans (show (D₂ * W)ᴴ * (D₂ * W) ≤ (D₁ * W)ᴴ * (D₁ * W) from
        restrictGram hD W) hp
    · change D₂ * (1 - W * D₁) = 0 at hz
      rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hz
