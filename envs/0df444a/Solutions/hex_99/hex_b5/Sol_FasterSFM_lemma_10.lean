-- Prove2me | solution 1 for FasterSFM.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:21:31.197714+00:00
-- url     : https://prove2.me/submissions/96c5c4dd-089e-4091-9985-03628a806e44

import Mathlib
import Definitions.hex_c4.hex_f5.Def_FasterSFM_Barrier

open FasterSFM
open Classical Matrix

namespace P2M_99b5c98f

theorem part1 {n N : ℕ} (J : Matrix (Fin n) (Fin N) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (b : Fin n → ℝ) :
    b ⬝ᵥ ((J * (Jᵀ * H * J)⁻¹ * Jᵀ) *ᵥ b) ≤ b ⬝ᵥ (H⁻¹ *ᵥ b) := by
  have hHu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hHu
  have hHT : Hᵀ = H := by
    have := hH.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set v := H⁻¹ *ᵥ b with hvdef
  have hv : H *ᵥ v = b := by simp [v, Matrix.mulVec_mulVec, hHinv]
  have hsymm : ∀ x y : Fin n → ℝ, x ⬝ᵥ (H *ᵥ y) = (H *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHT]
  have hpsd : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
    intro x
    have := hH.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  have hRHS : b ⬝ᵥ (H⁻¹ *ᵥ b) = v ⬝ᵥ (H *ᵥ v) := by
    rw [hv, ← hvdef, dotProduct_comm]
  set K := Jᵀ * H * J with hKdef
  by_cases hK : IsUnit K.det
  · have hKinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv _ hK
    set g := Jᵀ *ᵥ b with hg
    set u := K⁻¹ *ᵥ g with hu
    set w := J *ᵥ u with hw
    have hKu : K *ᵥ u = g := by simp [u, Matrix.mulVec_mulVec, hKinv]
    have hLHS : b ⬝ᵥ ((J * K⁻¹ * Jᵀ) *ᵥ b) = b ⬝ᵥ w := by
      simp [w, u, g, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hbw : b ⬝ᵥ w = g ⬝ᵥ u := by
      rw [hw, Matrix.dotProduct_mulVec, hg, Matrix.mulVec_transpose]
    have hwHw : w ⬝ᵥ (H *ᵥ w) = b ⬝ᵥ w := by
      have h1 : w ⬝ᵥ (H *ᵥ w) = u ⬝ᵥ (K *ᵥ u) := by
        rw [hKdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Jᵀ,
          Matrix.vecMul_transpose]
      rw [h1, hKu, hbw, dotProduct_comm]
    have hnn := hpsd (w - v)
    have hexp : (w - v) ⬝ᵥ (H *ᵥ (w - v)) =
        w ⬝ᵥ (H *ᵥ w) - 2 * (b ⬝ᵥ w) + v ⬝ᵥ (H *ᵥ v) := by
      have e1 : w ⬝ᵥ (H *ᵥ v) = b ⬝ᵥ w := by rw [hv, dotProduct_comm]
      have e2 : v ⬝ᵥ (H *ᵥ w) = b ⬝ᵥ w := by rw [hsymm, hv]
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, e1, e2]
      ring
    rw [hLHS, hRHS]
    linarith
  · have hK0 : K⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hK
    rw [hK0, hRHS]
    simpa using hpsd v

theorem part2 {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] (A : Matrix M N ℝ)
    (e : M → ℝ) :
    (Aᵀ *ᵥ e) ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ e)) ≤ ∑ i, e i ^ 2 := by
  have hee : ∑ i, e i ^ 2 = e ⬝ᵥ e := by
    simp [dotProduct, sq]
  rw [hee]
  set G := Aᵀ * A with hGdef
  by_cases hG : IsUnit G.det
  · have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG
    set g := Aᵀ *ᵥ e with hg
    set u := G⁻¹ *ᵥ g with hu
    have hGu : G *ᵥ u = g := by simp [u, Matrix.mulVec_mulVec, hGinv]
    have hAu : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = g ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← hGdef,
        hGu]
    have heAu : e ⬝ᵥ (A *ᵥ u) = g ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, hg, Matrix.mulVec_transpose]
    have hnn : 0 ≤ (e - A *ᵥ u) ⬝ᵥ (e - A *ᵥ u) := by
      simpa using dotProduct_star_self_nonneg (e - A *ᵥ u)
    have hexp : (e - A *ᵥ u) ⬝ᵥ (e - A *ᵥ u) =
        e ⬝ᵥ e - 2 * (e ⬝ᵥ (A *ᵥ u)) + (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
      simp only [sub_dotProduct, dotProduct_sub]
      rw [dotProduct_comm (A *ᵥ u) e]
      ring
    linarith
  · have hG0 : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hG
    rw [hG0]
    simpa using dotProduct_star_self_nonneg e

end P2M_99b5c98f

theorem solution {n N : ℕ} (J : Matrix (Fin n) (Fin N) ℝ) (hJ : Jᵀ * J = 1) :
    (∀ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef → ∀ b ∈ colSpace J,
      b ⬝ᵥ ((J * (Jᵀ * H * J)⁻¹ * Jᵀ) *ᵥ b) ≤ b ⬝ᵥ (H⁻¹ *ᵥ b)) ∧
    (∀ (P : Body n) (x : Fin n → ℝ), P.Interior x →
      (P.Afl x * J)ᵀ * (P.Afl x * J) = Jᵀ * P.Hfl x * J ∧
      ∀ e : Row n P.k → ℝ,
        Real.sqrt (((P.Afl x * J)ᵀ *ᵥ e) ⬝ᵥ ((Jᵀ * P.Hfl x * J)⁻¹ *ᵥ ((P.Afl x * J)ᵀ *ᵥ e))) ≤
          Real.sqrt (∑ i, e i ^ 2)) := by
  refine ⟨fun H hH b _ => P2M_99b5c98f.part1 J H hH b, fun P x _ => ?_⟩
  have hAH : (P.Afl x)ᵀ * P.Afl x = P.Hfl x := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Body.Afl, Body.Hfl, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hid : (P.Afl x * J)ᵀ * (P.Afl x * J) = Jᵀ * P.Hfl x * J := by
    rw [Matrix.transpose_mul, ← hAH]
    simp only [Matrix.mul_assoc]
  refine ⟨hid, fun e => ?_⟩
  apply Real.sqrt_le_sqrt
  rw [← hid]
  exact P2M_99b5c98f.part2 _ e
