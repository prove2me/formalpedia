-- Prove2me | solution 1 for OneStepProx.scaledProx_firmlyNonexpansive
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:31:11.252908+00:00
-- url     : https://prove2.me/submissions/072fa5d7-33c0-4f86-b720-5439c0091156

import Mathlib
import Definitions.hex_97.hex_19.Def_OneStepProx_scaledSqNorm
import Definitions.hex_6f.hex_6c.Def_OneStepProx_IsProperConvex
import Definitions.hex_a0.hex_62.Def_OneStepProx_scaledProx

open scoped RealInnerProductSpace

open OneStepProx in
/-- First-order optimality at a scaled-prox point, from minimality along `p + t(w - p)`. -/
lemma OneStepProx_scaledProx_optimality {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsProperConvex D h) {θ p w : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ scaledProx C D h θ) (hw : w ∈ D) :
    0 ≤ h w - h p + ⟪w - p, Matrix.toEuclideanLin C (p - θ)⟫ := by
  set A := Matrix.toEuclideanLin C
  have hpos : A.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hC.posSemidef
  have hsym : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫ := fun x y => (hpos.1 x y).symm
  obtain ⟨hpD, hmin⟩ := hp
  set a := h w - h p + ⟪w - p, A (p - θ)⟫
  set b := ⟪w - p, A (w - p)⟫
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t / 2 * b := by
    intro t ht0 ht1
    have hmem : p + t • (w - p) ∈ D := by
      have := hh.2.1 hpD hw (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv : h (p + t • (w - p)) ≤ (1 - t) * h p + t * h w := by
      have := hh.2.2 hpD hw (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      have e : (1 - t) • p + t • w = p + t • (w - p) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [e] at this; simpa [smul_eq_mul] using this
    have hm := hmin _ hmem
    have hexp : scaledSqNorm C (p + t • (w - p) - θ)
        = scaledSqNorm C (p - θ) + 2 * t * ⟪w - p, A (p - θ)⟫ + t ^ 2 * b := by
      unfold scaledSqNorm
      have e : p + t • (w - p) - θ = (p - θ) + t • (w - p) := by abel
      rw [e, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hsym (w - p) (p - θ), real_inner_comm (A (w - p)) (p - θ)]
      simp only [conj_trivial, b]; ring
    rw [hexp] at hm
    have h2 : 0 ≤ t * (a + t / 2 * b) := by simp only [a]; nlinarith
    exact (mul_nonneg_iff_of_pos_left ht0).mp h2
  by_contra hneg
  push Not at hneg
  have hb : 0 ≤ b := by simpa [b, real_inner_comm] using hpos.2 (w - p)
  set t := min 1 (-a / (b + 1)) with htdef
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : t * (b + 1) ≤ -a := by
    have := min_le_right 1 (-a / (b + 1))
    rw [← htdef] at this
    calc t * (b + 1) ≤ -a / (b + 1) * (b + 1) := by gcongr
      _ = -a := div_mul_cancel₀ _ (by linarith)
  have := key t ht0 ht1
  nlinarith

open OneStepProx in
theorem solution {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsProperConvex D h) {θ₁ θ₂ p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ scaledProx C D h θ₁) (hp₂ : p₂ ∈ scaledProx C D h θ₂) :
    0 ≤ ⟪p₁ - p₂, Matrix.toEuclideanLin C ((θ₁ - p₁) - (θ₂ - p₂))⟫ ∧
      scaledSqNorm C (p₁ - p₂) ≤ scaledSqNorm C (θ₁ - θ₂) := by
  set A := Matrix.toEuclideanLin C
  have hpos : A.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hC.posSemidef
  have hsym : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫ := fun x y => (hpos.1 x y).symm
  have o1 := OneStepProx_scaledProx_optimality hC hh hp₁ hp₂.1
  have o2 := OneStepProx_scaledProx_optimality hC hh hp₂ hp₁.1
  have first : 0 ≤ ⟪p₁ - p₂, A ((θ₁ - p₁) - (θ₂ - p₂))⟫ := by
    have e1 : ⟪p₂ - p₁, A (p₁ - θ₁)⟫ = ⟪p₁ - p₂, A (θ₁ - p₁)⟫ := by
      rw [← neg_sub p₁ p₂, ← neg_sub θ₁ p₁, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [map_sub, inner_sub_right, ← e1]
    have e2 : ⟪p₁ - p₂, A (p₂ - θ₂)⟫ = -⟪p₁ - p₂, A (θ₂ - p₂)⟫ := by
      rw [← neg_sub θ₂ p₂, map_neg, inner_neg_right]
    linarith
  refine ⟨first, ?_⟩
  set u := p₁ - p₂
  set v := θ₁ - θ₂
  have hvu : (θ₁ - p₁) - (θ₂ - p₂) = v - u := by simp only [u, v]; abel
  rw [hvu] at first
  have hq : 0 ≤ ⟪v - u, A (v - u)⟫ := by
    simpa [real_inner_comm] using hpos.2 (v - u)
  unfold scaledSqNorm
  have ev : v = u + (v - u) := by abel
  have : ⟪v, A v⟫ = ⟪u, A u⟫ + 2 * ⟪u, A (v - u)⟫ + ⟪v - u, A (v - u)⟫ := by
    conv_lhs => rw [ev]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym (v - u) u,
      real_inner_comm (A (v - u)) u]
    ring
  change ⟪u, A u⟫ ≤ ⟪v, A v⟫
  linarith
