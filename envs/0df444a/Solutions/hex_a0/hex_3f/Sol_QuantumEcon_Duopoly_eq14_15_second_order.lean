-- Prove2me | solution 1 for QuantumEcon.Duopoly.eq14_15_second_order
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:56:03.785075+00:00
-- url     : https://prove2.me/submissions/6d587622-8292-4bea-be0d-2fca1bf4b5e5

import Definitions.hex_83.hex_d7.Def_QuantumEcon_Duopoly_Setting


open QuantumEcon.Duopoly

lemma quad_second_deriv (f : ℝ → ℝ) (A B C : ℝ) (hf : ∀ y, f y = A * y ^ 2 + B * y + C)
    (x : ℝ) : deriv (deriv f) x = 2 * A := by
  have h1 : deriv f = fun y => 2 * A * y + B := by
    funext y
    have hfe : f = fun y => A * y ^ 2 + B * y + C := funext hf
    subst hfe
    have : HasDerivAt (fun y => A * y ^ 2 + B * y + C) (A * (2 * y) + B) y := by
      have h : HasDerivAt (fun y => A * y ^ 2 + B * y + C) (A * (↑2 * y ^ (2 - 1)) + B * 1) y :=
        (((hasDerivAt_pow 2 y).const_mul A).add ((hasDerivAt_id' y).const_mul B)).add_const C
      exact h.congr_deriv (by norm_num)
    rw [this.deriv]; ring
  rw [h1]
  have : HasDerivAt (fun y => 2 * A * y + B) (2 * A) x := by
    have h := ((hasDerivAt_id x).const_mul (2 * A)).add_const B
    simpa using h
  exact this.deriv

lemma quad_of_three (f : ℝ → ℝ)
    (hf : ∀ y, f y = (f 1 + f (-1) - 2 * f 0) / 2 * y ^ 2 + (f 1 - f (-1)) / 2 * y + f 0) (x : ℝ) :
    deriv (deriv f) x = f 1 + f (-1) - 2 * f 0 := by
  rw [quad_second_deriv f _ _ _ hf x]; ring

theorem solution (P : Params) (hP : Standing P)
    (x₁ x₂ : ℝ) :
    deriv (deriv (fun y => profit₁ P y (qStar₁ P y x₂) (qStar₂ P y x₂))) x₁ =
      (8 - P.B₁ * (-4 + P.γ ^ 2) ^ 2) / (-4 + P.γ ^ 2) ^ 2 ∧
    deriv (deriv (fun y => profit₂ P y (qStar₁ P x₁ y) (qStar₂ P x₁ y))) x₂ =
      (8 - P.B₂ * (-4 + P.γ ^ 2) ^ 2) / (-4 + P.γ ^ 2) ^ 2 := by
  obtain ⟨hγ0, hγ1, -⟩ := hP
  have hD : (-4 + P.γ ^ 2) ≠ 0 := by nlinarith
  constructor
  · rw [quad_of_three]
    · simp only [profit₁, qStar₁, qStar₂]
      field_simp
      ring
    · intro y
      simp only [profit₁, qStar₁, qStar₂]
      field_simp
      ring
  · rw [quad_of_three]
    · simp only [profit₂, qStar₁, qStar₂]
      field_simp
      ring
    · intro y
      simp only [profit₂, qStar₁, qStar₂]
      field_simp
      ring
