-- Prove2me | solution 1 for ChiralCurvatureRectification.mittag_leffler_zero_derivative_all_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:24:10.145479+00:00
-- url     : https://prove2.me/submissions/7eae9506-b196-46a1-adf8-eb63100934de

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem hP0 : ∀ n : Nat, hPoly 0 (n+1) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [hPoly]
    | 1 => simp [hPoly]
    | m+2 =>
      have := ih m (by omega)
      simp [hPoly, this]

theorem solution :
    ∀ k : Nat, hPoly 0 (2 * k + 1) = 0 ∧
               hDeriv0 (2 * k) = 0 ∧
               hDeriv0 (2 * k + 1) = (fact (2 * k) : Int) ∧
               fact (2 * k) > 0 := by
  intro k
  have fpos : ∀ n, fact n > 0 := by
    intro n; induction n with
    | zero => simp [fact]
    | succ n ih => simp [fact]; omega
  induction k with
  | zero => simp [hPoly, hDeriv0, fact]
  | succ k ih =>
    obtain ⟨_, h2, h3, _⟩ := ih
    refine ⟨hP0 _, ?_, ?_, fpos _⟩
    · have : 2 * (k+1) = 2*k + 2 := by ring
      rw [this]; simp only [hDeriv0]; rw [h2]
      have := hP0 (2*k); simp [this]
    · have : 2 * (k+1) + 1 = (2*k+1) + 2 := by ring
      rw [this]; simp only [hDeriv0]; rw [h3]
      have h := hP0 (2*k+1)
      rw [h]
      have e : 2 * (k+1) = (2*k+1)+1 := by ring
      rw [e]
      show _ = ((((2*k+1)+1) * fact (2*k+1) : Nat) : Int)
      have e3 : fact (2*k+1) = (2*k+1) * fact (2*k) := rfl
      rw [e3]; push_cast; ring
