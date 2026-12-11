-- Prove2me | solution 1 for SpectralRankLambda2.p4_six_amgm_bound_all_w
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:13:36.181236+00:00
-- url     : https://prove2.me/submissions/b8a7e2c8-9d58-4a68-b760-8ad43fdf510b

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35
import Theorems.hex_fa.hex_f3.Thm_SpectralRankLambda2_four_mul_le_sq_add

open SpectralRankLambda2

theorem solution
    (w0 w1 w2 w3 L : Nat)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
    (hu : L * L ≤ w0 * w1)
    (hv : L * L ≤ w2 * w3)
    (hEq : (w0 * w1 - L * L) * (w2 * w3 - L * L) = L * L * w1 * w2) :
    6 * L ≤ w0 + w1 + w2 + w3 := by
  let u := w0 * w1 - L * L
  let v := w2 * w3 - L * L
  have hUV : 2 * L * w1 * w2 ≤ w2 * u + w1 * v := by
    have hSq : (2 * L * w1 * w2) * (2 * L * w1 * w2) ≤ (w2 * u + w1 * v) * (w2 * u + w1 * v) := by
      have h4 : (2 * L * w1 * w2) * (2 * L * w1 * w2) = 4 * ((w2 * u) * (w1 * v)) := by
        have h22 : 2 * 2 = 4 := rfl
        calc
          (2 * L * w1 * w2) * (2 * L * w1 * w2)
              = (2 * 2) * (w1 * w2 * (L * L * w1 * w2)) := by ac_rfl
          _ = 4 * (w1 * w2 * (u * v)) := by rw [h22, ← hEq]
          _ = 4 * ((w2 * u) * (w1 * v)) := by ac_rfl
      rw [h4]
      exact four_mul_le_sq_add (w2 * u) (w1 * v)
    cases Nat.decLe (2 * L * w1 * w2) (w2 * u + w1 * v) with
    | isTrue h => exact h
    | isFalse h =>
      have hlt : w2 * u + w1 * v < 2 * L * w1 * w2 := by omega
      have hlt2 : (w2 * u + w1 * v) * (w2 * u + w1 * v) < (2 * L * w1 * w2) * (2 * L * w1 * w2) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
  -- Step 2: 2 * w1 * L <= w1*w1 + L*L and 2 * w2 * L <= w2*w2 + L*L
  have hAM : ∀ a b : Nat, 2 * (a * b) ≤ a * a + b * b := by
    intro a b
    have h4 := four_mul_le_sq_add a b
    have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      simp only [Nat.add_mul, Nat.mul_add]
      have : b * a = a * b := Nat.mul_comm b a
      rw [this]; omega
    omega
  have h1L : 2 * (w1 * L) ≤ w1 * w1 + L * L := hAM w1 L
  have h2L : 2 * (w2 * L) ≤ w2 * w2 + L * L := hAM w2 L
  -- Multiply by w2 and w1 respectively and sum with hUV!
  have hM1 : 2 * L * w1 * w2 ≤ w2 * (w1 * w1) + w2 * (L * L) := by
    have hL : 2 * L * w1 * w2 = w2 * (2 * (w1 * L)) := by ac_rfl
    rw [hL, ← Nat.mul_add]
    exact Nat.mul_le_mul_left w2 h1L
  have hM2 : 2 * L * w1 * w2 ≤ w1 * (w2 * w2) + w1 * (L * L) := by
    have hL : 2 * L * w1 * w2 = w1 * (2 * (w2 * L)) := by ac_rfl
    rw [hL, ← Nat.mul_add]
    exact Nat.mul_le_mul_left w1 h2L
  have hSum : w1 * w2 * (6 * L) ≤ w1 * w2 * (w0 + w1 + w2 + w3) := by
    have hw0 : w2 * u + w2 * (L * L) = w1 * w2 * w0 := by
      have : u + L * L = w0 * w1 := by omega
      calc
        w2 * u + w2 * (L * L) = w2 * (u + L * L) := (Nat.mul_add _ _ _).symm
        _ = w2 * (w0 * w1) := by rw [this]
        _ = w1 * w2 * w0 := by ac_rfl
    have hw3 : w1 * v + w1 * (L * L) = w1 * w2 * w3 := by
      have : v + L * L = w2 * w3 := by omega
      calc
        w1 * v + w1 * (L * L) = w1 * (v + L * L) := (Nat.mul_add _ _ _).symm
        _ = w1 * (w2 * w3) := by rw [this]
        _ = w1 * w2 * w3 := by ac_rfl
    have hLHS : w1 * w2 * (6 * L) = 2 * L * w1 * w2 + 2 * L * w1 * w2 + 2 * L * w1 * w2 := by
      have h6 : 6 * L = 2 * L + 2 * L + 2 * L := by omega
      rw [h6, Nat.mul_add, Nat.mul_add]
      have t : w1 * w2 * (2 * L) = 2 * L * w1 * w2 := by ac_rfl
      rw [t]
    have hRHS : w1 * w2 * (w0 + w1 + w2 + w3) =
        w1 * w2 * w0 + w2 * (w1 * w1) + w1 * (w2 * w2) + w1 * w2 * w3 := by
      simp only [Nat.mul_add]
      have t1 : w1 * w2 * w1 = w2 * (w1 * w1) := by ac_rfl
      have t2 : w1 * w2 * w2 = w1 * (w2 * w2) := by ac_rfl
      rw [t1, t2]
    rw [hLHS, hRHS, ← hw0, ← hw3]
    omega
  exact Nat.le_of_mul_le_mul_left hSum (Nat.mul_pos hw1 hw2)
