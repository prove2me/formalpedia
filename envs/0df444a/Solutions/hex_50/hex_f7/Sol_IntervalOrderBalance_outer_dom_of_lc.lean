-- Prove2me | solution 1 for IntervalOrderBalance.outer_dom_of_lc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:21:36.439934+00:00
-- url     : https://prove2.me/submissions/cf65b2f8-c134-407b-ac6a-936fa71158ac

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (a : Nat → Nat) (N : Nat)
    (hpos : ∀ k, k < N → 0 < a k)
    (hlc : ∀ k, k + 2 < N → a k * a (k + 2) ≤ a (k + 1) * a (k + 1)) :
    ∀ d j : Nat, j + d < N → a 0 * a (j + d) ≤ a j * a d := by
  have hshift : ∀ r k : Nat, k + 1 + r < N → a k * a (k + 1 + r) ≤ a (k + 1) * a (k + r) := by
    intro r
    induction r with
    | zero =>
      intro k _
      simp [Nat.mul_comm]
    | succ r ihr =>
      intro k hlt
      have hprev := ihr k (by omega)
      have h1 : a k * a (k + 1 + r) * a (k + 1 + (r + 1)) ≤
          a (k + 1) * a (k + r) * a (k + 1 + (r + 1)) :=
        Nat.mul_le_mul_right _ hprev
      have hlc' : a (k + r) * a (k + 1 + (r + 1)) ≤ a (k + 1 + r) * a (k + 1 + r) := by
        have e1 : k + 1 + (r + 1) = (k + r) + 2 := by omega
        have e2 : k + 1 + r = (k + r) + 1 := by omega
        rw [e1, e2]
        exact hlc (k + r) (by omega)
      have h2 : a (k + 1) * (a (k + r) * a (k + 1 + (r + 1))) ≤
          a (k + 1) * (a (k + 1 + r) * a (k + 1 + r)) :=
        Nat.mul_le_mul_left _ hlc'
      have h3 : a k * a (k + 1 + (r + 1)) * a (k + 1 + r) ≤
          a (k + 1) * a (k + 1 + r) * a (k + 1 + r) := by
        have eqL : a k * a (k + 1 + (r + 1)) * a (k + 1 + r) =
            a k * a (k + 1 + r) * a (k + 1 + (r + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (a (k + 1 + (r + 1))) (a (k + 1 + r)), ← Nat.mul_assoc]
        have eqM : a (k + 1) * a (k + r) * a (k + 1 + (r + 1)) =
            a (k + 1) * (a (k + r) * a (k + 1 + (r + 1))) := Nat.mul_assoc _ _ _
        have eqR : a (k + 1) * (a (k + 1 + r) * a (k + 1 + r)) =
            a (k + 1) * a (k + 1 + r) * a (k + 1 + r) := (Nat.mul_assoc _ _ _).symm
        rw [eqL, ← eqR]
        exact Nat.le_trans h1 (eqM ▸ h2)
      have h4 : a k * a (k + 1 + (r + 1)) * a (k + 1 + r) ≤
          a (k + 1) * a (k + (r + 1)) * a (k + 1 + r) := by
        have e : k + 1 + r = k + (r + 1) := by omega
        rwa [← e]
      exact Nat.le_of_mul_le_mul_right h4 (hpos (k + 1 + r) (by omega))
  intro d
  induction d with
  | zero =>
    intro j _
    simp [Nat.mul_comm]
  | succ d ih =>
    intro j hlt
    have hdiag : a d * a (j + (d + 1)) ≤ a (d + 1) * a (j + d) := by
      have h := hshift j d (by omega)
      have e1 : d + 1 + j = j + (d + 1) := by omega
      have e2 : d + j = j + d := by omega
      rw [e1, e2] at h
      exact h
    have m1 : a 0 * a (j + d) * a (j + (d + 1)) ≤ a j * a d * a (j + (d + 1)) :=
      Nat.mul_le_mul_right _ (ih j (by omega))
    have m2 : a j * (a d * a (j + (d + 1))) ≤ a j * (a (d + 1) * a (j + d)) :=
      Nat.mul_le_mul_left _ hdiag
    have m3 : a 0 * a (j + (d + 1)) * a (j + d) ≤ a j * a (d + 1) * a (j + d) := by
      have eqL : a 0 * a (j + (d + 1)) * a (j + d) = a 0 * a (j + d) * a (j + (d + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (a (j + (d + 1))) (a (j + d)), ← Nat.mul_assoc]
      have eqM : a j * a d * a (j + (d + 1)) = a j * (a d * a (j + (d + 1))) := Nat.mul_assoc _ _ _
      have eqR : a j * (a (d + 1) * a (j + d)) = a j * a (d + 1) * a (j + d) := (Nat.mul_assoc _ _ _).symm
      rw [eqL, ← eqR]
      exact Nat.le_trans m1 (eqM ▸ m2)
    exact Nat.le_of_mul_le_mul_right m3 (hpos (j + d) (by omega))
