-- Prove2me | solution 1 for ConvexBodyAffineGeometry.choose_base_laws
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:47:01.484915+00:00
-- url     : https://prove2.me/submissions/5912a950-f31b-4b1a-a1d0-87664bca9985

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution :
    (∀ n, choose n 0 = 1) ∧
    (∀ n, choose n n = 1) ∧
    (∀ n k, n < k → choose n k = 0) := by
  have h0 : ∀ n, choose n 0 = 1 := by
    intro n; cases n <;> rfl
  have hgt : ∀ n k, n < k → choose n k = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' => rfl
    | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        simp only [choose]
        rw [ih k' (by omega), ih (k' + 1) (by omega)]
  have hdiag : ∀ n, choose n n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [choose]
      rw [ih, hgt n (n + 1) (by omega)]
  exact ⟨h0, hdiag, hgt⟩
