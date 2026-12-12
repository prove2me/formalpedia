-- Prove2me | solution 1 for OV82.sumRange_bool_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:47:13.611371+00:00
-- url     : https://prove2.me/submissions/40f37c98-418b-455b-b2bf-52ec00535aea

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_3d.hex_de.Thm_OV82_sumRange_bool_bounds

open OV82

theorem solution (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) (hsum : sumRange g m = 0) :
    ∀ k, k ≤ m → g k = 0 := by
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; exact hsum
  | succ m ih =>
    simp only [sumRange] at hsum
    have ⟨hlo, _⟩ := sumRange_bool_bounds g m (fun k hk => hbool k (by omega))
    have hlast : g (m + 1) = 0 := by
      rcases hbool (m + 1) (Nat.le_refl _) with h | h <;> omega
    have hrest : sumRange g m = 0 := by omega
    intro k hk
    by_cases heq : k = m + 1
    · subst heq; exact hlast
    · exact ih (fun j hj => hbool j (by omega)) hrest k (by omega)
