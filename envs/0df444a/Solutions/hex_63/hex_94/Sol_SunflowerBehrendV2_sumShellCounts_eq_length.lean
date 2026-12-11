-- Prove2me | solution 1 for SunflowerBehrendV2.sumShellCounts_eq_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:00:55.090431+00:00
-- url     : https://prove2.me/submissions/3e02813b-2452-4ed2-bc38-c49e1ba38ab5

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α : Type} (shell : α → Nat) (xs : List α) (K : Nat)
    (hbound : ∀ x ∈ xs, shell x ≤ K) :
    sumShellCounts shell xs K = xs.length := by
  have gen : ∀ K : Nat, sumShellCounts shell xs K = (xs.filter (fun x => decide (shell x ≤ K))).length := by
    intro K
    induction K with
    | zero =>
      simp only [sumShellCounts, shellCount]
      congr 1
      apply List.filter_congr
      intro x _
      simp
    | succ K ih =>
      simp only [sumShellCounts, shellCount] at ih ⊢
      rw [ih]
      have aux : ∀ l : List α, (l.filter (fun x => decide (shell x ≤ K + 1))).length
          = (l.filter (fun x => decide (shell x ≤ K))).length
            + (l.filter (fun x => decide (shell x = K + 1))).length := by
        intro l
        induction l with
        | nil => simp
        | cons y ys ihy =>
          by_cases h1 : shell y ≤ K
          · have h2 : shell y ≠ K + 1 := by omega
            have h3 : shell y ≤ K + 1 := by omega
            simp [List.filter_cons, h1, h2, h3] at ihy ⊢
            omega
          · by_cases h2 : shell y = K + 1
            · have h3 : shell y ≤ K + 1 := by omega
              simp [List.filter_cons, h1, h2, h3] at ihy ⊢
              omega
            · have h3 : ¬ shell y ≤ K + 1 := by omega
              simp [List.filter_cons, h1, h2, h3] at ihy ⊢
              omega
      exact (aux xs).symm
  rw [gen K]
  rw [List.filter_eq_self.mpr]
  intro x hx
  simpa using hbound x hx
