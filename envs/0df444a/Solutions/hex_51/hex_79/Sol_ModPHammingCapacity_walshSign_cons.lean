-- Prove2me | solution 1 for ModPHammingCapacity.walshSign_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:17:17.421396+00:00
-- url     : https://prove2.me/submissions/e53d417f-5c6b-4ed9-9376-1aed00201cff

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution {n : Nat} (u : Fin (n + 1) → Bool) (b : Bool) (tail : Fin n → Bool) :
    walshSign u (finCons b tail) =
    (if u ⟨0, Nat.zero_lt_succ n⟩ && b then (-1 : Int) else 1) *
    walshSign (fun i => u i.succ) tail := by
  have hbit : ∀ (a c : Bool) (m : Nat),
      (if ((if a && c then 1 else 0) + m) % 2 = 0 then (1 : Int) else -1) =
      (if a && c then (-1 : Int) else 1) * (if m % 2 = 0 then 1 else -1) := by
    intro a c m
    cases a <;> cases c <;> by_cases hm : m % 2 = 0
    · simp [hm]
    · simp [hm]
    · simp [hm]
    · simp [hm]
    · simp [hm]
    · simp [hm]
    · have h1 : (1 + m) % 2 ≠ 0 := by omega
      simp [hm, h1]
    · have h1 : (1 + m) % 2 = 0 := by omega
      simp [hm, h1]
  exact hbit (u ⟨0, Nat.zero_lt_succ n⟩) b (dotCountVec (fun i => u i.succ) tail)
