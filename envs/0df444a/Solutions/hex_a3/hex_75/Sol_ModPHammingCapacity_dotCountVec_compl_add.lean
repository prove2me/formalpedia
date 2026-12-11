-- Prove2me | solution 1 for ModPHammingCapacity.dotCountVec_compl_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:18:47.525205+00:00
-- url     : https://prove2.me/submissions/df57f1c9-29bf-462c-9100-c4ffc3a40be5

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution : ∀ {n : Nat} (u x : Fin n → Bool),
    dotCountVec u (bitComplVec x) + dotCountVec u x = hamWeightVec u
  | 0, _, _ => rfl
  | n + 1, u, x => by
      have ih := solution (fun i : Fin n => u i.succ) (fun i : Fin n => x i.succ)
      have hb : ∀ a b : Bool,
          (if a && (!b) then (1 : Nat) else 0) + (if a && b then 1 else 0) = (if a then 1 else 0) := by
        intro a b; cases a <;> cases b <;> rfl
      have h0 := hb (u ⟨0, Nat.zero_lt_succ n⟩) (x ⟨0, Nat.zero_lt_succ n⟩)
      change ((if u ⟨0, Nat.zero_lt_succ n⟩ && (!x ⟨0, Nat.zero_lt_succ n⟩) then 1 else 0) +
              dotCountVec (fun i : Fin n => u i.succ) (bitComplVec (fun i : Fin n => x i.succ))) +
             ((if u ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
              dotCountVec (fun i : Fin n => u i.succ) (fun i : Fin n => x i.succ)) =
             (if u ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + hamWeightVec (fun i : Fin n => u i.succ)
      omega
