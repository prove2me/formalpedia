-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.slotCount_le_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:39:08.760854+00:00
-- url     : https://prove2.me/submissions/83476d87-e915-42b2-a86f-87939d849277

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution : ∀ (N : Nat) (s : Fin N → Bool), slotCount N s ≤ N
  | 0, _ => Nat.le_refl 0
  | n + 1, s => by
      simp only [slotCount]
      have ih := solution n (fun i => s i.castSucc)
      cases s ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega
