-- Prove2me | solution 1 for DiamondRigidity.sumFin_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:43:18.98694+00:00
-- url     : https://prove2.me/submissions/ddf50b66-9e48-4d20-8102-c344cf08833c

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [sumFin]
    have h1 := h ⟨n, Nat.lt_succ_self n⟩
    have h2 := solution (n := n)
      (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (g := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega
