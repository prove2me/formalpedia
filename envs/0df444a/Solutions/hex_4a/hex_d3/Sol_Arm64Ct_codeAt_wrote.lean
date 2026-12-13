-- Prove2me | solution 1 for Arm64Ct.codeAt_wrote
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:51:12.906262+00:00
-- url     : https://prove2.me/submissions/3fdf18d3-c72f-43cf-9111-37f3c9d85059

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
section
section
/-! # Part B of the Arm64Ct proof library: code in memory, lockstep execution. -/

namespace Arm64Ct.PartB

open Arm64 Arm64Ct

/-! ## 3. Code in memory -/

theorem codeAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {base : BitVec 64}
    {code : Nat → BitVec 8} {len : Nat} (hc : CodeAt m base code len) (hw : Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : CodeAt m' base code len := by
  intro i hi
  have h := hc i hi
  have na : ¬ A (base + BitVec.ofNat 64 i) := by
    intro ha
    have := (hA _ ha).1
    rw [h.1] at this
    exact absurd this (by decide)
  rw [hw.perm, hw.rd _ na]
  exact h

/-! ## 4. Lockstep execution -/

end Arm64Ct.PartB

end
end

section
section
namespace Arm64Ct.DevB

theorem codeAt_wrote_dev : type_of% @Arm64Ct.PartB.codeAt_wrote := @Arm64Ct.PartB.codeAt_wrote

end Arm64Ct.DevB

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {A : BitVec 64 → Prop} {m m' : Memory} {base : BitVec 64}
    {code : Nat → BitVec 8} {len : Nat} (hc : CodeAt m base code len) (hw : Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : CodeAt m' base code len := by
  apply Arm64Ct.DevB.codeAt_wrote_dev <;> assumption

end
