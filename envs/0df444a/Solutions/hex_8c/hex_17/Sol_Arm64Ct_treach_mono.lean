-- Prove2me | solution 1 for Arm64Ct.treach_mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:52:13.407702+00:00
-- url     : https://prove2.me/submissions/08c01337-4449-4999-85a7-b0bbd78f63e2

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
section
section
/-! # Part B of the Arm64Ct proof library: code in memory, lockstep execution. -/

namespace Arm64Ct.PartB

open Arm64 Arm64Ct

/-! ## 3. Code in memory -/

/-! ## 4. Lockstep execution -/

theorem treach_mono {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q Q' : (Bool → State) → Prop} (h : TReach prog St S Q) (hq : ∀ S', Q S' → Q' S') :
    TReach prog St S Q' := by
  obtain ⟨tr, S', hr, he, hq'⟩ := h
  exact ⟨tr, S', hr, he, hq _ hq'⟩

end Arm64Ct.PartB

end
end

section
section
namespace Arm64Ct.DevB

theorem treach_mono_dev : type_of% @Arm64Ct.PartB.treach_mono := @Arm64Ct.PartB.treach_mono

end Arm64Ct.DevB

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q Q' : (Bool → State) → Prop} (h : TReach prog St S Q) (hq : ∀ S', Q S' → Q' S') :
    TReach prog St S Q' := by
  apply Arm64Ct.DevB.treach_mono_dev <;> assumption

end
