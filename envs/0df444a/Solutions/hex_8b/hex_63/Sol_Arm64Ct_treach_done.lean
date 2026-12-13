-- Prove2me | solution 1 for Arm64Ct.treach_done
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:51:43.6499+00:00
-- url     : https://prove2.me/submissions/21a0ba98-0a69-4fc7-95c0-efbde58da05f

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Theorems.hex_a3.hex_f7.Thm_Arm64Ct_clean_nil
section
section
/-! # Part B of the Arm64Ct proof library: code in memory, lockstep execution. -/

namespace Arm64Ct.PartB

open Arm64 Arm64Ct

/-! ## 3. Code in memory -/

/-! ## 4. Lockstep execution -/

theorem treach_done {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (hs : ∀ b, St b (S b)) (h : Q S) : TReach prog St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), Arm64Ct.ctTraceEquiv_of_clean Arm64Ct.clean_nil, h⟩

end Arm64Ct.PartB

end
end

section
section
namespace Arm64Ct.DevB

theorem treach_done_dev : type_of% @Arm64Ct.PartB.treach_done := @Arm64Ct.PartB.treach_done

end Arm64Ct.DevB

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (hs : ∀ b, St b (S b)) (h : Q S) : TReach prog St S Q := by
  apply Arm64Ct.DevB.treach_done_dev <;> assumption

end
