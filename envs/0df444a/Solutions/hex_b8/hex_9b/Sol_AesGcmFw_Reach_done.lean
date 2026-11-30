-- Prove2me | solution 1 for AesGcmFw.Reach.done
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:50:07.453867+00:00
-- url     : https://prove2.me/submissions/fbd2c2fd-0301-49de-9c78-5f0997353ba6

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section
-- module Solutions.AesGcmDebianKdec.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem Reach.done_oai {p : Program} {s : State} {Q : State → Prop} (h : Q s) : Reach p s Q :=
  ⟨s, Steps.refl s, h⟩

/-! ## Loops -/

end AesGcmFw
end

theorem solution : type_of% @AesGcmFw.Reach.done_oai := @AesGcmFw.Reach.done_oai
