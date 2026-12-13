-- Prove2me | solution 1 for Q772.Poly.ex_bcond_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:48.591915+00:00
-- url     : https://prove2.me/submissions/5e7b4a2e-8918-4312-9104-3f5e07e10ced

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_bcond_q809l_oai (E : State) (V : Vw) (pc off tgt : BitVec 64) (c : CondCode) (h : Bool)
    (hc : ConditionHolds c V.ps = h) (ht : tgt = if h then pc + off else pc + 4#64) :
    execInstPure (.bCond c off) (mk E V pc) = mk E V tgt := by
  have hc' : ConditionHolds c (mk E V pc).pstate = h := hc
  cases h
  · simp only [execInstPure, hc', Bool.false_eq_true, if_false] at ht ⊢; rw [ht]; rfl
  · simp only [execInstPure, hc', if_true] at ht ⊢; rw [ht]; rfl

/-! ## Copies into the buffer -/

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.ex_bcond_q809l_oai := @Q772.Poly.ex_bcond_q809l_oai
