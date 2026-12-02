-- Prove2me | solution 1 for AesGcmDebianAll.Bs.ev_xor_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:39.664186+00:00
-- url     : https://prove2.me/submissions/44c251ac-3e58-46d1-b0dc-a48e479bf119

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathLin
/-! # A symbolic GF(2)-linear evaluator for the vector segments

Each register bit is tracked as an optional linear form: a `Nat` whose set bits name the
variables XORed together (variable `128 n + i` is bit `i` of the input register `n`, variable
`4096 + 128 j + i` is bit `i` of the environment entry `j`, variable `CI` is the constant `1`).
`none` means "unknown".  `symRun` is computed by the kernel; `symRun_sound` relates it to
`runOps`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem evalF_xor (σ : Nat → Bool) (N a b : Nat) :
    evalF σ N (a ^^^ b) = (evalF σ N a ^^ evalF σ N b) := by
  induction N with
  | zero => simp [evalF]
  | succ N ih =>
    simp only [evalF, ih, Nat.testBit_xor]
    cases evalF σ N a <;> cases evalF σ N b <;> cases a.testBit N <;> cases b.testBit N <;>
      cases σ N <;> rfl

/-! ## The symbolic operations -/

/-! ## Soundness -/

/-! ## Initial states -/

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathGlue
/-! # Small facts used to read the symbolic checks back -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem ev_xor_bs_oai (V0 : VF) (env : Nat → BitVec 128) (a b : Nat) :
    ev V0 env (a ^^^ b) = (ev V0 env a ^^ ev V0 env b) := by
  simp only [ev, evalF_xor]

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.ev_xor_bs_oai := @AesGcmDebianAll.Bs.ev_xor_bs_oai
