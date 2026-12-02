-- Prove2me | solution 1 for AesGcmDebianAll.Bs.sound_get_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:41.458292+00:00
-- url     : https://prove2.me/submissions/fcfabd29-7bb4-4029-bd8c-e1e3bce1221a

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

/-! ## The symbolic operations -/

/-! ## Soundness -/

/-! ## Initial states -/

/-- Reading a result off a computed check. -/
theorem sound_get_bs_oai (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (n i f : Nat) (h : gt S n i = some f) : (V n).getLsbD i = ev V0 env f := (hS n i f h).2

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.sound_get_bs_oai := @AesGcmDebianAll.Bs.sound_get_bs_oai
