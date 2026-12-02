-- Prove2me | solution 1 for AesGcmDebianAll.Bs.varR_ok_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:36:05.617231+00:00
-- url     : https://prove2.me/submissions/5271d3a5-e9aa-4996-a354-dcb88cc2b283

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Theorems.hex_13.hex_4e.Thm_AesGcmDebianAll_Bs_ev_var_bs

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

theorem getD_mkR (f : Nat → Option Nat) (i : Nat) :
    (mkR f).getD i none = if i < 128 then f i else none := by
  unfold mkR
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-! ## Soundness -/

/-! ## Initial states -/

theorem varR_ok_bs_oai (V0 : VF) (env : Nat → BitVec 128) (n i f : Nat) (hn : n < 32)
    (h : (varR n).getD i none = some f) : i < 128 ∧ (V0 n).getLsbD i = ev V0 env f := by
  unfold varR at h; rw [getD_mkR] at h
  split at h
  · rename_i hi; simp only [Option.some.injEq] at h; subst h
    exact ⟨hi, (ev_var_bs V0 env n i hn hi).symm⟩
  · simp at h

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.varR_ok_bs_oai := @AesGcmDebianAll.Bs.varR_ok_bs_oai
