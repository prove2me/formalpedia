-- Prove2me | solution 1 for AesGcmDebianAll.Bs.sound_init_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:42.617008+00:00
-- url     : https://prove2.me/submissions/c52f3e2e-9b54-4619-8fea-a4c5860850fb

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

theorem sound_init_bs_oai (V0 : VF) (env : Nat → BitVec 128) (g : Nat → SReg)
    (hg : ∀ n i f, n < 32 → (g n).getD i none = some f → i < 128 ∧ (V0 n).getLsbD i = ev V0 env f) :
    Sound V0 env ((List.range 32).map g) V0 := by
  intro n i f h
  unfold gt at h
  by_cases hn : n < 32
  · have e : ((List.range 32).map g).getD n [] = g n := by
      rw [List.getD_eq_getElem?_getD]; simp [hn]
    rw [e] at h
    exact hg n i f hn h
  · have e : ((List.range 32).map g).getD n [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [e] at h; simp at h

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.sound_init_bs_oai := @AesGcmDebianAll.Bs.sound_init_bs_oai
