-- Prove2me | solution 1 for Q794N.rd_d8_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:06.829844+00:00
-- url     : https://prove2.me/submissions/26c238d3-7a94-4dad-9d6a-36fa8842ca2e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l

section
-- module Solutions.Q809L.Q794N.Set512
/-!
# q794n: the 512-byte path's setup (`0x1009a44 .. 0x1009a98`)

The frame `sub sp, sp, #0xc0`, the state loads, the rows `A, B, C` stored at `sp`, the counters
`D 2 .. D 5`, the step `4`, `d8..d15` saved at `F`, and `x2 - 512`: `O5` at block 0.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem apartF {F : BitVec 64} (fs : F.toNat + 64 ≤ 2 ^ 64) (c d : Nat) (hc : c + 8 ≤ 64) (hd : d + 8 ≤ 64)
    (h : c + 8 ≤ d ∨ d + 8 ≤ c) : Apart (F + BitVec.ofNat 64 c) 8 (F + BitVec.ofNat 64 d) 8 := by
  intro t ht
  unfold Off
  rw [Cx.fadd_q809l, BitVec.toNat_sub, toNat_add_of_q809l F _ (by omega), toNat_add_of_q809l F _ (by omega)]
  rcases h with h | h
  · rw [show 2 ^ 64 - (F.toNat + d) + (F.toNat + (c + t)) = 2 ^ 64 - (d - (c + t)) by omega,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show 2 ^ 64 - (F.toNat + d) + (F.toNat + (c + t)) = 2 ^ 64 + (c + t - d) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Reading back the eight saved `d` registers. -/
theorem rd_d8_q809l_oai (m : Memory) {F : BitVec 64} (fs : F.toNat + 64 ≤ 2 ^ 64) (u : Nat → BitVec 64) (q : Nat)
    (hq : q < 8) :
    ((((((((m.write64 (F + BitVec.ofNat 64 0) (u 0)).write64 (F + BitVec.ofNat 64 0 + 8#64) (u 1)).write64
      (F + BitVec.ofNat 64 16) (u 2)).write64 (F + BitVec.ofNat 64 16 + 8#64) (u 3)).write64
      (F + BitVec.ofNat 64 32) (u 4)).write64 (F + BitVec.ofNat 64 32 + 8#64) (u 5)).write64
      (F + BitVec.ofNat 64 48) (u 6)).write64 (F + BitVec.ofNat 64 48 + 8#64) (u 7)).read64
      (F + BitVec.ofNat 64 (8 * q)) = u q := by
  simp only [Cx.fadd_q809l, Nat.reduceAdd]
  have A : ∀ c d, c + 8 ≤ 64 → d + 8 ≤ 64 → c + 8 ≤ d ∨ d + 8 ≤ c →
      Apart (F + BitVec.ofNat 64 c) 8 (F + BitVec.ofNat 64 d) 8 := fun c d => apartF fs c d
  obtain _|_|_|_|_|_|_|_|q := q
  · simp only [Nat.mul_zero]
    rw [read64_write64_apart_q809l _ _ _ _ (A 0 56 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 0 48 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 0 40 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 0 32 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 0 24 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 0 16 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 0 8 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_apart_q809l _ _ _ _ (A 8 56 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 8 48 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 8 40 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 8 32 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 8 24 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 8 16 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_apart_q809l _ _ _ _ (A 16 56 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 16 48 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 16 40 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 16 32 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 16 24 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_apart_q809l _ _ _ _ (A 24 56 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 24 48 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 24 40 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 24 32 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_apart_q809l _ _ _ _ (A 32 56 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 32 48 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 32 40 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_apart_q809l _ _ _ _ (A 40 56 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (A 40 48 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_apart_q809l _ _ _ _ (A 48 56 (by omega) (by omega) (by omega)), read64_write64_same_q809l]
  · rw [read64_write64_same_q809l]
  · omega


end Q794N
end

theorem solution : type_of% @Q794N.rd_d8_q809l_oai := @Q794N.rd_d8_q809l_oai
