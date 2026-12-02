-- Prove2me | solution 1 for AesGcmPlain.D192.out_blk_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:01:41.083304+00:00
-- url     : https://prove2.me/submissions/647a9abc-b21d-49a5-b8f0-c6a6a12feac0

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000
import Theorems.hex_be.hex_86.Thm_AesGcmPlain_aesPre_gctr_pd

section
-- module Solutions.AesGcmDebianAllPlainD.Kdec.Base.Ctr
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

/-! ## Counter mode, block by block -/

theorem incN_zero (c : BitVec 128) : incN 0 c = c := by rw [incN]

theorem incN_succ' (k : Nat) (c : BitVec 128) : incN (k + 1) c = inc32 (incN k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (inc32 c)

theorem gctr_fold (E : BitVec 128 → List (BitVec 8)) (c : BitVec 128) (L : List (List (BitVec 8))) :
    ∀ (k : Nat) (acc : List (BitVec 8)),
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ xorBytes Xi (E acc.2), inc32 acc.2)) (acc, incN k c)).1 =
    acc ++ ((L.zipIdx k).flatMap fun p => xorBytes p.1 (E (incN p.2 c))) := by
  induction L with
  | nil => intro k acc; simp
  | cons a L ih =>
    intro k acc
    simp only [List.foldl_cons, ← incN_succ', List.zipIdx_cons, List.flatMap_cons]
    rw [ih (k + 1), List.append_assoc]

/-- `GCTR` block by block. -/
theorem gctr_eq_flatMap (key x : List (BitVec 8)) (icb : BitVec 128) :
    gctr key icb x =
      (chunks16 x).zipIdx.flatMap fun p => xorBytes p.1 (encrypt key (bytesOfBlock (incN p.2 icb))) := by
  have h := gctr_fold (fun b => encrypt key (bytesOfBlock b)) icb (chunks16 x) 0 []
  rw [incN_zero, List.nil_append] at h
  exact h

theorem incN_add (a b : Nat) (c : BitVec 128) : incN (a + b) c = incN b (incN a c) := by
  induction a generalizing c with
  | zero => simp [incN]
  | succ a ih => rw [Nat.succ_add]; exact ih (inc32 c)

theorem ctrFlat_append (E : BitVec 128 → List (BitVec 8)) (icb : BitVec 128)
    (A B : List (List (BitVec 8))) :
    ((A ++ B).zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) =
      (A.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) ++
      (B.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 (incN A.length icb)))) := by
  rw [List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add (l := B) (i := A.length), List.flatMap_map]
  congr 1
  funext p
  simp only [Prod.map, id_eq, incN_add]

/-- `GCTR` splits at a block boundary, the second part starting at the advanced counter. -/
theorem gctr_append (key a b : List (BitVec 8)) (icb : BitVec 128) (n : Nat) (ha : a.length = 16 * n) :
    gctr key icb (a ++ b) = gctr key icb a ++ gctr key (incN n icb) b := by
  have h := ctrFlat_append (fun c => encrypt key (bytesOfBlock c)) icb (chunks16 a) (chunks16 b)
  rw [chunks16_length a n ha, ← chunks16_append a b n ha] at h
  exact (gctr_eq_flatMap key (a ++ b) icb).trans (h.trans (by
    exact congrArg₂ (· ++ ·) (gctr_eq_flatMap key a icb).symm
      (gctr_eq_flatMap key b (incN n icb)).symm))

theorem gctr_block (key x : List (BitVec 8)) (icb : BitVec 128) (hx : x.length = 16) :
    gctr key icb x = xorBytes x (encrypt key (bytesOfBlock icb)) := by
  have h : chunks16 x = [x] := by
    unfold chunks16
    rw [show (x.length + 15) / 16 = 1 by omega]
    simp [List.take_of_length_le (Nat.le_of_eq hx)]
  rw [gctr_eq_flatMap, h]
  simp [incN]

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainD.Kdec.Base.Aes
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Fips197


/-! ## On byte lists -/


/-! ## The cipher -/

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

theorem encrypt_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem gctr_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8)) :
    ∀ (n : Nat) (c : BitVec 128), x.length = 16 * n → (Sp80038D.gctr key c x).length = x.length := by
  intro n
  induction n generalizing x with
  | zero =>
    intro c hx
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro c hx
    have h1 : (x.take 16).length = 16 := by rw [List.length_take]; omega
    have h2 : (x.drop 16).length = 16 * n := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop 16 x]
    rw [gctr_append key (x.take 16) (x.drop 16) c 1 (by omega), List.length_append,
      gctr_block key (x.take 16) c h1, ih (x.drop 16) _ h2, xorBytes, List.length_zipWith,
      encrypt_length h, h1, h2]
    omega

/-- The first `k` blocks of the output are the counter mode of the first `k` blocks of the input. -/
theorem gctr_take {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8))
    (c : BitVec 128) (n k : Nat) (hx : x.length = 16 * n) (hk : k ≤ n) :
    (Sp80038D.gctr key c x).take (16 * k) = Sp80038D.gctr key c (x.take (16 * k)) := by
  have h1 : (x.take (16 * k)).length = 16 * k := by rw [List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop (16 * k) x]
  rw [gctr_append key _ _ c k h1, List.take_left']
  rw [gctr_length h _ k c h1, h1]

/-- The rest of the output is the counter mode of the rest, from the advanced counter. -/
theorem gctr_drop {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8))
    (c : BitVec 128) (n k : Nat) (hx : x.length = 16 * n) (hk : k ≤ n) :
    (Sp80038D.gctr key c x).drop (16 * k) = Sp80038D.gctr key (incN k c) (x.drop (16 * k)) := by
  have h1 : (x.take (16 * k)).length = 16 * k := by rw [List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop (16 * k) x]
  rw [gctr_append key _ _ c k h1, List.drop_left']
  rw [gctr_length h _ k c h1, h1]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainD.PInv
/-! # The run's ghost data and memory invariant, shared by the plain kernels (enc and dec, any key)

`LG`: the ghost of one call (buffers, key, message, `H`, `Xi`, `ivec`, the `ivec` register `c0`,
the registers `r0` and `sp0` the loop keeps). `Layout g m0`: what is known of the memory `m0`
before the run. `MemAt g m0 m k`: `m` differs from `m0` only in the first `k` output blocks, which
hold the output. `LG.acc g enc j`: GHASH over the first `j` ciphertext blocks (the output `y` when
encrypting, the input `x` when decrypting). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem y_block (L : Layout g m0) (j : Nat) (hj : j < g.N) :
    (g.y.drop (16 * j)).take 16 =
      gctr g.key (incN j (blockOfBytes g.ivb)) ((g.x.drop (16 * j)).take 16) := by
  have h1 := AesGcmKdec.gctr_drop L.sched g.x (blockOfBytes g.ivb) g.N j L.xLen (by omega)
  have h2 := AesGcmKdec.gctr_take L.sched (g.x.drop (16 * j)) (incN j (blockOfBytes g.ivb))
    (g.N - j) 1 (by rw [List.length_drop, L.xLen]; omega) (by omega)
  rw [LG.y, h1, ← h2]

/-! ## Reads after the output stores of the interleaved loops -/

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Loop
/-! # The main loop of the dec-192 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (24120 = `+0x2c4`, or 24884 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The decrypted block `j`: `c` holding input block `j`. -/
theorem out_blk_pd_oai (L : Layout g m0) (h10 : g.nr = 12) (c : BitVec 128) (j : Nat) (hj : j < g.N)
    (hc : leBytes 16 c = xb g j) :
    leBytes 16 (c ^^^ aesPre 12 (Kv g m0) (ctrW g.c0 j) ^^^ Kv g m0 12) = (g.y.drop (16 * j)).take 16 := by
  have hl : KeyLenOk g.key.length := L.sched.1
  have hK := L.keys
  unfold LG.nr at h10 hK
  rw [h10] at hK
  have := aesPre_gctr_pd g.key hl (Kv g m0) (by rw [h10]; exact hK) c g.c0 j
  rw [h10] at this
  rw [this, hc, L.c0_iv, y_block L j hj, xb]

end

end AesGcmPlain.D192
end

theorem solution : type_of% @AesGcmPlain.D192.out_blk_pd_oai := @AesGcmPlain.D192.out_blk_pd_oai
