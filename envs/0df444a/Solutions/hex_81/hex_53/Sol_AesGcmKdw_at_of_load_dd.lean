-- Prove2me | solution 1 for AesGcmKdw.at_of_load_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:12:54.42869+00:00
-- url     : https://prove2.me/submissions/a7e1ac1e-73ed-4772-b6a0-0f05b908c595

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000
import Theorems.hex_02.hex_8f.Thm_AesGcmAllFw_add_add_ofNat_dd
import Theorems.hex_07.hex_3d.Thm_AesGcmKdw_aes10_gctr_dd

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Base.Ctr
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
-- module Solutions.AesGcmDebianAllKdecC.Base.Aes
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
-- module Solutions.AesGcmDebianAllKdecC.Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKdw.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKdw

namespace T

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmAllFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmAllFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmAllFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat_dd,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat_dd]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes10` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

theorem add4s_oneTop (v : BitVec 128) : add4s v oneTop = AesGcmKdec.addTop 1#32 v := by
  have h : ∀ a b : BitVec 128, add4s a b =
      (a.extractLsb' 96 32 + b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 + b.extractLsb' 64 32) ++
      (a.extractLsb' 32 32 + b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 + b.extractLsb' 0 32) := by
    intro a b
    have r : add4s a b = 0#128 |||
        ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
        ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
        ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
        ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
      simp [add4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        List.range']
    have lane : ∀ (x : BitVec 128) (s : Nat),
        ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
      intro x s
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
    have add : ∀ x y : BitVec 32,
        (x.setWidth 128 + y.setWidth 128) &&& 4294967295#128 = (x + y).setWidth 128 := by
      intro x y
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have := x.isLt; have := y.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
      omega
    rw [r]
    simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, lane, add]
    generalize a.extractLsb' 0 32 + b.extractLsb' 0 32 = w0
    generalize a.extractLsb' 32 32 + b.extractLsb' 32 32 = w1
    generalize a.extractLsb' 64 32 + b.extractLsb' 64 32 = w2
    generalize a.extractLsb' 96 32 + b.extractLsb' 96 32 = w3
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_zero]
    interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]
  rw [h]
  have e : oneTop.extractLsb' 96 32 = 1#32 ∧ oneTop.extractLsb' 64 32 = 0#32 ∧
      oneTop.extractLsb' 32 32 = 0#32 ∧ oneTop.extractLsb' 0 32 = 0#32 := by decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [BitVec.add_zero, AesGcmKdec.addTop]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem addTop_addTop (a b : BitVec 32) (w : BitVec 128) :
    AesGcmKdec.addTop b (AesGcmKdec.addTop a w) = AesGcmKdec.addTop (a + b) w := by
  have h1 : (AesGcmKdec.addTop a w).extractLsb' 96 32 = w.extractLsb' 96 32 + a := by
    unfold AesGcmKdec.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (AesGcmKdec.addTop a w).extractLsb' 0 96 = w.extractLsb' 0 96 := by
    unfold AesGcmKdec.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = _
  rw [h1, h2, BitVec.add_assoc]; rfl

theorem add4s_rawCtr (c0 : BitVec 128) (j : Nat) :
    add4s (rawCtr c0 j) oneTop = rawCtr c0 (j + 1) := by
  rw [add4s_oneTop, rawCtr, addTop_addTop, rawCtr, BitVec.ofNat_add]

theorem ctrN_raw (s : State) (c0 : BitVec 128) (k : Nat) (h30 : s.vregs.regs 30#5 = rawCtr c0 k)
    (h31 : s.vregs.regs 31#5 = oneTop) : ∀ n, ctrN s n = rawCtr c0 (k + n)
  | 0 => h30
  | n + 1 => by
    show add4s (ctrN s n) (s.vregs.regs 31#5) = _
    rw [ctrN_raw s c0 k h30 h31 n, h31, add4s_rawCtr, Nat.add_assoc]

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem w128_perm (m : Memory) (a b : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm b = m.perm b := by
  simp only [Memory.write128, Memory.write64, Memory.perm_write8']

theorem w128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write128 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write128, Memory.write64,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same'] <;>
    (try (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi', -BitVec.getLsbD_eq_getElem,
      show i < 64 by omega, show 8 + i < 64 by omega, show 16 + i < 64 by omega,
      show 24 + i < 64 by omega, show 32 + i < 64 by omega, show 40 + i < 64 by omega,
      show 48 + i < 64 by omega, show 56 + i < 64 by omega, ← Nat.add_assoc]))

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem wb_cells (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (∀ j, j < 16 * n → b ≠ a + BitVec.ofNat 64 j) →
      (writeBlocks m a f n).cells b = m.cells b
  | 0, _ => rfl
  | n + 1, h => by
    show (Memory.write128 _ _ _).cells b = _
    rw [w128_cells, wb_cells m a b f n (fun j hj => h j (by omega))]
    intro j hj
    rw [add_add_ofNat_dd]; exact h _ (by omega)

theorem wb_perm (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (writeBlocks m a f n).perm b = m.perm b
  | 0 => rfl
  | n + 1 => by
    show (Memory.write128 _ _ _).perm b = _
    rw [w128_perm, wb_perm m a b f n]

theorem wb_mono (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, Mono m (writeBlocks m a f n)
  | 0 => Mono.refl m
  | n + 1 => Mono.trans (wb_mono m a f n) (mono_write128 _ _ _)

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

theorem wb_in (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, 16 * n ≤ 2 ^ 64 → ∀ i j, i < n → j < 16 →
      (writeBlocks m a f n).read8 (a + BitVec.ofNat 64 (16 * i + j)) = (f i).extractLsb' (8 * j) 8 ∧
      (writeBlocks m a f n).isLazyFree (a + BitVec.ofNat 64 (16 * i + j)) = false
  | 0, _, _, _, hi', _ => by omega
  | n + 1, hn, i, j, hi', hj => by
    show (Memory.write128 _ _ _).read8 _ = _ ∧ (Memory.write128 _ _ _).isLazyFree _ = false
    by_cases h : i = n
    · subst h
      have := w128_in (writeBlocks m a f i) (a + BitVec.ofNat 64 (16 * i)) (f i) j hj
      rwa [add_add_ofNat_dd] at this
    · have c : (Memory.write128 (writeBlocks m a f n) (a + BitVec.ofNat 64 (16 * n)) (f n)).cells
          (a + BitVec.ofNat 64 (16 * i + j)) =
          (writeBlocks m a f n).cells (a + BitVec.ofNat 64 (16 * i + j)) := by
        refine w128_cells _ _ _ _ fun t ht => ?_
        rw [add_add_ofNat_dd]
        exact off_ne a (by omega) (by omega) (by omega)
      rw [read8_cells c, lazy_cells c]
      exact wb_in m a f n (by omega) i j (by omega) hj

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

/-- A 128-bit read of bytes known to be `(bs.drop off).take 16`. -/
theorem leBytes_read128 {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length)
    (hc : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 (off + j)) = m.cells (a + BitVec.ofNat 64 (off + j))) :
    leBytes 16 (m'.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat_dd]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmAllFw

theorem WOk.refl (m : Memory) : WOk m m := ⟨fun _ => rfl, fun _ h => h⟩

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

theorem wok_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : WOk m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  exact (wok_write64 _ _ _).trans (wok_write64 _ _ _)

theorem wok_writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, WOk m (writeBlocks m a f n)
  | 0 => WOk.refl m
  | n + 1 => (wok_writeBlocks m a f n).trans (wok_write128 _ _ _)

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopInv
/-! # The invariant of the main loop of the 128-bit decrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks decrypted and written, the last eight input blocks still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem y_length {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N := by
  rw [LG.y, AesGcmKdec.gctr_length L.sched g.x g.N _ L.xLen, L.xLen]

theorem y_block {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j < g.N) :
    (g.y.drop (16 * j)).take 16 =
      gctr g.key (incN j (blockOfBytes g.ivb)) ((g.x.drop (16 * j)).take 16) := by
  have h1 := AesGcmKdec.gctr_drop L.sched g.x (blockOfBytes g.ivb) g.N j L.xLen (by omega)
  have h2 := AesGcmKdec.gctr_take L.sched (g.x.drop (16 * j)) (incN j (blockOfBytes g.ivb))
    (g.N - j) 1 (by rw [List.length_drop, L.xLen]; omega) (by omega)
  rw [LG.y, h1, ← h2]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Loop
/-! # The main loop of the 128-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Load`
(function offsets 0x320 to 0x38c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.LoadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

theorem sym_ok : (T.run iLoad T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iLoad s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iLoad T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.rev32 (.v 30#5)) := by decide +kernel
theorem out_v0 (s : State) : (runI iLoad s).vregs.regs 0#5 =
    (rev32s (s.vregs.regs 30#5)) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.rev32 (.add4s (.v 30#5) (.v 31#5))) := by decide +kernel
theorem out_v1 (s : State) : (runI iLoad s).vregs.regs 1#5 =
    (rev32s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.rev32 (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5))) := by decide +kernel
theorem out_v2 (s : State) : (runI iLoad s).vregs.regs 2#5 =
    (rev32s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.rev32 (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5))) := by decide +kernel
theorem out_v3 (s : State) : (runI iLoad s).vregs.regs 3#5 =
    (rev32s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.rev32 (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5))) := by decide +kernel
theorem out_v4 (s : State) : (runI iLoad s).vregs.regs 4#5 =
    (rev32s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v8 : sym.v 8#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v8 (s : State) : (runI iLoad s).vregs.regs 8#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v8]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.add (.reg 0#5) 16#64)) := by decide +kernel
theorem out_v9 (s : State) : (runI iLoad s).vregs.regs 9#5 =
    (Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v10 : sym.v 10#5 = (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.reg 0#5) 0x0000000000000020#64)) := by decide +kernel
theorem out_v10 (s : State) : (runI iLoad s).vregs.regs 10#5 =
    (Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 0#5) + 0x0000000000000020#64)) := by
  rw [(agree s).v, sym_v10]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v11 : sym.v 11#5 = (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.reg 0#5) 0x0000000000000020#64) 16#64)) := by decide +kernel
theorem out_v11 (s : State) : (runI iLoad s).vregs.regs 11#5 =
    (Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) (((s.regs.regs 0#5) + 0x0000000000000020#64) + 16#64)) := by
  rw [(agree s).v, sym_v11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64)) := by decide +kernel
theorem out_v12 (s : State) : (runI iLoad s).vregs.regs 12#5 =
    (Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) (((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v13 : sym.v 13#5 = (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) := by decide +kernel
theorem out_v13 (s : State) : (runI iLoad s).vregs.regs 13#5 =
    (Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) := by
  rw [(agree s).v, sym_v13]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v14 : sym.v 14#5 = (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64)) := by decide +kernel
theorem out_v14 (s : State) : (runI iLoad s).vregs.regs 14#5 =
    (Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64)) := by
  rw [(agree s).v, sym_v14]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v15 : sym.v 15#5 = (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) := by decide +kernel
theorem out_v15 (s : State) : (runI iLoad s).vregs.regs 15#5 =
    (Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) := by
  rw [(agree s).v, sym_v15]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.v 19#5) := by decide +kernel
theorem out_v19 (s : State) : (runI iLoad s).vregs.regs 19#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.add4s (.add4s (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) (.v 31#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iLoad s).vregs.regs 30#5 =
    (add4s (add4s (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iLoad s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iLoad s).regs.regs 0#5 =
    (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iLoad s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 (.w128 (.w128 (.w128 (.w128 (.w128 (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.reg 2#5) 0x0000000000000020#64) (.xor3 (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.reg 0#5) 0x0000000000000020#64)) (.v 2#5) (.v 27#5))) (.add (.add (.reg 2#5) 0x0000000000000020#64) 16#64) (.xor3 (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.reg 0#5) 0x0000000000000020#64) 16#64)) (.v 3#5) (.v 27#5))) (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) (.xor3 (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64)) (.v 4#5) (.v 27#5))) (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 16#64) (.xor3 (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) (.v 5#5) (.v 27#5))) (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) (.xor3 (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64)) (.v 6#5) (.v 27#5))) (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 16#64) (.xor3 (.q (.w128 (.w128 .init (.reg 2#5) (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.v 27#5))) (.add (.reg 2#5) 16#64) (.xor3 (.q .init (.add (.reg 0#5) 16#64)) (.v 1#5) (.v 27#5))) (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 16#64)) (.v 7#5) (.v 27#5))) := by decide +kernel
theorem out_mem (s : State) : (runI iLoad s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 0x0000000000000020#64) ((Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 0#5) + 0x0000000000000020#64)) ^^^ (s.vregs.regs 2#5) ^^^ (s.vregs.regs 27#5))) (((s.regs.regs 2#5) + 0x0000000000000020#64) + 16#64) ((Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) (((s.regs.regs 0#5) + 0x0000000000000020#64) + 16#64)) ^^^ (s.vregs.regs 3#5) ^^^ (s.vregs.regs 27#5))) (((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) ((Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) (((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64)) ^^^ (s.vregs.regs 4#5) ^^^ (s.vregs.regs 27#5))) ((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64) ((Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) ^^^ (s.vregs.regs 5#5) ^^^ (s.vregs.regs 27#5))) ((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) ((Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) ((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64)) ^^^ (s.vregs.regs 6#5) ^^^ (s.vregs.regs 27#5))) (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64) ((Memory.read128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5))) (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 16#64)) ^^^ (s.vregs.regs 7#5) ^^^ (s.vregs.regs 27#5))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iLoad s).pstate =
    (AddWithCarry64 (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmKdw.LoadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.FrontLoad
/-! # The load segment `+0x320 … +0x38c` of the dec-128 kernel in mathematical form (q500)

The first eight input blocks loaded into `v8`–`v15` and the eight output blocks written; blocks
`2 … 7` are loaded after the first two stores, so the facts take as hypothesis `hR` that those
reads see the entry memory (`W2` is the memory after the first two stores). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem W2_def (s : State) :
    Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ (s.vregs.regs 27#5))) ((s.regs.regs 2#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 0#5) + 16#64)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 27#5)) = W2 s := rfl

open LoadSeg in
theorem load_in (s : State) (hR : LoadR s) :
    let s' := runI iLoad s
    s'.vregs.regs 8#5 = pt s 0 ∧ s'.vregs.regs 9#5 = pt s 1 ∧ s'.vregs.regs 10#5 = pt s 2 ∧
    s'.vregs.regs 11#5 = pt s 3 ∧ s'.vregs.regs 12#5 = pt s 4 ∧ s'.vregs.regs 13#5 = pt s 5 ∧
    s'.vregs.regs 14#5 = pt s 6 ∧ s'.vregs.regs 15#5 = pt s 7 := by
  intro s'
  have h2 : (W2 s).read128 (s.regs.regs 0#5 + 32#64) = s.mem.read128 (s.regs.regs 0#5 + 32#64) :=
    hR 2 (by omega) (by omega)
  have h3 : (W2 s).read128 (s.regs.regs 0#5 + 48#64) = s.mem.read128 (s.regs.regs 0#5 + 48#64) :=
    hR 3 (by omega) (by omega)
  have h4 : (W2 s).read128 (s.regs.regs 0#5 + 64#64) = s.mem.read128 (s.regs.regs 0#5 + 64#64) :=
    hR 4 (by omega) (by omega)
  have h5 : (W2 s).read128 (s.regs.regs 0#5 + 80#64) = s.mem.read128 (s.regs.regs 0#5 + 80#64) :=
    hR 5 (by omega) (by omega)
  have h6 : (W2 s).read128 (s.regs.regs 0#5 + 96#64) = s.mem.read128 (s.regs.regs 0#5 + 96#64) :=
    hR 6 (by omega) (by omega)
  have h7 : (W2 s).read128 (s.regs.regs 0#5 + 112#64) = s.mem.read128 (s.regs.regs 0#5 + 112#64) :=
    hR 7 (by omega) (by omega)
  simp only [s', out_v8, out_v9, out_v10, out_v11, out_v12, out_v13, out_v14, out_v15, W2_def]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h2, h3, h4, h5, h6, h7]
  simp (config := { decide := true }) only [pt, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat, Nat.reduceMul, BitVec.add_zero, and_self]

open LoadSeg in
theorem load_mem (s : State) (hR : LoadR s) :
    (runI iLoad s).mem = writeBlocks s.mem (s.regs.regs 2#5) (lct s) 8 := by
  have h2 : (W2 s).read128 (s.regs.regs 0#5 + 32#64) = s.mem.read128 (s.regs.regs 0#5 + 32#64) :=
    hR 2 (by omega) (by omega)
  have h3 : (W2 s).read128 (s.regs.regs 0#5 + 48#64) = s.mem.read128 (s.regs.regs 0#5 + 48#64) :=
    hR 3 (by omega) (by omega)
  have h4 : (W2 s).read128 (s.regs.regs 0#5 + 64#64) = s.mem.read128 (s.regs.regs 0#5 + 64#64) :=
    hR 4 (by omega) (by omega)
  have h5 : (W2 s).read128 (s.regs.regs 0#5 + 80#64) = s.mem.read128 (s.regs.regs 0#5 + 80#64) :=
    hR 5 (by omega) (by omega)
  have h6 : (W2 s).read128 (s.regs.regs 0#5 + 96#64) = s.mem.read128 (s.regs.regs 0#5 + 96#64) :=
    hR 6 (by omega) (by omega)
  have h7 : (W2 s).read128 (s.regs.regs 0#5 + 112#64) = s.mem.read128 (s.regs.regs 0#5 + 112#64) :=
    hR 7 (by omega) (by omega)
  rw [out_mem, W2_def]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h2, h3, h4, h5, h6, h7]
  simp (config := { decide := true }) only [W2, writeBlocks, lct, pt, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul, BitVec.add_zero]

open LoadSeg in
theorem load_ctr (s : State) :
    let s' := runI iLoad s
    s'.vregs.regs 0#5 = ctr s 0 ∧ s'.vregs.regs 1#5 = ctr s 1 ∧ s'.vregs.regs 2#5 = ctr s 2 ∧
    s'.vregs.regs 3#5 = ctr s 3 ∧ s'.vregs.regs 4#5 = ctr s 4 ∧ s'.vregs.regs 30#5 = ctrN s 5 ∧
    s'.vregs.regs 31#5 = s.vregs.regs 31#5 ∧ s'.vregs.regs 19#5 = s.vregs.regs 19#5 := by
  intro s'
  simp only [s', out_v0, out_v1, out_v2, out_v3, out_v4, out_v30, out_v31, out_v19, ctr, ctrN,
    and_self]

open LoadSeg in
theorem load_ptrs (s : State) :
    let s' := runI iLoad s
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 128#64 ∧ s'.regs.regs 2#5 = s.regs.regs 2#5 + 128#64 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 128#64) (~~~(s.regs.regs 5#5)) true).2 := by
  intro s'
  simp only [s', out_x0, out_x2, out_flags, BitVec.add_assoc, BitVec.reduceAdd, and_self]

theorem load_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) :
    (runI iLoad s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (LoadSeg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(LoadSeg.agree s).x, of_decide_eq_true (h r h0 h2)]
  simp only [T.A.den]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Front
/-! # The front of the dec-128 kernel: `+0x2c` to the loop, the prepretail or the tail (q500)

`Head` (`+0x2c … +0x31c`), the branch at `+0x31c` (to the tail `+0xbe0` when `N ≤ 8`), `Load`
(`+0x320 … +0x38c`) and the branch at `+0x38c` (to the prepretail `+0x7f8` when `B = 1`).
`FrontH` collects what the head establishes; `tailIn_of` and `at_of_load` build the targets. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem memAt0 : MemAt g m0 m0 0 :=
  ⟨fun _ _ => rfl, Mono.refl _, fun _ => rfl, fun j hj => by simp at hj, WOk.refl _⟩

theorem ks_gctr (L : Layout g m0) {u : State} (H : FrontH g m0 u) (j : Nat) (hj : j < 8)
    (p : BitVec 128) :
    leBytes 16 (p ^^^ (u.vregs.regs (BitVec.ofNat 5 j) ^^^ kf g m0 10)) =
      gctr g.key (incN j (blockOfBytes g.ivb)) (leBytes 16 p) := by
  rw [H.ks j hj, show aese (kf g m0 9) (wst (kf g m0) (ctrBlk g.c0 j) 9) ^^^ kf g m0 10 =
    aes10 (kf g m0) (ctrBlk g.c0 j) from rfl, aes10_gctr_dd g.key L.keyLen (kf g m0) L.keys, L.c0_iv]

theorem al_of_sp {t u : State} (h : t.sp = u.sp) (hu : u.spAligned = true) :
    t.spAligned = true := by
  simp only [State.spAligned, h] at hu ⊢; exact hu

/-- The reads of blocks `2 … 7` in the load segment see the entry memory. -/
theorem loadR_of (L : Layout g m0) (hN : 9 ≤ g.N) {u : State} (H : FrontH g m0 u) : LoadR u := by
  have hb := L.bound
  have hxl := L.xLen
  intro j hj2 hj8
  unfold pt W2
  rw [H.x2, H.x0]
  apply read128_congr
  intro t ht
  rw [add_add_ofNat_dd]
  have c1 : ∀ i, i < 16 → g.inp + BitVec.ofNat 64 (16 * j + t) ≠ g.out + 16#64 + BitVec.ofNat 64 i := by
    intro i hi e
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat_dd] at e
    have := L.sep _ _ (by omega) (by omega) e
    omega
  have c0 : ∀ i, i < 16 → g.inp + BitVec.ofNat 64 (16 * j + t) ≠ g.out + BitVec.ofNat 64 i := by
    intro i hi e
    have := L.sep _ _ (by omega) (by omega) e
    omega
  rw [w128_cells _ _ _ _ c1, w128_cells _ _ _ _ c0]

/-- The loop entry `+0x390` (or the prepretail `+0x7f8`) after the load segment. -/
theorem at_of_load_dd_oai (L : Layout g m0) (hN : 9 ≤ g.N) {u t : State} (off : Nat) (H : FrontH g m0 u)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (fnOff + off)) (hrun : t.status = .Running)
    (hcode : (P pl ex).CodeLoaded t.mem) (hr : t.regs = (runI iLoad u).regs)
    (hv : t.vregs = (runI iLoad u).vregs) (hm : t.mem = (runI iLoad u).mem) (hsp : t.sp = u.sp) :
    At pl ex g m0 off 8 t := by
  have hb := L.bound
  have hxl := L.xLen
  have hR := loadR_of L hN H
  have hin := load_in u hR
  have hmem := load_mem u hR
  have hc := load_ctr u
  have hp := load_ptrs u
  simp only at hin hc hp
  have pin : ∀ i, i < 8 → leBytes 16 (pt u i) = (g.x.drop (16 * i)).take 16 := by
    intro i hi'
    unfold pt
    rw [H.x0, H.mem]
    exact in_block L memAt0 i (by omega) (by omega)
  have blk8 : ∀ i, i < 8 → leBytes 16 (lct u i) = (g.y.drop (16 * i)).take 16 := by
    intro i hi'
    unfold lct
    rw [BitVec.xor_assoc, H.v27, ks_gctr L H i hi', pin i hi', y_block L i (by omega)]
  have hw : t.mem = writeBlocks m0 g.out (lct u) 8 := by rw [hm, hmem, H.mem, H.x2]
  have mem' : MemAt g m0 t.mem 8 := by
    have keep : ∀ a, (∀ j, j < 128 → a ≠ g.out + BitVec.ofNat 64 j) → t.mem.cells a = m0.cells a := by
      intro a ha
      rw [hw]
      exact wb_cells _ _ _ _ 8 fun j hj => ha j (by omega)
    have perm' : ∀ a, t.mem.perm a = m0.perm a := by
      intro a; rw [hw, wb_perm]
    refine ⟨fun a ha => keep a fun j hj => ha j (by omega), by rw [hw]; exact wb_mono _ _ _ 8,
      perm', fun j hj => ?_, by rw [hw]; exact wok_writeBlocks _ _ _ 8⟩
    have hy := y_length L
    have hjl : j < 16 * 8 := by rw [List.length_take] at hj; omega
    have hr' : (t.mem.perm (g.out + BitVec.ofNat 64 j)).r = true := by
      rw [perm']; exact L.outR j (by omega)
    rw [List.getElem_take]
    obtain ⟨i, t', hi', ht, rfl⟩ : ∃ i t', i < 8 ∧ t' < 16 ∧ j = 16 * i + t' :=
      ⟨j / 16, j % 16, by omega, by omega, by omega⟩
    have w := wb_in m0 g.out (lct u) 8 (by omega) i t' hi' ht
    rw [← hw] at w
    refine ⟨?_, hr', w.2⟩
    rw [w.1]
    have := congrArg (fun l => l[t']?) (blk8 i hi')
    simp only [leBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      List.getElem?_take_of_lt ht, List.getElem?_drop] at this
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have cN := ctrN_raw u g.c0 8 H.v30 H.v31
  have c : ∀ n, AesGcmKdw.ctr u n = ctrBlk g.c0 (8 + n) := fun n => by
    rw [AesGcmKdw.ctr, cN]; rfl
  refine
    { pc := hpc, run := hrun, code := hcode, al := ?_
      sp := by rw [hsp]; exact H.sp
      x0 := ?_, x2 := ?_, xother := ?_, x3 := H.r3, x5 := H.r5, x8 := H.r8, x10 := H.r10
      ge8 := Nat.le_refl 8, ctr := ?_, v30 := ?_, v31 := ?_, ct := ?_, v19 := ?_
      mem := mem' }
  · exact al_of_sp hsp H.al
  · rw [hr, hp.1, H.x0]
  · rw [hr, hp.2.1, H.x2]
  · intro r h0 h2
    rw [hr, load_x u r h0 h2]; exact H.xr r
  · intro j hj
    rw [hv]
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    · exact hc.1.trans (c 0)
    · exact hc.2.1.trans (c 1)
    · exact hc.2.2.1.trans (c 2)
    · exact hc.2.2.2.1.trans (c 3)
    · exact hc.2.2.2.2.1.trans (c 4)
  · rw [hv, hc.2.2.2.2.2.1, cN]
  · rw [hv, hc.2.2.2.2.2.2.1]; exact H.v31
  · intro j hj
    have h : t.vregs.regs (BitVec.ofNat 5 (8 + j)) = pt u j := by
      rw [hv]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      · exact hin.1
      · exact hin.2.1
      · exact hin.2.2.1
      · exact hin.2.2.2.1
      · exact hin.2.2.2.2.1
      · exact hin.2.2.2.2.2.1
      · exact hin.2.2.2.2.2.2.1
      · exact hin.2.2.2.2.2.2.2
    rw [h, pin j hj, show 8 - 8 + j = j by omega]
  · rw [hv, hc.2.2.2.2.2.2.2]; exact H.v19

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.at_of_load_dd_oai := @AesGcmKdw.at_of_load_dd_oai
