-- Prove2me | solution 1 for AesGcmDebianAll.Bs.rnd_last_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:08.020975+00:00
-- url     : https://prove2.me/submissions/07591044-45b4-4cb1-98e6-097d5764a43a

import Mathlib.Tactic.IntervalCases
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_97.hex_06.Def_BsD002

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

theorem vtbl_eq (t idx : BitVec 128) : vtbl t idx =
    (List.range' 0 16).foldl (fun acc i => acc ||| (tblByte t idx i <<< (i * 8))) 0#128 := by
  unfold vtbl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem ff_bit (t : Nat) : (0xff#128).getLsbD t = decide (t < 8) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h : t < 8
  · interval_cases t <;> decide
  · have : (255 : Nat).testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, h]

theorem tblByte_high (t idx : BitVec 128) (i s : Nat) (hs : 8 ≤ s) :
    (tblByte t idx i).getLsbD s = false := by
  unfold tblByte
  split
  · simp [BitVec.getLsbD_and, ff_bit]; intro; omega
  · simp

theorem foldl_or_bit (f : Nat → BitVec 128) (hf : ∀ i s, 8 ≤ s → (f i).getLsbD s = false)
    (n q s : Nat) (hs : s < 8) (hq : 8 * q + s < 128) :
    ((List.range' 0 n).foldl (fun acc i => acc ||| (f i <<< (i * 8))) 0#128).getLsbD (8 * q + s)
      = (decide (q < n) && (f q).getLsbD s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft]
    by_cases hqn : q = n
    · subst hqn
      have h1 : 8 * q + s - q * 8 = s := by omega
      simp [h1, hq]
      omega
    · by_cases hlt : q < n
      · have : 8 * q + s < n * 8 := by omega
        simp [hlt, this, show q < n + 1 by omega]
      · have h2 : 8 ≤ 8 * q + s - n * 8 := by omega
        simp [hlt, hf _ _ h2, show ¬ q < n + 1 by omega]

theorem idxByte_toNat (idx : BitVec 128) (q : Nat) :
    ((idx >>> (q * 8)) &&& 0xff#128).toNat = (idx.extractLsb' (8 * q) 8).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
  have : (0xff#128).toNat = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]

theorem getLsbD_vtbl (t idx : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (vtbl t idx).getLsbD (8 * q + s) =
      (decide ((idx.extractLsb' (8 * q) 8).toNat < 16) &&
        t.getLsbD (8 * (idx.extractLsb' (8 * q) 8).toNat + s)) := by
  rw [vtbl_eq, foldl_or_bit _ (fun i s h => tblByte_high t idx i s h) 16 q s hs (by omega)]
  simp only [hq, decide_true, Bool.true_and]
  unfold tblByte
  rw [idxByte_toNat]
  split
  · rename_i h
    simp only [BitVec.getLsbD_and, ff_bit, hs, decide_true, Bool.and_true,
      BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt h]
    simp only [h, decide_true, Bool.true_and]
    exact congrArg _ (by omega)
  · rename_i h; simp only [BitVec.getLsbD_zero, h, decide_false, Bool.false_and]

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

theorem getLsbD_vext (n m : BitVec 128) (k i : Nat) (hi : i < 128) :
    (vext n m k).getLsbD i =
      if i + 8 * k < 128 then n.getLsbD (i + 8 * k) else m.getLsbD (i + 8 * k - 128) := by
  unfold vext
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have : k * 8 + i = i + 8 * k := by omega
  rw [this]

theorem getLsbD_vushr (x : BitVec 128) (k i : Nat) (hi : i < 128) :
    (vushr x k).getLsbD i = (decide (i % 64 + k < 64) && x.getLsbD (i + k)) := by
  unfold vushr
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · have hm : i % 64 = i := Nat.mod_eq_of_lt h
    by_cases h2 : i + k < 64
    · have e1 : k + i = i + k := by omega
      simp [h, hm, h2, e1]
    · have h3 : ¬ k + i < 64 := by omega
      simp [h, hm, h2, h3]
  · have hm : i % 64 = i - 64 := by omega
    by_cases h2 : i - 64 + k < 64
    · have e1 : 64 + (k + (i - 64)) = i + k := by omega
      have h3 : k + (i - 64) < 64 := by omega
      simp [h, hm, h2, h3, e1]
    · have h3 : ¬ k + (i - 64) < 64 := by omega
      simp [h, hm, h2, h3]

theorem getLsbD_vshl (x : BitVec 128) (k i : Nat) (hi : i < 128) :
    (vshl x k).getLsbD i = (decide (k ≤ i % 64) && x.getLsbD (i - k)) := by
  unfold vshl
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
    by_cases h2 : k ≤ i
    · simp [h, h2, show ¬ i < k by omega, show i - k < 64 by omega]
    · simp [h2, show i < k by omega]
  · rename_i h
    have h1 : i % 64 = i - 64 := by omega
    rw [h1]
    by_cases h2 : k ≤ i - 64
    · simp [h2, show ¬ i - 64 < k by omega, show i - 64 < 64 by omega,
        show i - 64 - k < 64 by omega]
      congr 1; omega
    · simp [h2, show i - 64 < k by omega]

theorem getLsbD_rep8 (b : BitVec 8) (i : Nat) (hi : i < 128) :
    (rep8 b).getLsbD i = b.getLsbD (i % 8) := by
  unfold rep8
  simp only [BitVec.getLsbD_append]
  split_ifs <;> exact congrArg _ (by omega)

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

theorem getLsbD_vOfBytes (l : List (BitVec 8)) (q s : Nat) (hs : s < 8) (hq : 8 * q + s < 128) :
    (vOfBytes l).getLsbD (8 * q + s) = (l.getD q 0).getLsbD s := by
  induction l generalizing q with
  | nil => simp [vOfBytes]
  | cons b l ih =>
    simp only [vOfBytes, List.foldr_cons] at ih ⊢
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases q with
    | zero => simp [hs, show s < 128 by omega]
    | succ q =>
      have h1 : 8 * (q + 1) + s - 8 = 8 * q + s := by omega
      rw [h1, ih q (by omega)]
      simp [show ¬ 8 * (q + 1) + s < 8 by omega, hq,
        BitVec.getLsbD_of_ge b (8 * (q + 1) + s) (by omega)]

theorem getLsbD_rv32 (v : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (rv32 v).getLsbD (8 * q + s) = v.getLsbD (8 * rvq q + s) := by
  unfold rv32
  rw [getLsbD_vOfBytes _ _ _ hs (by omega)]
  rw [List.getD_eq_getElem?_getD]
  simp [hq, BitVec.getLsbD_extractLsb', hs, rvq]

theorem and_pow_eq_zero (y : BitVec 8) (j : Nat) (hj : j < 8) :
    (y &&& BitVec.ofNat 8 (2 ^ j) = 0#8) ↔ y.getLsbD j = false := by
  revert y
  interval_cases j <;> decide

theorem getLsbD_vcmtst (a b : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (vcmtst a b).getLsbD (8 * q + s) =
      !decide (a.extractLsb' (8 * q) 8 &&& b.extractLsb' (8 * q) 8 = 0#8) := by
  unfold vcmtst
  rw [getLsbD_vOfBytes _ _ _ hs (by omega), List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.getD_some]
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [h, decide_false, Bool.not_false]
    revert s; decide

theorem extract_rep8 (b : BitVec 8) (q : Nat) (hq : q < 16) :
    (rep8 b).extractLsb' (8 * q) 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', getLsbD_rep8 _ _ (by omega)]
  have : (8 * q + i) % 8 = i := by omega
  simp [hi, this]

theorem getLsbD_kplane (k : BitVec 128) (j q s : Nat) (hj : j < 8) (hq : q < 16) (hs : s < 8) :
    (kplane k j).getLsbD (8 * q + s) = (vtbl k cM0 ^^^ rep8 0x63#8).getLsbD (8 * q + j) := by
  unfold kplane
  rw [getLsbD_vcmtst _ _ _ _ hq hs, extract_rep8 _ _ hq]
  have := and_pow_eq_zero ((vtbl k cM0 ^^^ rep8 0x63#8).extractLsb' (8 * q) 8) j hj
  rw [BitVec.getLsbD_extractLsb'] at this
  simp only [hj, decide_true, Bool.true_and] at this
  by_cases h : (vtbl k cM0 ^^^ rep8 0x63#8).getLsbD (8 * q + j) = true
  · have h2 : ¬ ((vtbl k cM0 ^^^ rep8 0x63#8).extractLsb' (8 * q) 8 &&& BitVec.ofNat 8 (2 ^ j)
        = 0#8) := by rw [this]; simp [h]
    simp [h2, h]
  · simp only [Bool.not_eq_true] at h
    have h2 := this.mpr h
    simp [h2, h]

/-- Byte value from its bits. -/
theorem byte_toNat (y : BitVec 8) : y.toNat =
    (y.getLsbD 0).toNat + 2 * (y.getLsbD 1).toNat + 4 * (y.getLsbD 2).toNat +
    8 * (y.getLsbD 3).toNat + 16 * (y.getLsbD 4).toNat + 32 * (y.getLsbD 5).toNat +
    64 * (y.getLsbD 6).toNat + 128 * (y.getLsbD 7).toNat := by
  revert y; decide

/-! ## Byte lists -/

theorem getD_xorBytes (a b : List (BitVec 8)) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (xorBytes a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  unfold xorBytes
  simp [List.getD_eq_getElem?_getD, ha, hb]

theorem getD_shiftRows (s : List (BitVec 8)) (i : Nat) (hi : i < 16) :
    (shiftRows s).getD i 0 = s.getD (srIdx i) 0 := by
  unfold shiftRows
  simp [List.getD_eq_getElem?_getD, hi, srIdx]

theorem length_shiftRows (s : List (BitVec 8)) : (shiftRows s).length = 16 := by
  simp [shiftRows]

theorem srIdx_lt (i : Nat) : srIdx i < 16 := by unfold srIdx; omega

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathLin
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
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

theorem evalF_zero (σ : Nat → Bool) (N : Nat) : evalF σ N 0 = false := by
  induction N with
  | zero => rfl
  | succ N ih => simp [evalF, ih]

theorem evalF_pow (σ : Nat → Bool) (N v : Nat) : evalF σ N (2 ^ v) = (decide (v < N) && σ v) := by
  induction N with
  | zero => simp [evalF]
  | succ N ih =>
    simp only [evalF, ih, Nat.testBit_two_pow]
    by_cases h : v = N
    · subst h; simp
    · have : ¬ N = v := fun e => h e.symm
      by_cases h2 : v < N
      · simp [h2, h, show v < N + 1 by omega]
      · simp [h2, h, show ¬ v < N + 1 by omega]

theorem ev_CF (V0 : VF) (env : Nat → BitVec 128) : ev V0 env CF = true := by
  unfold CF
  simp [ev, evalF_pow, sig, CI, NV]

theorem ev_var (V0 : VF) (env : Nat → BitVec 128) (n i : Nat) (hn : n < 32) (hi : i < 128) :
    ev V0 env (2 ^ (128 * n + i)) = (V0 n).getLsbD i := by
  simp only [ev, evalF_pow, sig, NV, CI]
  have h1 : 128 * n + i < 8192 := by omega
  have h2 : ¬ 128 * n + i = 8000 := by omega
  have h3 : 128 * n + i < 4096 := by omega
  have h4 : (128 * n + i) / 128 = n := by omega
  have h5 : (128 * n + i) % 128 = i := by omega
  simp [h1, h2, h3, h4, h5]

theorem ev_env (V0 : VF) (env : Nat → BitVec 128) (j i : Nat) (hj : j < 8) (hi : i < 128) :
    ev V0 env (2 ^ (4096 + 128 * j + i)) = (env j).getLsbD i := by
  simp only [ev, evalF_pow, sig, NV, CI]
  have h1 : 4096 + 128 * j + i < 8192 := by omega
  have h2 : ¬ 4096 + 128 * j + i = 8000 := by omega
  have h3 : ¬ 4096 + 128 * j + i < 4096 := by omega
  have h4 : (4096 + 128 * j + i - 4096) / 128 = j := by omega
  have h5 : (4096 + 128 * j + i) % 128 = i := by omega
  simp [h1, h2, h3, h4, h5]

/-! ## The symbolic operations -/

theorem getD_mkR (f : Nat → Option Nat) (i : Nat) :
    (mkR f).getD i none = if i < 128 then f i else none := by
  unfold mkR
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-! ## Soundness -/

theorem gt_set (S : SSt) (d : Nat) (r : SReg) (n i : Nat) (f : Nat)
    (h : gt (S.set d r) n i = some f) :
    (n = d ∧ r.getD i none = some f) ∨ (n ≠ d ∧ gt S n i = some f) := by
  unfold gt at h ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at h
  by_cases hnd : n = d
  · subst hnd
    left
    refine ⟨rfl, ?_⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : n < S.length
    · simpa [hl] using h
    · simp [hl] at h
  · right
    refine ⟨hnd, ?_⟩
    simp only [List.getD_eq_getElem?_getD]
    simpa [Ne.symm hnd] using h

theorem sound_set (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (d : Nat) (g : Nat → Option Nat) (x : BitVec 128)
    (hg : ∀ i f, i < 128 → g i = some f → x.getLsbD i = ev V0 env f) :
    Sound V0 env (S.set d (mkR g)) (upd V d x) := by
  intro n i f h
  rcases gt_set S d _ n i f h with ⟨rfl, h2⟩ | ⟨hnd, h2⟩
  · rw [getD_mkR] at h2
    split at h2
    · rename_i hi
      refine ⟨hi, ?_⟩
      simp only [upd, if_true]
      exact hg i f hi h2
    · simp at h2
  · obtain ⟨hi, h3⟩ := hS n i f h2
    refine ⟨hi, ?_⟩
    simp only [upd, hnd, if_false]
    exact h3

theorem oxor_sound (V0 : VF) (env : Nat → BitVec 128) (a b : Option Nat) (x y : Bool) (f : Nat)
    (ha : ∀ g, a = some g → x = ev V0 env g) (hb : ∀ g, b = some g → y = ev V0 env g)
    (h : oxor a b = some f) : (x ^^ y) = ev V0 env f := by
  cases a with
  | none => simp [oxor] at h
  | some a =>
    cases b with
    | none => simp [oxor] at h
    | some b =>
      simp only [oxor, Option.some.injEq] at h
      subst h
      rw [ha a rfl, hb b rfl]
      simp only [ev, evalF_xor]

theorem oand_sound (V0 : VF) (env : Nat → BitVec 128) (a b : Option Nat) (x y : Bool) (f : Nat)
    (ha : ∀ g, a = some g → x = ev V0 env g) (hb : ∀ g, b = some g → y = ev V0 env g)
    (h : oand a b = some f) : (x && y) = ev V0 env f := by
  cases a with
  | none => simp [oand] at h
  | some a =>
    cases b with
    | none => simp [oand] at h
    | some b =>
      have hx := ha a rfl
      have hy := hb b rfl
      simp only [oand] at h
      split_ifs at h with h0 h1 h2
      · simp only [Option.some.injEq] at h
        rw [← h]
        rcases h0 with h0 | h0
        · rw [hx, h0]; simp [ev, evalF_zero]
        · rw [hy, h0]; simp [ev, evalF_zero]
      · simp only [Option.some.injEq] at h
        rw [← h, hx, hy, h1, ev_CF]; simp
      · simp only [Option.some.injEq] at h
        rw [← h, hx, hy, h2, ev_CF]; simp

theorem cbool_sound (V0 : VF) (env : Nat → BitVec 128) (a : Option Nat) (x : Bool) (c : Bool)
    (ha : ∀ g, a = some g → x = ev V0 env g) (h : cbool a = some c) : x = c := by
  cases a with
  | none => simp [cbool] at h
  | some a =>
    have hx := ha a rfl
    simp only [cbool] at h
    split_ifs at h with h0 h1
    · simp only [Option.some.injEq] at h
      rw [← h, hx, h0]; simp [ev, evalF_zero]
    · simp only [Option.some.injEq] at h
      rw [← h, hx, h1, ev_CF]

theorem decodeIx_sound (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (m q ix : Nat) (h : decodeIx (S.getD m []) q = some ix) :
    ((V m).extractLsb' (8 * q) 8).toNat = ix := by
  have hb : ∀ t c, cbool ((S.getD m []).getD (8 * q + t) none) = some c →
      (V m).getLsbD (8 * q + t) = c := by
    intro t c hc
    refine cbool_sound V0 env _ _ c ?_ hc
    intro g hg
    exact (hS m (8 * q + t) g hg).2
  rw [byte_toNat]
  simp only [BitVec.getLsbD_extractLsb', Nat.reduceLT, decide_true, Bool.true_and, Nat.add_zero]
  simp only [decodeIx, Option.bind_eq_bind] at h
  rcases e0 : cbool ((S.getD m []).getD (8 * q) none) with _ | b0 <;> rw [e0] at h
  · simp at h
  rcases e1 : cbool ((S.getD m []).getD (8 * q + 1) none) with _ | b1 <;> simp only [e1,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e2 : cbool ((S.getD m []).getD (8 * q + 2) none) with _ | b2 <;> simp only [e2,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e3 : cbool ((S.getD m []).getD (8 * q + 3) none) with _ | b3 <;> simp only [e3,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e4 : cbool ((S.getD m []).getD (8 * q + 4) none) with _ | b4 <;> simp only [e4,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e5 : cbool ((S.getD m []).getD (8 * q + 5) none) with _ | b5 <;> simp only [e5,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e6 : cbool ((S.getD m []).getD (8 * q + 6) none) with _ | b6 <;> simp only [e6,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e7 : cbool ((S.getD m []).getD (8 * q + 7) none) with _ | b7 <;> simp only [e7,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  simp only [Option.bind_some, pure, Option.some.injEq] at h
  have := hb 0 b0 (by simpa using e0)
  rw [Nat.add_zero] at this
  rw [this, hb 1 b1 e1, hb 2 b2 e2, hb 3 b3 e3, hb 4 b4 e4, hb 5 b5 e5, hb 6 b6 e6, hb 7 b7 e7, ← h]

theorem symOp_sound (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (op : VOp) : Sound V0 env (symOp S op) (op.run env V) := by
  have hget : ∀ n i, ∀ g, gt S n i = some g → (V n).getLsbD i = ev V0 env g :=
    fun n i g h => (hS n i g h).2
  cases op with
  | eor d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h
    rw [BitVec.getLsbD_xor]
    exact oxor_sound V0 env _ _ _ _ f (hget n i) (hget m i) h
  | and_ d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h
    rw [BitVec.getLsbD_and]
    exact oand_sound V0 env _ _ _ _ f (hget n i) (hget m i) h
  | orr d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h; simp at h
  | bsl d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h; simp at h
  | tbl d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    have e : i = 8 * (i / 8) + i % 8 := by omega
    rw [e, getLsbD_vtbl _ _ _ _ (by omega) (by omega)]
    split at h
    · rename_i ix hix
      rw [decodeIx_sound V0 env S V hS m _ ix hix]
      split at h
      · rename_i hlt
        simp only [hlt, decide_true, Bool.true_and]
        exact hget n _ f h
      · rename_i hlt
        simp only [Option.some.injEq] at h
        subst h
        simp [hlt, ev, evalF_zero]
    · simp at h
  | ext d n m k =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_vext _ _ _ _ hi]
    split at h
    · rename_i h1; rw [if_pos h1]; exact hget n _ f h
    · rename_i h1; rw [if_neg h1]; exact hget m _ f h
  | ushr d n k =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_vushr _ _ _ hi]
    split at h
    · rename_i h1; simp only [h1, decide_true, Bool.true_and]; exact hget n _ f h
    · rename_i h1
      simp only [Option.some.injEq] at h; subst h
      simp [h1, ev, evalF_zero]
  | shl d n k =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_vshl _ _ _ hi]
    split at h
    · rename_i h1; simp only [h1, decide_true, Bool.true_and]; exact hget n _ f h
    · rename_i h1
      simp only [Option.some.injEq] at h; subst h
      simp [h1, ev, evalF_zero]
  | movi d b =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_rep8 _ _ hi]
    simp only [Option.some.injEq] at h
    subst h
    split
    · rename_i h1; rw [h1, ev_CF]
    · rename_i h1; simp [h1, ev, evalF_zero]
  | ld d j =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    split at h
    · rename_i hj
      simp only [Option.some.injEq] at h; subst h
      rw [ev_env V0 env j i hj hi]
    · simp at h

theorem symRun_sound (V0 : VF) (env : Nat → BitVec 128) (ops : List VOp) (S : SSt) (V : VF)
    (hS : Sound V0 env S V) : Sound V0 env (symRun ops S) (runOps env ops V) := by
  induction ops generalizing S V with
  | nil => exact hS
  | cons op ops ih =>
    exact ih _ _ (symOp_sound V0 env S V hS op)

/-! ## Initial states -/

theorem sound_init (V0 : VF) (env : Nat → BitVec 128) (g : Nat → SReg)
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

theorem varR_ok (V0 : VF) (env : Nat → BitVec 128) (n i f : Nat) (hn : n < 32)
    (h : (varR n).getD i none = some f) : i < 128 ∧ (V0 n).getLsbD i = ev V0 env f := by
  unfold varR at h; rw [getD_mkR] at h
  split at h
  · rename_i hi; simp only [Option.some.injEq] at h; subst h
    exact ⟨hi, (ev_var V0 env n i hn hi).symm⟩
  · simp at h

theorem constR_ok (V0 : VF) (env : Nat → BitVec 128) (n i f : Nat) (c : BitVec 128) (hc : V0 n = c)
    (h : (constR c).getD i none = some f) : i < 128 ∧ (V0 n).getLsbD i = ev V0 env f := by
  unfold constR at h; rw [getD_mkR] at h
  split at h
  · rename_i hi; simp only [Option.some.injEq] at h; subst h
    refine ⟨hi, ?_⟩
    rw [hc]
    split
    · rename_i h1; rw [h1, ev_CF]
    · rename_i h1; simp [h1, ev, evalF_zero]
  · simp at h

theorem noneR_ok (i : Nat) (f : Nat) (h : noneR.getD i none = some f) : False := by
  unfold noneR at h; rw [getD_mkR] at h; split at h <;> simp at h

/-- Reading a result off a computed check. -/
theorem sound_get (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (n i f : Nat) (h : gt S n i = some f) : (V n).getLsbD i = ev V0 env f := (hS n i f h).2

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathGlue
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # Small facts used to read the symbolic checks back -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem stdRegs_getD (j : Nat) (hj : j < 8) : stdRegs.getD j 0 = j := by
  interval_cases j <;> rfl

theorem qmap_lt (p : Nat) (hp : p < 16) : qmap p < 16 := by
  interval_cases p <;> decide

theorem ev_xor (V0 : VF) (env : Nat → BitVec 128) (a b : Nat) :
    ev V0 env (a ^^^ b) = (ev V0 env a ^^ ev V0 env b) := by
  simp only [ev, evalF_xor]

theorem all2_get (a b : Nat) (P : Nat → Nat → Prop) [∀ j i, Decidable (P j i)]
    (h : ((List.range a).all fun j => (List.range b).all fun i => decide (P j i)) = true) :
    ∀ j, j < a → ∀ i, i < b → P j i := by
  intro j hj i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h j hj i hi

theorem getD_x63 (s : List (BitVec 8)) (i : Nat) (hi : i < s.length) :
    (x63 s).getD i 0 = s.getD i 0 ^^^ 0x63#8 := by
  unfold x63
  simp [List.getD_eq_getElem?_getD, hi]

theorem length_x63 (s : List (BitVec 8)) : (x63 s).length = s.length := by simp [x63]

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathK
/-! # `layerK_pf`, `layerKL_pf`: the round key and `TBL` with `SR` / `SRM0` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem checkK_SRM0 : checkK cSRM0 = true := by decide +kernel

theorem cM0_fact : ∀ c, c < 16 → cb cM0 c < 16 ∧ rvq (cb cM0 c) = qmap c := by decide +kernel

theorem cSRM0_fact : ∀ p, p < 16 → cb cSRM0 p < 16 ∧ qmap (cb cSRM0 p) = srIdx (id p) := by
  decide +kernel

theorem kplane_bit (k : List (BitVec 8)) (j c r : Nat) (hj : j < 8) (hc : c < 16) (hr : r < 8) :
    (kplane (rv32 (vOfBytes k)) j).getLsbD (8 * c + r) =
      ((k.getD (qmap c) 0).getLsbD j ^^ (0x63#8).getLsbD j) := by
  rw [getLsbD_kplane _ _ _ _ hj hc hr, BitVec.getLsbD_xor, getLsbD_vtbl _ _ _ _ hc hj,
    getLsbD_rep8 _ _ (by omega)]
  have h1 := cM0_fact c hc
  simp only [cb] at h1
  rw [getLsbD_rv32 _ _ _ h1.1 hj, h1.2, getLsbD_vOfBytes _ _ _ hj (by have := qmap_lt c hc; omega)]
  have h2 : (8 * c + j) % 8 = j := by omega
  simp only [h1.1, h2, decide_true, Bool.true_and]

theorem layerK_gen (c : BitVec 128) (π : Nat → Nat) (hπ : ∀ p, p < 16 → π p < 16)
    (hcheck : checkK c = true) (hfact : ∀ p, p < 16 → cb c p < 16 ∧ qmap (cb c p) = srIdx (π p))
    (V : VF) (T : Nat → List (BitVec 8)) (hT : ∀ r, r < 8 → (T r).length = 16)
    (k : List (BitVec 8)) (hk : k.length = 16) (h : Rep qmap stdRegs V T) (h28 : V 28 = c) :
    Rep π stdRegs (runOps (fun j => kplane (rv32 (vOfBytes k)) j) segK V)
      (fun r => shiftRows (xorBytes (T r) (x63 k))) := by
  let env := fun j => kplane (rv32 (vOfBytes k)) j
  have hS : Sound V env (initK c) V := by
    apply sound_init
    intro n i f hn hf
    by_cases h1 : n < 8
    · simp only [h1, if_true] at hf
      exact varR_ok V env n i f hn hf
    · by_cases h2 : n = 28
      · simp only [h2, if_true] at hf
        subst h2
        exact constR_ok V env 28 i f c h28 hf
      · simp only [h1, h2, if_false] at hf
        exact (noneR_ok i f hf).elim
  have hS' := symRun_sound V env segK (initK c) V hS
  have hc := all2_get 8 128 (fun j i => gt (symRun segK (initK c)) j i = some (EK c j i)) hcheck
  intro j hj p hp r hr
  rw [stdRegs_getD j hj]
  have hg := hc j hj (8 * p + r) (by omega)
  rw [sound_get V env _ _ hS' _ _ _ hg]
  have e1 : (8 * p + r) / 8 = p := by omega
  have e2 : (8 * p + r) % 8 = r := by omega
  simp only [EK, e1, e2, ev_xor]
  obtain ⟨hcb, hq⟩ := hfact p hp
  have hpos : 8 * cb c p + r < 128 := by omega
  rw [ev_var V env j _ (by omega) hpos, ev_env V env j _ hj hpos]
  have hV := h j hj (cb c p) hcb r hr
  rw [stdRegs_getD j hj] at hV
  rw [hV]
  show _ = ((shiftRows (xorBytes (T r) (x63 k))).getD (π p) 0).getLsbD j
  have hsr := srIdx_lt (π p)
  rw [kplane_bit k j _ r hj hcb hr, getD_shiftRows _ _ (hπ p hp),
    getD_xorBytes _ _ _ (by rw [hT r hr]; exact hsr) (by rw [length_x63, hk]; exact hsr),
    getD_x63 _ _ (by rw [hk]; exact hsr), BitVec.getLsbD_xor, BitVec.getLsbD_xor, hq]

theorem layerKL_pf (V : VF) (T : Nat → List (BitVec 8)) (hT : ∀ r, r < 8 → (T r).length = 16)
    (k : List (BitVec 8)) (hk : k.length = 16) (h : Rep qmap stdRegs V T) (h28 : V 28 = cSRM0) :
    Rep id stdRegs (runOps (fun j => kplane (rv32 (vOfBytes k)) j) segK V)
      (fun r => shiftRows (xorBytes (T r) (x63 k))) :=
  layerK_gen cSRM0 id (fun p hp => hp) checkK_SRM0 cSRM0_fact V T hT k hk h h28

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathL
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # `layerL_pf`: un-bit-slice and the last round key -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem list_ext16 (a b : List (BitVec 8)) (ha : a.length = 16) (hb : b.length = 16)
    (h : ∀ q, q < 16 → a.getD q 0 = b.getD q 0) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro q h1 h2
  have := h q (by omega)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathM
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # `layerM_pf`: MixColumns on the planes -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

set_option maxRecDepth 100000 in
theorem checkM_ok : checkM = true := by decide +kernel

theorem sboxRegs_lt (j : Nat) (hj : j < 8) : sboxRegs.getD j 0 < 8 := by
  interval_cases j <;> decide

theorem qmap_qmap (p : Nat) (hp : p < 16) : qmap (qmap p) = p := by
  interval_cases p <;> rfl

theorem xtimes_bit (x : BitVec 8) (j : Nat) (hj : j < 8) :
    (xtimes x).getLsbD j =
      ((if 1 ≤ j then x.getLsbD (j - 1) else false) ^^
        (if (27 : Nat).testBit j then x.getLsbD 7 else false)) := by
  revert x
  interval_cases j <;> decide

theorem getD_mixColumns (s : List (BitVec 8)) (q : Nat) (hq : q < 16) :
    (mixColumns s).getD q 0 =
      (let a (k : Nat) : BitVec 8 := s.getD (4 * (q / 4) + (q % 4 + k) % 4) 0
       xtimes (a 0) ^^^ (xtimes (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3) := by
  unfold mixColumns
  simp [List.getD_eq_getElem?_getD, hq]

theorem ev_if (V0 : VF) (env : Nat → BitVec 128) (c : Prop) [Decidable c] (a : Nat) :
    ev V0 env (if c then a else 0) = if c then ev V0 env a else false := by
  split
  · rfl
  · simp [ev, evalF_zero]

theorem layerM_pf (V : VF) (T : Nat → List (BitVec 8)) (hT : ∀ r, r < 8 → (T r).length = 16)
    (sr : BitVec 128) (h : Rep qmap sboxRegs V T) :
    Rep qmap stdRegs (runOps (fun _ => sr) segM V) (fun r => mixColumns (T r)) ∧
      runOps (fun _ => sr) segM V 28 = sr := by
  let env : Nat → BitVec 128 := fun _ => sr
  have hS : Sound V env initM V := by
    apply sound_init
    intro n i f hn hf
    by_cases h1 : n < 8
    · simp only [h1, if_true] at hf
      exact varR_ok V env n i f hn hf
    · simp only [h1, if_false] at hf
      exact (noneR_ok i f hf).elim
  have hS' := symRun_sound V env segM initM V hS
  have hc0 := checkM_ok
  simp only [checkM, Bool.and_eq_true] at hc0
  have hc := all2_get 8 128 (fun j i => gt (symRun segM initM) j i = some (EM j i)) hc0.1
  have hc2 := hc0.2
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc2
  have htv : ∀ r, r < 8 → ∀ j', j' < 8 → ∀ idx, idx < 16 →
      ev V env (tvar j' idx r) = ((T r).getD idx 0).getLsbD j' := by
    intro r hr j' hj' idx hidx
    have hl := sboxRegs_lt j' hj'
    have hq := qmap_lt idx hidx
    unfold tvar
    rw [ev_var V env _ _ (by omega) (by omega), h j' hj' (qmap idx) hq r hr, qmap_qmap idx hidx]
  refine ⟨?_, ?_⟩
  · intro j hj p hp r hr
    rw [stdRegs_getD j hj]
    rw [sound_get V env _ _ hS' _ _ _ (hc j hj (8 * p + r) (by omega))]
    have e1 : (8 * p + r) / 8 = p := by omega
    have e2 : (8 * p + r) % 8 = r := by omega
    have hq := qmap_lt p hp
    have hix : ∀ k, 4 * (qmap p / 4) + (qmap p % 4 + k) % 4 < 16 := fun k => by omega
    simp only [EM, e1, e2, ev_xor, xtF, ev_if]
    show _ = ((mixColumns (T r)).getD (qmap p) 0).getLsbD j
    rw [getD_mixColumns _ _ hq]
    simp only [BitVec.getLsbD_xor, xtimes_bit _ j hj]
    simp only [htv r hr _ hj _ (hix _), htv r hr 7 (by omega) _ (hix _)]
    by_cases h1 : 1 ≤ j
    · simp only [h1, if_true, htv r hr (j - 1) (by omega) _ (hix _)]
    · simp only [h1, if_false]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [sound_get V env _ _ hS' _ _ _ (hc2 i hi)]
    have := ev_env V env 0 i (by omega) hi
    simpa using this

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathS
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # `layerS_pf`: the S-box gates, by truth tables

`segS` only uses bitwise operations, so at every bit position the registers are Boolean
functions of the eight input bits at that position; we track them as 256-bit truth tables. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem tget_set (S : TSt) (d n : Nat) (o : Option Nat) (f : Nat) (h : tget (S.set d o) n = some f) :
    (n = d ∧ o = some f) ∨ (n ≠ d ∧ tget S n = some f) := by
  unfold tget at h ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
  by_cases hnd : n = d
  · subst hnd
    left
    refine ⟨rfl, ?_⟩
    by_cases hl : n < S.length
    · simpa [hl] using h
    · simp [hl] at h
  · right
    refine ⟨hnd, ?_⟩
    simpa [Ne.symm hnd] using h

theorem tsound_set (x i : Nat) (S : TSt) (V : VF) (hS : TSound x i S V) (d : Nat) (o : Option Nat)
    (v : BitVec 128) (ho : ∀ f, o = some f → v.getLsbD i = f.testBit x) :
    TSound x i (S.set d o) (upd V d v) := by
  intro n f h
  rcases tget_set S d n o f h with ⟨rfl, h2⟩ | ⟨hnd, h2⟩
  · simp only [upd, if_true]; exact ho f h2
  · simp only [upd, hnd, if_false]; exact hS n f h2

theorem tOp_sound (x i : Nat) (S : TSt) (V : VF) (hS : TSound x i S V) (env : Nat → BitVec 128)
    (op : VOp) : TSound x i (tOp S op) (op.run env V) := by
  cases op with
  | eor d n m =>
    refine tsound_set x i S V hS d _ _ ?_
    intro f h
    rcases e1 : tget S n with _ | a <;> rcases e2 : tget S m with _ | b <;>
      simp only [e1, e2, o2, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [BitVec.getLsbD_xor, hS n a e1, hS m b e2, Nat.testBit_xor]
  | and_ d n m =>
    refine tsound_set x i S V hS d _ _ ?_
    intro f h
    rcases e1 : tget S n with _ | a <;> rcases e2 : tget S m with _ | b <;>
      simp only [e1, e2, o2, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [BitVec.getLsbD_and, hS n a e1, hS m b e2, Nat.testBit_and]
  | orr d n m =>
    refine tsound_set x i S V hS d _ _ ?_
    intro f h
    rcases e1 : tget S n with _ | a <;> rcases e2 : tget S m with _ | b <;>
      simp only [e1, e2, o2, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [BitVec.getLsbD_or, hS n a e1, hS m b e2, Nat.testBit_or]
  | bsl d n m =>
    refine tsound_set x i S V hS d _ _ ?_
    intro f h
    rcases e0 : tget S d with _ | c <;> rcases e1 : tget S n with _ | a <;>
      rcases e2 : tget S m with _ | b <;>
      simp only [e0, e1, e2, o3, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [vbsl, BitVec.getLsbD_xor, BitVec.getLsbD_and, hS d c e0, hS n a e1, hS m b e2,
      Nat.testBit_xor, Nat.testBit_and]
  | tbl d n m => exact tsound_set x i S V hS d none _ (by simp)
  | ext d n m k => exact tsound_set x i S V hS d none _ (by simp)
  | ushr d n k => exact tsound_set x i S V hS d none _ (by simp)
  | shl d n k => exact tsound_set x i S V hS d none _ (by simp)
  | movi d b => exact tsound_set x i S V hS d none _ (by simp)
  | ld d j => exact tsound_set x i S V hS d none _ (by simp)

theorem tRun_sound (x i : Nat) (ops : List VOp) (S : TSt) (V : VF) (hS : TSound x i S V)
    (env : Nat → BitVec 128) : TSound x i (tRun ops S) (runOps env ops V) := by
  induction ops generalizing S V with
  | nil => exact hS
  | cons op ops ih => exact ih _ _ (tOp_sound x i S V hS env op)

theorem ttv_spec : ∀ j, j < 8 → ∀ x, x < 256 → (ttv j).testBit x = x.testBit j := by
  decide +kernel

theorem ttS_spec : ∀ j, j < 8 → ∀ x, x < 256 →
    (ttS j).testBit x = (sbox (BitVec.ofNat 8 x) ^^^ 0x63#8).getLsbD j := by
  decide +kernel

theorem checkS_ok : ((List.range 8).all fun j =>
    decide (tget (tRun segS initT) (sboxRegs.getD j 0) = some (ttS j))) = true := by
  decide +kernel

theorem getD_x63_subBytes (s : List (BitVec 8)) (k : Nat) :
    (x63 (subBytes s)).getD k 0 = sbox (s.getD k 0) ^^^ 0x63#8 := by
  by_cases hk : k < s.length
  · rw [getD_x63 _ _ (by simp [subBytes, hk])]
    simp [subBytes, List.getD_eq_getElem?_getD, hk]
  · have h1 : (x63 (subBytes s)).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [x63, subBytes]; omega)]; rfl
    have h2 : s.getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]; decide

theorem layerS_pf (π : Nat → Nat) (V : VF) (S : Nat → List (BitVec 8)) (env : Nat → BitVec 128)
    (h : Rep π stdRegs V S) :
    Rep π sboxRegs (runOps env segS V) (fun r => x63 (subBytes (S r))) := by
  intro j hj p hp r hr
  let byte := (S r).getD (π p) 0
  have hT : TSound byte.toNat (8 * p + r) initT V := by
    intro n f hf
    unfold tget initT at hf
    by_cases hn : n < 8
    · have e : ((List.range 32).map fun n => if n < 8 then some (ttv n) else none).getD n none
          = some (ttv n) := by
        rw [List.getD_eq_getElem?_getD]; simp [hn, show n < 32 by omega]
      rw [e, Option.some.injEq] at hf
      subst hf
      have := h n hn p hp r hr
      rw [stdRegs_getD n hn] at this
      rw [this, ttv_spec n hn _ (BitVec.isLt byte)]
      rfl
    · have e : ((List.range 32).map fun n => if n < 8 then some (ttv n) else none).getD n none
          = none := by
        rw [List.getD_eq_getElem?_getD]
        by_cases h32 : n < 32
        · simp [hn, h32]
        · rw [List.getElem?_eq_none (by simp; omega)]; rfl
      rw [e] at hf; simp at hf
  have hR := tRun_sound _ _ segS initT V hT env
  have hc := checkS_ok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  rw [hR _ _ (hc j hj), ttS_spec j hj _ (BitVec.isLt byte), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  show _ = ((x63 (subBytes (S r))).getD (π p) 0).getLsbD j
  rw [getD_x63_subBytes]

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathE
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # `e8run_correct_pf`: assembling the layers into FIPS 197 `cipher` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## Byte-list algebra -/

theorem length_mixColumns (s : List (BitVec 8)) : (mixColumns s).length = 16 := by
  simp [mixColumns]

theorem length_subBytes (s : List (BitVec 8)) : (subBytes s).length = s.length := by
  simp [subBytes]

theorem getD_subBytes (s : List (BitVec 8)) (k : Nat) (hk : k < s.length) :
    (subBytes s).getD k 0 = sbox (s.getD k 0) := by
  simp [subBytes, List.getD_eq_getElem?_getD, hk]

theorem xtimes_xor (a b : BitVec 8) : xtimes (a ^^^ b) = xtimes a ^^^ xtimes b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_xor, xtimes_bit _ _ hj, xtimes_bit _ _ hj, xtimes_bit _ _ hj]
  simp only [BitVec.getLsbD_xor]
  split_ifs <;>
    (generalize a.getLsbD (j - 1) = x1; generalize a.getLsbD 7 = x2;
     generalize b.getLsbD (j - 1) = y1; generalize b.getLsbD 7 = y2;
     revert x1 x2 y1 y2; decide)

theorem mcByte_const (a0 a1 a2 a3 c : BitVec 8) :
    xtimes (a0 ^^^ c) ^^^ (xtimes (a1 ^^^ c) ^^^ (a1 ^^^ c)) ^^^ (a2 ^^^ c) ^^^ (a3 ^^^ c) =
      (xtimes a0 ^^^ (xtimes a1 ^^^ a1) ^^^ a2 ^^^ a3) ^^^ c := by
  rw [xtimes_xor, xtimes_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp only [BitVec.getLsbD_xor]
  generalize (xtimes a0).getLsbD j = x0
  generalize (xtimes a1).getLsbD j = x1
  generalize (xtimes c).getLsbD j = xc
  generalize a1.getLsbD j = y1
  generalize a2.getLsbD j = y2
  generalize a3.getLsbD j = y3
  generalize c.getLsbD j = z
  revert x0 x1 xc y1 y2 y3 z; decide

theorem mc_x63 (s : List (BitVec 8)) (hs : s.length = 16) :
    mixColumns (x63 s) = x63 (mixColumns s) := by
  apply list_ext16 _ _ (length_mixColumns _) (by rw [length_x63, length_mixColumns])
  intro q hq
  rw [getD_mixColumns _ _ hq, getD_x63 _ _ (by rw [length_mixColumns]; exact hq),
    getD_mixColumns _ _ hq]
  have hix : ∀ k, 4 * (q / 4) + (q % 4 + k) % 4 < s.length := fun k => by rw [hs]; omega
  simp only [getD_x63 _ _ (hix _)]
  exact mcByte_const _ _ _ _ _

theorem sub_shR (s : List (BitVec 8)) (hs : s.length = 16) :
    subBytes (shiftRows s) = shiftRows (subBytes s) := by
  apply list_ext16 _ _ (by rw [length_subBytes, length_shiftRows]) (length_shiftRows _)
  intro q hq
  rw [getD_subBytes _ _ (by rw [length_shiftRows]; exact hq), getD_shiftRows _ _ hq,
    getD_shiftRows _ _ hq, getD_subBytes _ _ (by rw [hs]; exact srIdx_lt q)]

theorem xor_x63 (a b : List (BitVec 8)) : xorBytes (x63 a) (x63 b) = xorBytes a b := by
  induction a generalizing b with
  | nil => simp [xorBytes, x63]
  | cons x a ih =>
    cases b with
    | nil => simp [xorBytes, x63]
    | cons y b =>
      have := ih b
      simp only [xorBytes, x63, List.map_cons, List.zipWith_cons_cons] at this ⊢
      rw [this]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      simp only [BitVec.getLsbD_xor]
      generalize x.getLsbD j = u; generalize y.getLsbD j = v
      generalize (0x63#8 : BitVec 8).getLsbD j = w
      revert u v w; decide

theorem round_alg (s k : List (BitVec 8)) (hs : s.length = 16) :
    xorBytes (mixColumns (x63 (subBytes (shiftRows s)))) (x63 k) =
      xorBytes (mixColumns (shiftRows (subBytes s))) k := by
  rw [mc_x63 _ (by rw [length_subBytes, length_shiftRows]), xor_x63, sub_shR s hs]

/-! ## FIPS 197 `cipher` as a recursion -/

/-! ## Register-file bookkeeping -/

theorem rep_congr (π : Nat → Nat) (regs : List Nat) (V : VF) (S S' : Nat → List (BitVec 8))
    (h : Rep π regs V S) (hS : ∀ r, r < 8 → S r = S' r) : Rep π regs V S' := by
  intro j hj p hp r hr
  rw [← hS r hr]
  exact h j hj p hp r hr

theorem rep_upd28 (π : Nat → Nat) (V : VF) (S : Nat → List (BitVec 8)) (x : BitVec 128)
    (h : Rep π stdRegs V S) : Rep π stdRegs (upd V 28 x) S := by
  intro j hj p hp r hr
  have := h j hj p hp r hr
  rw [stdRegs_getD j hj] at this ⊢
  simp only [upd, show j ≠ 28 by omega, if_false]
  exact this

/-- The last round of the loop (`v28 := SRM0`). -/
theorem rnd_last_bs_oai (K : Nat → Nat → BitVec 128) (nr i : Nat) (V : VF) (s : Nat → List (BitVec 8))
    (hs : ∀ r, r < 8 → (s r).length = 16) (k : List (BitVec 8)) (hk : k.length = 16)
    (hK : K i = fun j => kplane (rv32 (vOfBytes k)) j) (hi : i + 1 = nr)
    (h : Rep qmap sboxRegs V (fun r => x63 (subBytes (shiftRows (s r))))) :
    Rep id sboxRegs (rnd K cSR cSRM0 nr V i)
      (fun r => x63 (subBytes (shiftRows (xorBytes (mixColumns (shiftRows (subBytes (s r)))) k)))) := by
  unfold rnd
  simp only [hi, if_true, hK]
  have hT : ∀ r, r < 8 → (x63 (subBytes (shiftRows (s r)))).length = 16 := fun r _ => by
    rw [length_x63, length_subBytes, length_shiftRows]
  obtain ⟨hM, _⟩ := layerM_pf V _ hT cSR h
  have hK' := layerKL_pf _ _ (fun r _ => length_mixColumns _) k hk (rep_upd28 _ _ _ cSRM0 hM)
    (by simp [upd])
  have hS := layerS_pf id _ _ (fun _ => 0) hK'
  refine rep_congr _ _ _ _ _ hS ?_
  intro r hr
  rw [round_alg _ _ (hs r hr)]

/-! ## The result -/

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.rnd_last_bs_oai := @AesGcmDebianAll.Bs.rnd_last_bs_oai
