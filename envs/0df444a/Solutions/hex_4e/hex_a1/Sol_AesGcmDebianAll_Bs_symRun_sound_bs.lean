-- Prove2me | solution 1 for AesGcmDebianAll.Bs.symRun_sound_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:43.535715+00:00
-- url     : https://prove2.me/submissions/907d062d-4882-4f4d-b830-efc415dd0ab6

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001
import Theorems.hex_d6.hex_e6.Thm_AesGcmDebianAll_Bs_ev_env_bs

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

/-- Byte value from its bits. -/
theorem byte_toNat (y : BitVec 8) : y.toNat =
    (y.getLsbD 0).toNat + 2 * (y.getLsbD 1).toNat + 4 * (y.getLsbD 2).toNat +
    8 * (y.getLsbD 3).toNat + 16 * (y.getLsbD 4).toNat + 32 * (y.getLsbD 5).toNat +
    64 * (y.getLsbD 6).toNat + 128 * (y.getLsbD 7).toNat := by
  revert y; decide

/-! ## Byte lists -/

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
      rw [ev_env_bs V0 env j i hj hi]
    · simp at h

theorem symRun_sound_bs_oai (V0 : VF) (env : Nat → BitVec 128) (ops : List VOp) (S : SSt) (V : VF)
    (hS : Sound V0 env S V) : Sound V0 env (symRun ops S) (runOps env ops V) := by
  induction ops generalizing S V with
  | nil => exact hS
  | cons op ops ih =>
    exact ih _ _ (symOp_sound V0 env S V hS op)

/-! ## Initial states -/

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.symRun_sound_bs_oai := @AesGcmDebianAll.Bs.symRun_sound_bs_oai
