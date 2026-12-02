-- Prove2me | solution 1 for AesGcmDebianAll.Bs.e8run_correct_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:05.522856+00:00
-- url     : https://prove2.me/submissions/b5e42a51-0870-4630-a135-86dd36c931c9

import Mathlib.Tactic.IntervalCases
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_97.hex_06.Def_BsD002
import Theorems.hex_e4.hex_49.Thm_AesGcmDebianAll_Bs_layerA_pf_bs
import Theorems.hex_08.hex_32.Thm_AesGcmDebianAll_Bs_layerL_pf_bs
import Theorems.hex_5a.hex_57.Thm_AesGcmDebianAll_Bs_list_ext16_bs
import Theorems.hex_6a.hex_96.Thm_AesGcmDebianAll_Bs_rnd_last_bs
import Theorems.hex_29.hex_da.Thm_AesGcmDebianAll_Bs_rnd_mid_bs

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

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

theorem getD_leBytes (v : BitVec 128) (q : Nat) (hq : q < 16) :
    (leBytes 16 v).getD q 0 = v.extractLsb' (8 * q) 8 := by
  unfold leBytes
  rw [List.getD_eq_getElem?_getD]
  simp [hq]

theorem length_leBytes (v : BitVec 128) : (leBytes 16 v).length = 16 := by
  simp [leBytes]

/-! ## Byte lists -/

theorem length_xorBytes (a b : List (BitVec 8)) :
    (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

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
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathGlue
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # Small facts used to read the symbolic checks back -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem stdRegs_getD (j : Nat) (hj : j < 8) : stdRegs.getD j 0 = j := by
  interval_cases j <;> rfl

theorem getD_x63 (s : List (BitVec 8)) (i : Nat) (hi : i < s.length) :
    (x63 s).getD i 0 = s.getD i 0 ^^^ 0x63#8 := by
  unfold x63
  simp [List.getD_eq_getElem?_getD, hi]

theorem length_x63 (s : List (BitVec 8)) : (x63 s).length = s.length := by simp [x63]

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
-- module Solutions.AesGcmDebianAllBsC.CaesMath.KeyMath
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

end AesGcmDebianAll.CaesKey
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathE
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

theorem sub_shR (s : List (BitVec 8)) (hs : s.length = 16) :
    subBytes (shiftRows s) = shiftRows (subBytes s) := by
  apply list_ext16_bs _ _ (by rw [length_subBytes, length_shiftRows]) (length_shiftRows _)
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

theorem bytesOf_kl (l : List (BitVec 8)) (hl : l.length = 16) :
    bytesOf (vOfBytes l ^^^ rep8 0x63#8) = x63 l := by
  apply list_ext16_bs _ _ (length_leBytes _) (by rw [length_x63, hl])
  intro q hq
  rw [getD_leBytes _ _ hq, getD_x63 _ _ (by rw [hl]; exact hq)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    getLsbD_vOfBytes _ _ _ hj (by omega), getLsbD_rep8 _ _ (by omega)]
  have : (8 * q + j) % 8 = j := by omega
  simp [hj, this]

/-! ## FIPS 197 `cipher` as a recursion -/

theorem foldl_fst (key b : List (BitVec 8)) (n : Nat) :
    (List.range n).foldl (fun s j => xorBytes (mixColumns (shiftRows (subBytes s))) (rk key (j + 1)))
      (fst key b 0) = fst key b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem encrypt_eq (key b : List (BitVec 8)) :
    encrypt key b = xorBytes (shiftRows (subBytes (fst key b (rounds key.length - 1))))
      (rk key (rounds key.length)) := by
  unfold encrypt cipher
  simp only []
  rw [← foldl_fst]
  rfl

/-! ## Register-file bookkeeping -/

theorem rep_congr (π : Nat → Nat) (regs : List Nat) (V : VF) (S S' : Nat → List (BitVec 8))
    (h : Rep π regs V S) (hS : ∀ r, r < 8 → S r = S' r) : Rep π regs V S' := by
  intro j hj p hp r hr
  rw [← hS r hr]
  exact h j hj p hp r hr

/-! ## The result -/

theorem e8run_correct_pf (key : List (BitVec 8)) (hkey : KeyLenOk key.length)
    (b : Nat → List (BitVec 8)) (hb : ∀ r, r < 8 → (b r).length = 16) (V : VF)
    (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes (rk key 0)))
    (h9 : V 9 = cM0SR) :
    ∀ r, r < 8 →
      bytesOf (e8run (rounds key.length) V (fun i j => kplane (rv32 (vOfBytes (rk key i))) j)
        cSR cSRM0 (vOfBytes (rk key (rounds key.length)) ^^^ rep8 0x63#8) (outReg r)) =
        encrypt key (b r) := by
  have hek := AesGcmDebianAll.CaesKey.expandedKey_length key hkey
  have hnr : 10 ≤ rounds key.length := by
    unfold rounds; rcases hkey with h | h | h <;> omega
  have hrk : ∀ i, i ≤ rounds key.length → (rk key i).length = 16 := by
    intro i hi
    unfold rk
    rw [List.length_take, List.length_drop, hek]
    unfold rounds at hi
    omega
  have hfl : ∀ m r, r < 8 → m ≤ rounds key.length → (fst key (b r) m).length = 16 := by
    intro m r hr hm
    cases m with
    | zero => simp [fst, length_xorBytes, hb r hr, hrk 0 (by omega)]
    | succ m => simp [fst, length_xorBytes, length_mixColumns, hrk (m + 1) hm]
  set nr := rounds key.length with hnrdef
  let K : Nat → Nat → BitVec 128 := fun i j => kplane (rv32 (vOfBytes (rk key i))) j
  have hA := layerA_pf_bs V b (rk key 0) hb (hrk 0 (by omega)) hV h8 h9 (fun _ => 0)
  have hS1 := layerS_pf qmap _ _ (fun _ => 0) hA
  have hS1' : Rep qmap sboxRegs (runOps (fun _ => 0) segS (runOps (fun _ => 0) segA V))
      (fun r => x63 (subBytes (shiftRows (fst key (b r) 0)))) :=
    rep_congr _ _ _ _ _ hS1 (fun r _ => by rw [fst])
  have hloop : ∀ m, m ≤ nr - 2 →
      Rep qmap sboxRegs ((List.range' 1 m).foldl (rnd K cSR cSRM0 nr)
        (runOps (fun _ => 0) segS (runOps (fun _ => 0) segA V)))
        (fun r => x63 (subBytes (shiftRows (fst key (b r) m)))) := by
    intro m
    induction m with
    | zero => intro _; exact hS1'
    | succ m ih =>
      intro hm
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
      have := rnd_mid_bs K nr (1 + m) _ (fun r => fst key (b r) m)
        (fun r hr => hfl m r hr (by omega)) (rk key (1 + m)) (hrk _ (by omega)) rfl (by omega)
        (ih (by omega))
      refine rep_congr _ _ _ _ _ this (fun r _ => ?_)
      rw [show 1 + m = m + 1 by omega, fst]
  have hlast := rnd_last_bs K nr (nr - 1) _ (fun r => fst key (b r) (nr - 2))
    (fun r hr => hfl _ r hr (by omega)) (rk key (nr - 1)) (hrk _ (by omega)) rfl (by omega)
    (hloop (nr - 2) le_rfl)
  have hsplit : List.range' 1 (nr - 1) = List.range' 1 (nr - 2) ++ [nr - 1] := by
    rw [show nr - 1 = (nr - 2) + 1 by omega, List.range'_concat]
    congr 2; omega
  have hfinal : Rep id sboxRegs ((List.range' 1 (nr - 1)).foldl (rnd K cSR cSRM0 nr)
      (runOps (fun _ => 0) segS (runOps (fun _ => 0) segA V)))
      (fun r => x63 (subBytes (shiftRows (fst key (b r) (nr - 1))))) := by
    rw [hsplit, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine rep_congr _ _ _ _ _ hlast ?_
    intro r _
    rw [show nr - 1 = (nr - 2) + 1 by omega]
    rfl
  have hT : ∀ r, r < 8 → (x63 (subBytes (shiftRows (fst key (b r) (nr - 1))))).length = 16 :=
    fun r _ => by rw [length_x63, length_subBytes, length_shiftRows]
  intro r hr
  have hL := layerL_pf_bs _ _ hT (vOfBytes (rk key nr) ^^^ rep8 0x63#8) hfinal r hr
  unfold e8run
  rw [hL, bytesOf_kl _ (hrk nr le_rfl), xor_x63, sub_shR _ (hfl _ r hr (by omega)), encrypt_eq]

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.Math
/-! # `e8run` computes AES on eight blocks (the Blueprint `MathBP.lean`, proved)

The definitions `qmap`, `stdRegs`, `sboxRegs`, `Rep`, `x63` are those of `MathBP.lean`, repeated
verbatim in `MathDefs.lean`.  Proofs: `MathA` (entry), `MathS` (S-box, truth tables), `MathK`
(round key + ShiftRows), `MathM` (MixColumns), `MathL` (exit), all via the symbolic linear
evaluator of `MathLin`; `MathE` assembles them into FIPS 197 `cipher`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## The layers -/

/-! ## The result -/

/-- `_bsaes_encrypt8_alt`'s model computes FIPS 197 AES on the eight blocks: inputs in `v0`-`v7`
in `REV32` form, the round-0 key in `v8` (`REV32` form), M0SR in `v9`; the bit-sliced round keys
of `kplane` for rounds `1 … nr-1`; the last round key `⊕ 0x63` as `kl`. -/
theorem e8run_correct_bs_oai (key : List (BitVec 8)) (hkey : KeyLenOk key.length)
    (b : Nat → List (BitVec 8)) (hb : ∀ r, r < 8 → (b r).length = 16) (V : VF)
    (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes (rk key 0)))
    (h9 : V 9 = cM0SR) :
    ∀ r, r < 8 →
      bytesOf (e8run (rounds key.length) V (fun i j => kplane (rv32 (vOfBytes (rk key i))) j)
        cSR cSRM0 (vOfBytes (rk key (rounds key.length)) ^^^ rep8 0x63#8) (outReg r)) =
        encrypt key (b r) := by
  exact e8run_correct_pf key hkey b hb V hV h8 h9

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.e8run_correct_bs_oai := @AesGcmDebianAll.Bs.e8run_correct_bs_oai
