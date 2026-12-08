-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_bulk_signed_boolean_evaluator
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T10:46:41.767336+00:00
-- url     : https://prove2.me/submissions/a5e1f7ef-7b8f-4b23-bb62-4f9ba830ef8f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit

import Theorems.hex_60.hex_f6.Thm_QuantumLTF_Membership_Supplement_qht_bulk_fixed_point_trace
import Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
import Theorems.hex_d2.hex_d2.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_div
import Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
open QAlgorithms QuantumLTF.Membership.Supplement
set_option autoImplicit false
open QAlgorithms
set_option autoImplicit false
namespace HermiteWordCircuit
namespace Prefix
/-- XOR constructed from four gates over the platform's basis. -/
def xor {n : ℕ} (P : Prefix n) (a b : Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × Wire Q :=
  let P₁ := P.append .and a b
  let L₁ := P.lift .and a b
  let c := P.last .and a b
  let P₂ := P₁.append .or (L₁ a) (L₁ b)
  let L₂ := P₁.lift .or (L₁ a) (L₁ b)
  let d := P₁.last .or (L₁ a) (L₁ b)
  let P₃ := P₂.append .not (L₂ c) (L₂ c)
  let L₃ := P₂.lift .not (L₂ c) (L₂ c)
  let e := P₂.last .not (L₂ c) (L₂ c)
  let P₄ := P₃.append .and (L₃ d) e
  let L₄ := P₃.lift .and (L₃ d) e
  ⟨P₄, L₄ ∘ L₃ ∘ L₂ ∘ L₁, P₃.last .and (L₃ d) e⟩

theorem xor_size {n : ℕ} (P : Prefix n) (a b : Wire P) :
    (P.xor a b).1.gates.length = P.gates.length+4 := by
  simp only [xor,append_length]

@[simp] theorem xor_lift_bit {n : ℕ} (P : Prefix n) (a b w : Wire P)
    (input : Fin n → Bool) :
    (P.xor a b).1.bit input ((P.xor a b).2.1 w) = P.bit input w := by
  simp [xor]

@[simp] theorem xor_bit {n : ℕ} (P : Prefix n) (a b : Wire P) (input : Fin n → Bool) :
    (P.xor a b).1.bit input (P.xor a b).2.2 = Bool.xor (P.bit input a) (P.bit input b) := by
  simp only [Prefix.xor,last_bit,lift_bit]
  cases P.bit input a <;> cases P.bit input b <;> decide

/-- A ripple-adder cell with explicit carry and sum output wires. -/
def fullAdd {n : ℕ} (P : Prefix n) (a b c : Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Wire Q × Wire Q) :=
  let T := P.xor a b
  let Q := T.1
  let e := T.2.1
  let x := T.2.2
  let S := Q.xor x (e c)
  let R := S.1
  let f := S.2.1
  let s := S.2.2
  let R₁ := R.append .and (f (e a)) (f (e b))
  let L₁ := R.lift .and (f (e a)) (f (e b))
  let ab := R.last .and (f (e a)) (f (e b))
  let R₂ := R₁.append .and (L₁ (f x)) (L₁ (f (e c)))
  let L₂ := R₁.lift .and (L₁ (f x)) (L₁ (f (e c)))
  let xc := R₁.last .and (L₁ (f x)) (L₁ (f (e c)))
  let R₃ := R₂.append .or (L₂ ab) xc
  let L₃ := R₂.lift .or (L₂ ab) xc
  ⟨R₃, L₃ ∘ L₂ ∘ L₁ ∘ f ∘ e, L₃ (L₂ (L₁ s)), R₂.last .or (L₂ ab) xc⟩

theorem fullAdd_size {n : ℕ} (P : Prefix n) (a b c : Wire P) :
    (P.fullAdd a b c).1.gates.length = P.gates.length+11 := by
  simp only [fullAdd,append_length,xor_size]

@[simp] theorem fullAdd_lift_bit {n : ℕ} (P : Prefix n) (a b c w : Wire P)
    (input : Fin n → Bool) :
    (P.fullAdd a b c).1.bit input ((P.fullAdd a b c).2.1 w) = P.bit input w := by
  simp [fullAdd]

theorem fullAdd_correct {n : ℕ} (P : Prefix n) (a b c : Wire P)
    (input : Fin n → Bool) :
    let T := P.fullAdd a b c
    digit (T.1.bit input T.2.2.1)+2*digit (T.1.bit input T.2.2.2) =
      digit (P.bit input a)+digit (P.bit input b)+digit (P.bit input c) := by
  simp only [fullAdd,last_bit,lift_bit,xor_bit,xor_lift_bit]
  cases P.bit input a <;> cases P.bit input b <;> cases P.bit input c <;> decide

/-- Ripple-carry addition, with low-order digits first. -/
def ripple {n : ℕ} (P : Prefix n) (c : Wire P) {m : ℕ}
    (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0,c⟩
  | m+1 =>
      let S := P.fullAdd (a 0) (b 0) c
      let e := S.2.1
      let R := S.1.ripple S.2.2.2 (fun i : Fin m => e (a i.succ)) (fun i => e (b i.succ))
      let f := R.2.1
      ⟨R.1,f ∘ e,Fin.cons (f S.2.2.1) R.2.2.1,R.2.2.2⟩
termination_by m

theorem ripple_size {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P) :
    (P.ripple c a b).1.gates.length = P.gates.length+11*m := by
  induction m generalizing P with
  | zero => rw [ripple]; rfl
  | succ m ih => rw [ripple,ih,fullAdd_size]; omega

@[simp] theorem ripple_lift_bit {n m : ℕ} (P : Prefix n) (c w : Wire P) (a b : Fin m → Wire P)
    (input : Fin n → Bool) : (P.ripple c a b).1.bit input ((P.ripple c a b).2.1 w) = P.bit input w := by
  induction m generalizing P with
  | zero => rw [ripple]; rfl
  | succ m ih => rw [ripple]; simp only [Function.comp_apply,ih,fullAdd_lift_bit]



theorem ripple_correct {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P)
    (input : Fin n → Bool) :
    let T := P.ripple c a b
    valueLE (T.1.bit input ∘ T.2.2.1)+2^m*digit (T.1.bit input T.2.2.2) =
      valueLE (P.bit input ∘ a)+valueLE (P.bit input ∘ b)+digit (P.bit input c) := by
  induction m generalizing P with
  | zero => rw [ripple]; simp [valueLE]
  | succ m ih =>
      rw [ripple]
      let S := P.fullAdd (a 0) (b 0) c
      let e := S.2.1
      let a' : Fin m → Wire S.1 := fun i => e (a i.succ)
      let b' : Fin m → Wire S.1 := fun i => e (b i.succ)
      let T := S.1.ripple S.2.2.2 a' b'
      have h := ih S.1 S.2.2.2 a' b'
      have hf := fullAdd_correct P (a 0) (b 0) c input
      change digit (S.1.bit input S.2.2.1)+2*digit (S.1.bit input S.2.2.2) = _ at hf
      change valueLE (T.1.bit input ∘ T.2.2.1)+2^m*digit (T.1.bit input T.2.2.2) =
        valueLE (S.1.bit input ∘ a')+valueLE (S.1.bit input ∘ b')+digit (S.1.bit input S.2.2.2) at h
      have ha : S.1.bit input ∘ a' = fun i => P.bit input (a i.succ) := by
        funext i; simp [a',e,S]
      have hb : S.1.bit input ∘ b' = fun i => P.bit input (b i.succ) := by
        funext i; simp [b',e,S]
      rw [ha,hb] at h
      change valueLE (T.1.bit input ∘ (Fin.cons (T.2.1 S.2.2.1) T.2.2.1)) +
        2^(m+1)*digit (T.1.bit input T.2.2.2) = _
      simp only [valueLE,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,pow_succ]
      rw [ripple_lift_bit]
      change valueLE (fun i => T.1.bit input (T.2.2.1 i)) +
        2^m*digit (T.1.bit input T.2.2.2) = _ at h
      rw [show 2^m*2*digit (T.1.bit input T.2.2.2) =
        2*(2^m*digit (T.1.bit input T.2.2.2)) by ring]
      omega

/-- The comparison processes a fixed threshold from low to high bits. -/
def compareConst {n : ℕ} (P : Prefix n) (yes : Wire P) {m : ℕ}
    (a : Fin m → Wire P) (t : Fin m → Bool) :
    Σ Q : Prefix n, (Wire P → Wire Q) × Wire Q :=
  match m with
  | 0 => ⟨P,id,yes⟩
  | m+1 =>
      let S := P.compareConst yes (fun j : Fin m => a j.succ) (fun j : Fin m => t j.succ)
      let e := S.2.1
      let g := if t 0 then BoolOp.and else BoolOp.or
      let Q := S.1.append g (e (a 0)) S.2.2
      ⟨Q, S.1.lift g (e (a 0)) S.2.2 ∘ e, S.1.last g (e (a 0)) S.2.2⟩
termination_by m

theorem compareConst_size {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) :
    (P.compareConst yes a t).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [compareConst]; rfl
  | succ m ih => rw [compareConst,append_length,ih]; omega

@[simp] theorem compareConst_lift_bit {n m : ℕ} (P : Prefix n) (yes w : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) (input : Fin n → Bool) :
    (P.compareConst yes a t).1.bit input ((P.compareConst yes a t).2.1 w) = P.bit input w := by
  induction m with
  | zero => rw [compareConst]; rfl
  | succ m ih => rw [compareConst]; simp only [Function.comp_apply,lift_bit,ih]

def valueBE : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m+1, w => 2^m*digit (w 0)+valueBE (fun i : Fin m => w i.succ)

theorem valueBE_limit {m : ℕ} (w : Fin m → Bool) : valueBE w < 2^m := by
  induction m with
  | zero => simp [valueBE]
  | succ m ih =>
      have H := ih (fun i : Fin m => w i.succ)
      simp only [valueBE,pow_succ]
      cases w 0 <;> simp [digit] <;> omega

theorem compareConst_correct {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) (input : Fin n → Bool)
    (hyes : P.bit input yes = true) :
    let T := P.compareConst yes a t
    T.1.bit input T.2.2 = decide (valueBE t ≤ valueBE (P.bit input ∘ a)) := by
  induction m with
  | zero => rw [compareConst]; simpa [valueBE] using hyes
  | succ m ih =>
      rw [compareConst]
      let a' : Fin m → Wire P := fun i => a i.succ
      let t' : Fin m → Bool := fun i => t i.succ
      have h := ih a' t'
      have hs := valueBE_limit t'
      have hw := valueBE_limit (P.bit input ∘ a')
      have goal :
          (match (if t 0 then BoolOp.and else BoolOp.or) with
          | .and => P.bit input (a 0) && decide (valueBE t' ≤ valueBE (P.bit input ∘ a'))
          | .or => P.bit input (a 0) || decide (valueBE t' ≤ valueBE (P.bit input ∘ a'))
          | .not => !P.bit input (a 0)) =
            decide (valueBE t ≤ valueBE (P.bit input ∘ a)) := by
        change _ = decide (2^m*digit (t 0)+valueBE t' ≤
          2^m*digit (P.bit input (a 0))+valueBE (P.bit input ∘ a'))
        cases t 0 <;> cases P.bit input (a 0) <;> simp [digit] <;> omega
      simp only [last_bit, compareConst_lift_bit]
      rw [show (P.compareConst yes a' t').1.bit input (P.compareConst yes a' t').2.2 =
        decide (valueBE t' ≤ valueBE (P.bit input ∘ a')) from h]
      exact goal

/-- Mask a word by copying one Boolean control into bitwise AND gates. -/
def mask {n : ℕ} (P : Prefix n) (c : Wire P) {m : ℕ} (a : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0⟩
  | m+1 =>
      let S := P.mask c (fun j : Fin m => a j.succ)
      let e := S.2.1
      let Q := S.1.append .and (e c) (e (a 0))
      let f := S.1.lift .and (e c) (e (a 0))
      ⟨Q, f ∘ e, Fin.cons (S.1.last .and (e c) (e (a 0))) (f ∘ S.2.2)⟩
termination_by m

theorem mask_size {n m : ℕ} (P : Prefix n) (c : Wire P) (a : Fin m → Wire P) :
    (P.mask c a).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [mask]; rfl
  | succ m ih => rw [mask,append_length,ih]; omega

@[simp] theorem mask_lift {n m : ℕ} (P : Prefix n) (c w : Wire P) (a : Fin m → Wire P)
    (x : Fin n → Bool) : (P.mask c a).1.bit x ((P.mask c a).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [mask]; rfl
  | succ m ih => rw [mask]; simp only [Function.comp_apply,lift_bit,ih]

theorem mask_correct {n m : ℕ} (P : Prefix n) (c : Wire P) (a : Fin m → Wire P)
    (x : Fin n → Bool) (j : Fin m) :
    (P.mask c a).1.bit x ((P.mask c a).2.2 j) = (P.bit x c && P.bit x (a j)) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [mask]; simp only [Fin.cons_zero,last_bit,mask_lift]
      · rw [mask]; simp only [Fin.cons_succ,Function.comp_apply,lift_bit,ih]

theorem valueLE_limit {m : ℕ} (w : Fin m → Bool) : valueLE w < 2^m := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      have H := ih (fun i : Fin m => w i.succ)
      simp only [valueLE,pow_succ]
      cases w 0 <;> simp [digit] <;> omega

theorem valueLE_mask {m : ℕ} (c : Bool) (w : Fin m → Bool) :
    valueLE (fun i => c && w i) = digit c * valueLE w := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE,valueLE,ih]
      cases c <;> cases w 0 <;> simp [digit] <;> omega

def shift {m : ℕ} {α : Type} (zero : α) (w : Fin m → α) : Fin m → α :=
  fun i => if h : i.val=0 then zero else w ⟨i.val-1,by have := i.isLt; omega⟩

theorem valueLE_shift {m : ℕ} (w : Fin m → Bool) :
    valueLE (shift false w) = (2*valueLE w)%(2^m) := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      have E : (fun i : Fin m => shift false w i.succ) =
          fun i => w i.castSucc := by
        funext i
        simp [shift,Fin.val_succ]
        rfl
      have hHigh (v : Fin (m+1) → Bool) :
          valueLE v % 2^m = valueLE (fun i : Fin m => v i.castSucc) := by
        clear w E ih
        induction m with
        | zero => simp [valueLE,Nat.mod_one]
        | succ m ih =>
            have H := ih (fun i : Fin (m+1) => v i.succ)
            have hc : digit (v 0) < 2 := by cases v 0 <;> decide
            have he := valueLE_limit (fun i : Fin m => v (i.castSucc.succ))
            rw [valueLE,valueLE,pow_succ]
            change (digit (v 0)+2*valueLE (fun i : Fin (m+1) => v i.succ))%(2^m*2) =
              digit (v 0)+2*valueLE (fun i : Fin m => v (i.castSucc.succ))
            have hh := Nat.mod_add_div (valueLE (fun i : Fin (m+1) => v i.succ)) (2^m)
            rw [H] at hh
            have ex : digit (v 0)+2*valueLE (fun i : Fin (m+1) => v i.succ) =
                (digit (v 0)+2*valueLE (fun i : Fin m => v (i.castSucc.succ))) +
                  (2^m*2)*(valueLE (fun i : Fin (m+1) => v i.succ)/2^m) := by
              calc
                _ = digit (v 0)+2*(valueLE (fun i : Fin m => v (i.castSucc.succ)) +
                    2^m*(valueLE (fun i : Fin (m+1) => v i.succ)/2^m)) := by rw [hh]
                _ = _ := by ring
            rw [ex,Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
      rw [valueLE,E,← hHigh]
      have hz : shift false w 0 = false := by simp [shift]
      rw [hz]
      simp only [digit,Bool.false_eq_true,if_false,zero_add,pow_succ]
      rw [mul_comm (2^m) 2,Nat.mul_mod_mul_left]

/-- Horner form of schoolbook multiplication, retaining the low word. -/
def multiply {n : ℕ} (P : Prefix n) (z : Wire P) {m r : ℕ}
    (a : Fin m → Wire P) (b : Fin r → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match r with
  | 0 => ⟨P,id,fun _ => z⟩
  | r+1 =>
      let T := P.multiply z a (fun j : Fin r => b j.succ)
      let e := T.2.1
      let S := T.1.mask (e (b 0)) (e ∘ a)
      let f := S.2.1
      let A := S.1.ripple (f (e z)) (f ∘ shift (e z) T.2.2) S.2.2
      ⟨A.1,A.2.1 ∘ f ∘ e,A.2.2.1⟩
termination_by r

theorem multiply_size {n m r : ℕ} (P : Prefix n) (z : Wire P)
    (a : Fin m → Wire P) (b : Fin r → Wire P) :
    (P.multiply z a b).1.gates.length = P.gates.length+12*m*r := by
  induction r with
  | zero => rw [multiply]; rfl
  | succ r ih => rw [multiply,ripple_size,mask_size,ih,Nat.mul_succ]; omega

@[simp] theorem multiply_lift {n m r : ℕ} (P : Prefix n) (z w : Wire P)
    (a : Fin m → Wire P) (b : Fin r → Wire P) (x : Fin n → Bool) :
    (P.multiply z a b).1.bit x ((P.multiply z a b).2.1 w) = P.bit x w := by
  induction r with
  | zero => rw [multiply]; rfl
  | succ r ih => rw [multiply]; simp only [Function.comp_apply,ripple_lift_bit,mask_lift,ih]

theorem valueLE_const_false (m : ℕ) : valueLE (fun _ : Fin m => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [valueLE,ih]; rfl

theorem multiply_correct {n m r : ℕ} (P : Prefix n) (z : Wire P)
    (a : Fin m → Wire P) (b : Fin r → Wire P) (x : Fin n → Bool)
    (hz : P.bit x z=false) :
    let T := P.multiply z a b
    valueLE (T.1.bit x ∘ T.2.2) = (valueLE (P.bit x ∘ a)*valueLE (P.bit x ∘ b))%(2^m) := by
  induction r with
  | zero =>
      rw [multiply,valueLE]
      simp only [Function.comp_apply,hz,mul_zero,Nat.zero_mod]
      have H : P.bit x ∘ (fun _ : Fin m => z) = fun _ => false := funext (fun _ => hz)
      rw [H,valueLE_const_false]
  | succ r ih =>
      rw [multiply]
      let b' : Fin r → Wire P := fun j => b j.succ
      let T := P.multiply z a b'
      let e := T.2.1
      let S := T.1.mask (e (b 0)) (e ∘ a)
      let f := S.2.1
      let w : Fin m → Wire S.1 := f ∘ shift (e z) T.2.2
      let A := S.1.ripple (f (e z)) w S.2.2
      have hR := ripple_correct S.1 (f (e z)) w S.2.2 x
      have hZ : S.1.bit x (f (e z)) = false := by
        simpa [S,f,T,e] using hz
      have hM : S.1.bit x ∘ S.2.2 = fun i => P.bit x (b 0) && P.bit x (a i) := by
        funext i
        simp only [Function.comp_apply,S,mask_correct,e,T,multiply_lift]
      have hS : S.1.bit x ∘ w = shift false (T.1.bit x ∘ T.2.2) := by
        funext i
        change S.1.bit x (f (shift (e z) T.2.2 i)) = _
        rw [show ∀ j, S.1.bit x (f j) = T.1.bit x j from
          fun j => mask_lift _ _ _ _ _]
        unfold shift
        split_ifs
        · simpa [T,e] using hz
        · rfl
      change valueLE (A.1.bit x ∘ A.2.2.1) +
        2^m*digit (A.1.bit x A.2.2.2) =
        valueLE (S.1.bit x ∘ w)+valueLE (S.1.bit x ∘ S.2.2)+digit (S.1.bit x (f (e z))) at hR
      rw [hZ,hS,hM,valueLE_shift,valueLE_mask] at hR
      simp only [digit,Bool.false_eq_true,if_false,add_zero] at hR
      have hLt := valueLE_limit (A.1.bit x ∘ A.2.2.1)
      have hh := congrArg (fun y : ℕ => y % (2^m)) hR
      try dsimp only at hh
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hLt] at hh
      change valueLE (A.1.bit x ∘ A.2.2.1) = _
      rw [hh]
      have hI : valueLE (T.1.bit x ∘ T.2.2) =
          valueLE (P.bit x ∘ a)*valueLE (P.bit x ∘ b')%(2^m) := ih b'
      rw [hI]
      have Hmod (a b M : ℕ) : (2*(a%M)+b)%M = (2*a+b)%M := by
        calc
          _ = ((2*(a%M))%M+b)%M := (Nat.mod_add_mod ..).symm
          _ = ((2*a)%M+b)%M := by rw [Nat.mul_mod_mod]
          _ = _ := Nat.mod_add_mod ..
      rw [Nat.mod_add_mod,Hmod,valueLE]
      congr 1
      change 2*(valueLE (P.bit x ∘ a)*valueLE (P.bit x ∘ b'))+
        digit (P.bit x (b 0))*valueLE (P.bit x ∘ a) =
        valueLE (P.bit x ∘ a)*(digit (P.bit x (b 0))+2*valueLE (P.bit x ∘ b'))
      ring

def invertWord {n : ℕ} (P : Prefix n) {m : ℕ} (a : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0⟩
  | m+1 =>
      let S := P.invertWord (fun i : Fin m => a i.succ)
      let w := S.2.1 (a 0)
      let Q := S.1.append .not w w
      let e := S.1.lift .not w w
      ⟨Q,e ∘ S.2.1,Fin.cons (S.1.last .not w w) (e ∘ S.2.2)⟩
termination_by m

theorem invertWord_size {n m : ℕ} (P : Prefix n) (a : Fin m → Wire P) :
    (P.invertWord a).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [invertWord]; rfl
  | succ m ih => rw [invertWord,append_length,ih]; omega

@[simp] theorem invertWord_lift {n m : ℕ} (P : Prefix n) (a : Fin m → Wire P) (w : Wire P)
    (x : Fin n → Bool) : (P.invertWord a).1.bit x ((P.invertWord a).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [invertWord]; rfl
  | succ m ih => rw [invertWord]; simp only [Function.comp_apply,lift_bit,ih]

theorem invertWord_correct {n m : ℕ} (P : Prefix n) (a : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.invertWord a).1.bit x ((P.invertWord a).2.2 i) = !P.bit x (a i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [invertWord]; simp only [Fin.cons_zero,last_bit,invertWord_lift]
      · rw [invertWord]; simp only [Fin.cons_succ,Function.comp_apply,lift_bit,ih]

theorem valueLE_invert {m : ℕ} (a : Fin m → Bool) :
    valueLE (fun i => !a i)+valueLE a+1 = 2^m := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE,valueLE,pow_succ]
      have h := ih (fun i : Fin m => a i.succ)
      cases a 0 <;> simp only [digit,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;> omega

/-- Subtraction and its carry bit, which is set exactly when the result does not borrow. -/
def subtract {n m : ℕ} (P : Prefix n) (one : Wire P) (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × Wire Q) :=
  let S := P.invertWord b
  let e := S.2.1
  let A := S.1.ripple (e one) (e ∘ a) S.2.2
  ⟨A.1,A.2.1 ∘ e,A.2.2⟩

theorem subtract_size {n m : ℕ} (P : Prefix n) (one : Wire P) (a b : Fin m → Wire P) :
    (P.subtract one a b).1.gates.length = P.gates.length+12*m := by
  simp only [subtract,ripple_size,invertWord_size]
  omega

@[simp] theorem subtract_lift {n m : ℕ} (P : Prefix n) (one w : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) :
    (P.subtract one a b).1.bit x ((P.subtract one a b).2.1 w) = P.bit x w := by
  simp only [subtract,Function.comp_apply,ripple_lift_bit,invertWord_lift]

theorem subtract_correct {n m : ℕ} (P : Prefix n) (one : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) (hOne : P.bit x one = true) :
    let T := P.subtract one a b
    let va := valueLE (P.bit x ∘ a)
    let vb := valueLE (P.bit x ∘ b)
    let v := valueLE (T.1.bit x ∘ T.2.2.1)
    let carry := T.1.bit x T.2.2.2
    carry = decide (vb ≤ va) ∧ v = (if vb ≤ va then va-vb else 2^m+va-vb) := by
  let S := P.invertWord b
  let e := S.2.1
  let T := P.subtract one a b
  let va := valueLE (P.bit x ∘ a)
  let vb := valueLE (P.bit x ∘ b)
  let v := valueLE (T.1.bit x ∘ T.2.2.1)
  let c := T.1.bit x T.2.2.2
  have E₁ : S.1.bit x ∘ (e ∘ a) = P.bit x ∘ a := by
    funext j
    simp [e,S]
  have E₂ : S.1.bit x ∘ S.2.2 = fun i => !(P.bit x ∘ b) i := by
    funext j
    exact invertWord_correct P b x j
  have E₃ : S.1.bit x (e one) = true := by simpa [S,e] using hOne
  have H := ripple_correct S.1 (e one) (e ∘ a) S.2.2 x
  change v+2^m*digit c =
    valueLE (S.1.bit x ∘ (e ∘ a))+valueLE (S.1.bit x ∘ S.2.2)+digit (S.1.bit x (e one)) at H
  rw [E₁,E₂,E₃] at H
  have hu := valueLE_invert (P.bit x ∘ b)
  have hlo := valueLE_limit (T.1.bit x ∘ T.2.2.1)
  change v < 2^m at hlo
  change c = decide (vb ≤ va) ∧ v = (if vb ≤ va then va-vb else 2^m+va-vb)
  let vn := valueLE (fun i => !(P.bit x ∘ b) i)
  change v+2^m*digit c = va+vn+1 at H
  change vn+vb+1 = 2^m at hu
  clear_value v va vb vn
  cases hc : c
  · rw [hc] at H
    simp [digit] at H
    have Hlt : ¬vb ≤ va := by omega
    rw [if_neg Hlt]
    exact ⟨by simp [Hlt],by omega⟩
  · rw [hc] at H
    simp [digit] at H
    have Hge : vb ≤ va := by omega
    rw [if_pos Hge]
    exact ⟨by simp [Hge],by omega⟩

def orWord {n : ℕ} (P : Prefix n) {m : ℕ} (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0⟩
  | m+1 =>
      let S := P.orWord (fun i : Fin m => a i.succ) (fun i => b i.succ)
      let u := S.2.1 (a 0)
      let v := S.2.1 (b 0)
      let Q := S.1.append .or u v
      let e := S.1.lift .or u v
      ⟨Q,e ∘ S.2.1,Fin.cons (S.1.last .or u v) (e ∘ S.2.2)⟩
termination_by m

theorem orWord_size {n m : ℕ} (P : Prefix n) (a b : Fin m → Wire P) :
    (P.orWord a b).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [orWord]; rfl
  | succ m ih => rw [orWord,append_length,ih]; omega

@[simp] theorem orWord_lift {n m : ℕ} (P : Prefix n) (a b : Fin m → Wire P) (w : Wire P)
    (x : Fin n → Bool) : (P.orWord a b).1.bit x ((P.orWord a b).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [orWord]; rfl
  | succ m ih => rw [orWord]; simp only [Function.comp_apply,lift_bit,ih]

theorem orWord_correct {n m : ℕ} (P : Prefix n) (a b : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.orWord a b).1.bit x ((P.orWord a b).2.2 i) = (P.bit x (a i) || P.bit x (b i)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [orWord]; simp only [Fin.cons_zero,last_bit,orWord_lift]
      · rw [orWord]; simp only [Fin.cons_succ,Function.comp_apply,lift_bit,ih]

/-- Evaluate both register-valued branches and select one using a single control. -/
def muxWord {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  let P₀ := P.append .not c c
  let e := P.lift .not c c
  let S := P₀.mask (e c) (e ∘ a)
  let f := S.2.1
  let T := S.1.mask (f (P.last .not c c)) (f ∘ e ∘ b)
  let g := T.2.1
  let Q := T.1.orWord (g ∘ S.2.2) T.2.2
  ⟨Q.1,Q.2.1 ∘ g ∘ f ∘ e,Q.2.2⟩

theorem muxWord_size {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P) :
    (P.muxWord c a b).1.gates.length = P.gates.length+3*m+1 := by
  simp only [muxWord,orWord_size,mask_size,append_length]
  omega

@[simp] theorem muxWord_lift {n m : ℕ} (P : Prefix n) (c w : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) : (P.muxWord c a b).1.bit x ((P.muxWord c a b).2.1 w) = P.bit x w := by
  simp only [muxWord,Function.comp_apply,orWord_lift,mask_lift,lift_bit]

theorem muxWord_correct {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.muxWord c a b).1.bit x ((P.muxWord c a b).2.2 i) =
      if P.bit x c then P.bit x (a i) else P.bit x (b i) := by
  simp only [muxWord,orWord_correct,Function.comp_apply,mask_correct,mask_lift,last_bit,lift_bit]
  cases P.bit x c <;> simp

def insertLow {m : ℕ} {α : Type} (b : α) (w : Fin m → α) : Fin m → α :=
  fun i => if h : i.val=0 then b else w ⟨i.val-1,by have := i.isLt; omega⟩

theorem insertLow_map {m : ℕ} {α β : Type} (f : α → β) (b : α) (v : Fin m → α) :
    f ∘ insertLow b v = insertLow (f b) (f ∘ v) := by
  funext i
  simp only [Function.comp_apply,insertLow]
  split_ifs <;> rfl

theorem valueLE_insertLow {m : ℕ} (b : Bool) (v : Fin m → Bool)
    (h : 2*valueLE v+digit b < 2^m) :
    valueLE (insertLow b v) = 2*valueLE v+digit b := by
  cases m with
  | zero =>
      rw [valueLE] at h
      rw [valueLE,valueLE]
      omega
  | succ m =>
      have E : valueLE (insertLow b v) = digit b+valueLE (shift false v) := by
        rw [valueLE,valueLE]
        have e₁ : insertLow b v 0 = b := by simp [insertLow]
        have e₂ : shift false v 0 = false := by simp [shift]
        have e₃ : (fun i : Fin m => insertLow b v i.succ) =
          fun i : Fin m => shift false v i.succ := by
            funext i
            simp [insertLow,shift]
        rw [e₁,e₂,e₃]
        simp [digit]
      rw [E,valueLE_shift,Nat.mod_eq_of_lt (by omega)]
      omega

/-- One step of restoring division, with a work word wide enough to hold twice the divisor. -/
def divideStep {n m : ℕ} (P : Prefix n) (one bit : Wire P)
    (d r : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × Wire Q) :=
  let v := insertLow bit r
  let T := P.subtract one v d
  let e := T.2.1
  let S := T.1.muxWord T.2.2.2 T.2.2.1 (e ∘ v)
  ⟨S.1,S.2.1 ∘ e,S.2.2,S.2.1 T.2.2.2⟩

theorem divideStep_size {n m : ℕ} (P : Prefix n) (one bit : Wire P) (d r : Fin m → Wire P) :
    (P.divideStep one bit d r).1.gates.length = P.gates.length+15*m+1 := by
  simp only [divideStep,muxWord_size,subtract_size]
  omega

@[simp] theorem divideStep_lift {n m : ℕ} (P : Prefix n) (one bit w : Wire P) (d r : Fin m → Wire P)
    (x : Fin n → Bool) :
    (P.divideStep one bit d r).1.bit x ((P.divideStep one bit d r).2.1 w) = P.bit x w := by
  simp only [divideStep,Function.comp_apply,subtract_lift,muxWord_lift]

theorem divideStep_correct {n m : ℕ} (P : Prefix n) (one bit : Wire P) (d r : Fin m → Wire P)
    (x : Fin n → Bool) (ho : P.bit x one = true)
    (hfit : 2*valueLE (P.bit x ∘ r)+digit (P.bit x bit) < 2^m) :
    let T := P.divideStep one bit d r
    let dv := valueLE (P.bit x ∘ d)
    let v := 2*valueLE (P.bit x ∘ r)+digit (P.bit x bit)
    T.1.bit x T.2.2.2 = decide (dv ≤ v) ∧
      valueLE (T.1.bit x ∘ T.2.2.1) = if dv ≤ v then v-dv else v := by
  let w := insertLow bit r
  let A := P.subtract one w d
  let e := A.2.1
  let T := A.1.muxWord A.2.2.2 A.2.2.1 (e ∘ w)
  let dv := valueLE (P.bit x ∘ d)
  let v := 2*valueLE (P.bit x ∘ r)+digit (P.bit x bit)
  have hw : valueLE (P.bit x ∘ w) = v := by
    rw [insertLow_map]
    exact valueLE_insertLow _ _ hfit
  have H := subtract_correct P one w d x ho
  change A.1.bit x A.2.2.2 = decide (dv ≤ valueLE (P.bit x ∘ w)) ∧
    valueLE (A.1.bit x ∘ A.2.2.1) = (if dv ≤ valueLE (P.bit x ∘ w) then
      valueLE (P.bit x ∘ w)-dv else 2^m+valueLE (P.bit x ∘ w)-dv) at H
  rw [hw] at H
  change T.1.bit x (T.2.1 A.2.2.2) = decide (dv ≤ v) ∧
    valueLE (T.1.bit x ∘ T.2.2) = _
  rw [muxWord_lift]
  refine ⟨H.1,?_⟩
  have eOut : T.1.bit x ∘ T.2.2 =
      if dv ≤ v then A.1.bit x ∘ A.2.2.1 else P.bit x ∘ w := by
    funext j
    change T.1.bit x (T.2.2 j) = _
    rw [muxWord_correct,H.1]
    by_cases h : dv ≤ v
    · simp [h]
    · simp [h,e,A]
  rw [eOut]
  split_ifs with h
  · exact H.2.trans (by rw [if_pos h])
  · exact hw

/-- Process the dividend from most significant bit to least significant bit. -/
def divideLoop {n m : ℕ} (P : Prefix n) (one : Wire P) (d rem : Fin m → Wire P)
    {r : ℕ} (bits : Fin r → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × (Fin r → Wire Q)) :=
  match r with
  | 0 => ⟨P,id,rem,Fin.elim0⟩
  | r+1 =>
      let S := P.divideStep one (bits 0) d rem
      let e := S.2.1
      let T := S.1.divideLoop (e one) (e ∘ d) S.2.2.1 (fun i : Fin r => e (bits i.succ))
      ⟨T.1,T.2.1 ∘ e,T.2.2.1,Fin.cons (T.2.1 S.2.2.2) T.2.2.2⟩
termination_by r

theorem divideLoop_size {n m r : ℕ} (P : Prefix n) (one : Wire P) (d rem : Fin m → Wire P)
    (bits : Fin r → Wire P) :
    (P.divideLoop one d rem bits).1.gates.length = P.gates.length+(15*m+1)*r := by
  induction r generalizing P with
  | zero => rw [divideLoop]; rfl
  | succ r ih => rw [divideLoop,ih,divideStep_size,Nat.mul_succ]; omega

@[simp] theorem divideLoop_lift {n m r : ℕ} (P : Prefix n) (one w : Wire P)
    (d rem : Fin m → Wire P) (bits : Fin r → Wire P) (x : Fin n → Bool) :
    (P.divideLoop one d rem bits).1.bit x ((P.divideLoop one d rem bits).2.1 w) = P.bit x w := by
  induction r generalizing P with
  | zero => rw [divideLoop]; rfl
  | succ r ih => rw [divideLoop]; simp only [Function.comp_apply,ih,divideStep_lift]

theorem divideLoop_correct {n m r : ℕ} (P : Prefix n) (one : Wire P)
    (d rem : Fin m → Wire P) (bits : Fin r → Wire P) (x : Fin n → Bool)
    (ho : P.bit x one = true) (hdiv : 0 < valueLE (P.bit x ∘ d))
    (hrem : valueLE (P.bit x ∘ rem) < valueLE (P.bit x ∘ d))
    (hfit : 2*valueLE (P.bit x ∘ d) ≤ 2^m) :
    let T := P.divideLoop one d rem bits
    let dv := valueLE (P.bit x ∘ d)
    let rv := valueLE (T.1.bit x ∘ T.2.2.1)
    let qv := valueBE (T.1.bit x ∘ T.2.2.2)
    2^r*valueLE (P.bit x ∘ rem)+valueBE (P.bit x ∘ bits) = dv*qv+rv ∧ rv < dv := by
  induction r generalizing P with
  | zero => rw [divideLoop]; simpa [valueBE] using hrem
  | succ r ih =>
      rw [divideLoop]
      let S := P.divideStep one (bits 0) d rem
      let e := S.2.1
      let b' : Fin r → Wire S.1 := fun i => e (bits i.succ)
      let T := S.1.divideLoop (e one) (e ∘ d) S.2.2.1 b'
      let dv := valueLE (P.bit x ∘ d)
      let a := valueLE (P.bit x ∘ rem)
      let c := digit (P.bit x (bits 0))
      let rv := valueLE (S.1.bit x ∘ S.2.2.1)
      let f := S.1.bit x S.2.2.2
      have hbit : c < 2 := by dsimp [c]; cases P.bit x (bits 0) <;> decide
      have HF : 2*a+c < 2^m := by omega
      have hS := divideStep_correct P one (bits 0) d rem x ho HF
      change f = decide (dv ≤ 2*a+c) ∧ rv = (if dv ≤ 2*a+c then (2*a+c)-dv else 2*a+c) at hS
      have hB : 2*a+c = dv*digit f+rv ∧ rv < dv := by
        by_cases H : dv ≤ 2*a+c
        · rw [hS.1,hS.2,if_pos H]
          simp [H,digit]
          omega
        · rw [hS.1,hS.2,if_neg H]
          simp [H,digit]
          omega
      have E : S.1.bit x ∘ (e ∘ d) = P.bit x ∘ d := by
        funext j
        simp [S,e]
      have Eb : S.1.bit x ∘ b' = fun i => P.bit x (bits i.succ) := by
        funext j
        simp [S,e,b']
      have Eo : S.1.bit x (e one) = true := by simpa [S,e] using ho
      have H := ih S.1 (e one) (e ∘ d) S.2.2.1 b' Eo
        (by rwa [E]) (by simpa only [E] using hB.2) (by rwa [E])
      change (2^r*rv+valueBE (S.1.bit x ∘ b') =
          valueLE (S.1.bit x ∘ (e ∘ d))*valueBE (T.1.bit x ∘ T.2.2.2) +
          valueLE (T.1.bit x ∘ T.2.2.1)) ∧
        valueLE (T.1.bit x ∘ T.2.2.1) < valueLE (S.1.bit x ∘ (e ∘ d)) at H
      rw [E,Eb] at H
      refine ⟨?_,H.2⟩
      change 2^(r+1)*a+valueBE (P.bit x ∘ bits) =
        dv*valueBE (T.1.bit x ∘ Fin.cons (T.2.1 S.2.2.2) T.2.2.2)+
          valueLE (T.1.bit x ∘ T.2.2.1)
      simp only [valueBE,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,pow_succ]
      rw [show T.1.bit x (T.2.1 S.2.2.2) = f from divideLoop_lift _ _ _ _ _ _ _]
      change 2^r*2*a+(2^r*c+valueBE (fun i => P.bit x (bits i.succ))) =
        dv*(2^r*digit f+valueBE (fun i => T.1.bit x (T.2.2.2 i)))+
          valueLE (T.1.bit x ∘ T.2.2.1)
      have hTail : 2^r*rv+valueBE (fun i => P.bit x (bits i.succ)) =
          dv*valueBE (fun i => T.1.bit x (T.2.2.2 i))+valueLE (T.1.bit x ∘ T.2.2.1) := H.1
      calc
        _ = 2^r*(2*a+c)+valueBE (fun i => P.bit x (bits i.succ)) := by ring
        _ = 2^r*(dv*digit f)+(2^r*rv+valueBE (fun i => P.bit x (bits i.succ))) := by rw [hB.1]; ring
        _ = _ := by rw [hTail]; ring

theorem valueLE_insert_pair {m : ℕ} (a b : Bool) (x : Fin m → Bool)
    (h : 4*valueLE x+2*digit a+digit b < 2^m) :
    valueLE (insertLow b (insertLow a x)) = 4*valueLE x+2*digit a+digit b := by
  have H : 2*valueLE x+digit a < 2^m := by omega
  rw [valueLE_insertLow b _ (by rw [valueLE_insertLow a _ H]; omega),
    valueLE_insertLow a _ H]
  omega

/-- Two-bit restoring square root step. The root and remainder share the same width. -/
def squareRootStep {n m : ℕ} (P : Prefix n) (zero one high low : Wire P)
    (s rem : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × (Fin m → Wire Q)) :=
  let v := insertLow low (insertLow high rem)
  let c := insertLow one (insertLow zero s)
  let T := P.subtract one v c
  let e := T.2.1
  let S := T.1.muxWord T.2.2.2 T.2.2.1 (e ∘ v)
  let f := S.2.1
  ⟨S.1,f ∘ e,insertLow (f T.2.2.2) (f ∘ e ∘ s),S.2.2⟩

theorem squareRootStep_size {n m : ℕ} (P : Prefix n) (zero one high low : Wire P)
    (s rem : Fin m → Wire P) :
    (P.squareRootStep zero one high low s rem).1.gates.length = P.gates.length+15*m+1 := by
  simp only [squareRootStep,muxWord_size,subtract_size]
  omega

@[simp] theorem squareRootStep_lift {n m : ℕ} (P : Prefix n) (zero one high low w : Wire P)
    (s rem : Fin m → Wire P) (x : Fin n → Bool) :
    (P.squareRootStep zero one high low s rem).1.bit x
      ((P.squareRootStep zero one high low s rem).2.1 w) = P.bit x w := by
  simp only [squareRootStep,Function.comp_apply,subtract_lift,muxWord_lift]

theorem squareRootStep_correct {n m : ℕ} (P : Prefix n) (zero one high low : Wire P)
    (s rem : Fin m → Wire P) (x : Fin n → Bool)
    (hzero : P.bit x zero = false) (hone : P.bit x one = true)
    (hroot : 4*valueLE (P.bit x ∘ s)+1 < 2^m)
    (hrem : 4*valueLE (P.bit x ∘ rem)+2*digit (P.bit x high)+digit (P.bit x low) < 2^m) :
    let T := P.squareRootStep zero one high low s rem
    let sv := valueLE (P.bit x ∘ s)
    let v := 4*valueLE (P.bit x ∘ rem)+2*digit (P.bit x high)+digit (P.bit x low)
    let doSubtract := 4*sv+1 ≤ v
    valueLE (T.1.bit x ∘ T.2.2.1) = 2*sv+(if doSubtract then 1 else 0) ∧
      valueLE (T.1.bit x ∘ T.2.2.2) = if doSubtract then v-(4*sv+1) else v := by
  let w := insertLow low (insertLow high rem)
  let b := insertLow one (insertLow zero s)
  let A := P.subtract one w b
  let e := A.2.1
  let S := A.1.muxWord A.2.2.2 A.2.2.1 (e ∘ w)
  let f := S.2.1
  let sv := valueLE (P.bit x ∘ s)
  let v := 4*valueLE (P.bit x ∘ rem)+2*digit (P.bit x high)+digit (P.bit x low)
  let cv := 4*sv+1
  have hw : valueLE (P.bit x ∘ w) = v := by
    dsimp only [w]
    rw [insertLow_map,insertLow_map]
    exact valueLE_insert_pair _ _ _ hrem
  have hb : valueLE (P.bit x ∘ b) = cv := by
    dsimp only [b]
    rw [insertLow_map,insertLow_map,hone,hzero]
    exact valueLE_insert_pair false true _ (by simpa [digit] using hroot)
  have H := subtract_correct P one w b x hone
  change A.1.bit x A.2.2.2 = decide (valueLE (P.bit x ∘ b) ≤ valueLE (P.bit x ∘ w)) ∧
    valueLE (A.1.bit x ∘ A.2.2.1) = (if valueLE (P.bit x ∘ b) ≤ valueLE (P.bit x ∘ w) then
      valueLE (P.bit x ∘ w)-valueLE (P.bit x ∘ b) else 2^m+valueLE (P.bit x ∘ w)-valueLE (P.bit x ∘ b)) at H
  rw [hw,hb] at H
  have hF : S.1.bit x ∘ f ∘ e ∘ s = P.bit x ∘ s := by
    funext j
    simp [S,f,A,e]
  have hK : S.1.bit x (f A.2.2.2) = decide (cv ≤ v) := by
    exact (muxWord_lift _ _ _ _ _ _).trans H.1
  change valueLE (S.1.bit x ∘ insertLow (f A.2.2.2) (f ∘ e ∘ s)) =
      2*sv+(if cv ≤ v then 1 else 0) ∧
    valueLE (S.1.bit x ∘ S.2.2) = (if cv ≤ v then v-cv else v)
  rw [insertLow_map,hK,show S.1.bit x ∘ (f ∘ e ∘ s) = P.bit x ∘ s from hF]
  have hSmall : 2*sv+digit (decide (cv ≤ v)) < 2^m := by
    have H' : digit (decide (cv ≤ v)) ≤ 1 := by simp [digit]; split_ifs <;> omega
    change 4*sv+1 < 2^m at hroot
    omega
  rw [valueLE_insertLow _ _ hSmall]
  constructor
  · simp [digit,sv]
  · have eOut : S.1.bit x ∘ S.2.2 =
        if cv ≤ v then A.1.bit x ∘ A.2.2.1 else P.bit x ∘ w := by
      funext j
      change S.1.bit x (S.2.2 j) = _
      rw [muxWord_correct,H.1]
      by_cases h : cv ≤ v
      · simp [h]
      · simp [h,e,A]
    rw [eOut]
    split_ifs with h
    · exact H.2.trans (by rw [if_pos h])
    · exact hw

def squareRootLoop {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (s rem : Fin m → Wire P) {r : ℕ} (chunks : Fin r → Wire P × Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × (Fin m → Wire Q)) :=
  match r with
  | 0 => ⟨P,id,s,rem⟩
  | r+1 =>
      let S := P.squareRootStep zero one (chunks 0).1 (chunks 0).2 s rem
      let e := S.2.1
      let T := S.1.squareRootLoop (e zero) (e one) S.2.2.1 S.2.2.2
        (fun i : Fin r => (e (chunks i.succ).1,e (chunks i.succ).2))
      ⟨T.1,T.2.1 ∘ e,T.2.2⟩
termination_by r

theorem squareRootLoop_size {n m r : ℕ} (P : Prefix n) (zero one : Wire P)
    (s rem : Fin m → Wire P) (chunks : Fin r → Wire P × Wire P) :
    (P.squareRootLoop zero one s rem chunks).1.gates.length = P.gates.length+(15*m+1)*r := by
  induction r generalizing P with
  | zero => rw [squareRootLoop]; rfl
  | succ r ih => rw [squareRootLoop,ih,squareRootStep_size,Nat.mul_succ]; omega

@[simp] theorem squareRootLoop_lift {n m r : ℕ} (P : Prefix n) (zero one w : Wire P)
    (s rem : Fin m → Wire P) (chunks : Fin r → Wire P × Wire P) (x : Fin n → Bool) :
    (P.squareRootLoop zero one s rem chunks).1.bit x
      ((P.squareRootLoop zero one s rem chunks).2.1 w) = P.bit x w := by
  induction r generalizing P with
  | zero => rw [squareRootLoop]; rfl
  | succ r ih =>
      rw [squareRootLoop]
      simp only [Function.comp_apply,ih,squareRootStep_lift]

def valueBase4 : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r+1, w => 4^r*w 0+valueBase4 (fun i : Fin r => w i.succ)

def chunkValue {n : ℕ} (P : Prefix n) (x : Fin n → Bool) (c : Wire P × Wire P) : ℕ :=
  2*digit (P.bit x c.1)+digit (P.bit x c.2)

theorem chunkValue_limit {n : ℕ} (P : Prefix n) (x : Fin n → Bool) (c : Wire P × Wire P) :
    P.chunkValue x c < 4 := by
  unfold chunkValue
  cases P.bit x c.1 <;> cases P.bit x c.2 <;> decide

theorem squareRootLoop_correct {n m r : ℕ} (P : Prefix n) (zero one : Wire P)
    (s rem : Fin m → Wire P) (chunks : Fin r → Wire P × Wire P) (x : Fin n → Bool)
    (hzero : P.bit x zero = false) (hone : P.bit x one = true)
    (j : ℕ) (hwidth : j+r+3 ≤ m)
    (hS : valueLE (P.bit x ∘ s) < 2^j)
    (hR : valueLE (P.bit x ∘ rem) < 2*valueLE (P.bit x ∘ s)+1) :
    let T := P.squareRootLoop zero one s rem chunks
    let a := valueLE (P.bit x ∘ s)
    let b := valueLE (P.bit x ∘ rem)
    let sv := valueLE (T.1.bit x ∘ T.2.2.1)
    let rv := valueLE (T.1.bit x ∘ T.2.2.2)
    4^r*(a^2+b)+valueBase4 (P.chunkValue x ∘ chunks) = sv^2+rv ∧ rv < 2*sv+1 := by
  induction r generalizing P j with
  | zero => rw [squareRootLoop]; simpa [valueBase4] using hR
  | succ r ih =>
      rw [squareRootLoop]
      let S := P.squareRootStep zero one (chunks 0).1 (chunks 0).2 s rem
      let e := S.2.1
      let ch : Fin r → Wire S.1 × Wire S.1 := fun i =>
        (e (chunks i.succ).1,e (chunks i.succ).2)
      let T := S.1.squareRootLoop (e zero) (e one) S.2.2.1 S.2.2.2 ch
      let a := valueLE (P.bit x ∘ s)
      let b := valueLE (P.bit x ∘ rem)
      let c := P.chunkValue x (chunks 0)
      let a' := valueLE (S.1.bit x ∘ S.2.2.1)
      let b' := valueLE (S.1.bit x ∘ S.2.2.2)
      let v := 4*b+2*digit (P.bit x (chunks 0).1)+digit (P.bit x (chunks 0).2)
      have hvc : v = 4*b+c := by dsimp [v,c,chunkValue]; ring
      have hA : a < 2^j := hS
      have hB : b < 2*a+1 := hR
      have hC : c < 4 := chunkValue_limit _ _ _
      have hPow : 8*(2^j) ≤ 2^m := by
        rw [show (8:ℕ) = 2^3 by decide,← pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hfit1 : 4*a+1 < 2^m := by omega
      have hfit2 : v < 2^m := by rw [hvc]; omega
      have H := squareRootStep_correct P zero one (chunks 0).1 (chunks 0).2 s rem x
        hzero hone hfit1 (by dsimp [v,c,chunkValue] at hfit2; omega)
      change a' = 2*a+(if 4*a+1 ≤ v then 1 else 0) ∧
        b' = (if 4*a+1 ≤ v then v-(4*a+1) else v) at H
      have Hstep : 4*(a^2+b)+c = a'^2+b' ∧ b' < 2*a'+1 ∧ a' < 2^(j+1) := by
        rw [H.1,H.2,pow_succ]
        by_cases HH : 4*a+1 ≤ v
        · rw [if_pos HH,if_pos HH]
          have hf := Nat.sub_add_cancel HH
          rw [hvc] at hf
          rw [hvc]
          exact ⟨by nlinarith,by omega,by omega⟩
        · rw [if_neg HH,if_neg HH]
          refine ⟨by rw [hvc]; ring,by omega,by omega⟩
      have hz : S.1.bit x (e zero)=false := by simpa [S,e] using hzero
      have ho : S.1.bit x (e one)=true := by simpa [S,e] using hone
      have HC : S.1.chunkValue x ∘ ch = fun i => P.chunkValue x (chunks i.succ) := by
        funext i
        simp [S,e,ch,chunkValue]
      have hIH := ih S.1 (e zero) (e one) S.2.2.1 S.2.2.2 ch hz ho (j+1)
        (by omega) Hstep.2.2 Hstep.2.1
      change 4^r*(a'^2+b')+valueBase4 (S.1.chunkValue x ∘ ch) =
          valueLE (T.1.bit x ∘ T.2.2.1)^2+valueLE (T.1.bit x ∘ T.2.2.2) ∧ _ at hIH
      rw [HC] at hIH
      refine ⟨?_,hIH.2⟩
      change 4^(r+1)*(a^2+b)+valueBase4 (P.chunkValue x ∘ chunks) = _
      rw [pow_succ,valueBase4]
      change 4^r*4*(a^2+b)+(4^r*c+valueBase4 (fun i => P.chunkValue x (chunks i.succ))) = _
      calc
        _ = 4^r*(4*(a^2+b)+c)+valueBase4 (fun i => P.chunkValue x (chunks i.succ)) := by ring
        _ = _ := by rw [Hstep.1]; exact hIH.1

end Prefix
end HermiteWordCircuit

namespace HermiteWordCircuit.Prefix

theorem signedValue_cons {m : ℕ} (f : Bool) (x : Fin m → Bool) :
    signedValue (Fin.cons f x) = if f then -(valueLE x:ℤ) else (valueLE x:ℤ) := by
  simp [signedValue]


theorem valueLE_sum {m : ℕ} (a : Fin m → Bool) :
    valueLE a = ∑ i : Fin m, digit (a i)*2^i.val := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE,ih,Fin.sum_univ_succ,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.val_succ,pow_succ]
      ring

theorem valueBE_sum {m : ℕ} (a : Fin m → Bool) :
    valueBE a = ∑ i : Fin m, digit (a i)*2^(m-1-i.val) := by
  induction m with
  | zero => simp [valueBE]
  | succ m ih =>
      rw [valueBE,ih,Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.sub_zero,Nat.add_sub_cancel]
      have h : 2^m*digit (a 0) = digit (a 0)*2^m := by ring
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have e : m-i.succ.val = m-1-i.val := by simp; omega
      rw [e]

theorem valueBE_rev {m : ℕ} (a : Fin m → Bool) :
    valueBE (a ∘ Fin.rev) = valueLE a := by
  rw [valueBE_sum,valueLE_sum,← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have h : m-1-i.rev.val = i.val := by simp [Fin.val_rev]; omega
  change digit (a (i.rev.rev))*2^(m-1-i.rev.val) = digit (a i)*2^i.val
  rw [Fin.rev_rev,h]

theorem valueLE_rev {m : ℕ} (a : Fin m → Bool) :
    valueLE (a ∘ Fin.rev) = valueBE a := by
  have H := valueBE_rev (a ∘ Fin.rev)
  have e : (a ∘ Fin.rev) ∘ Fin.rev = a := by funext i; simp
  rw [e] at H
  exact H.symm


theorem emitWordProgram_size {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) :
    (emitWordProgram P zero one regs code).1.gates.length ≤
      P.gates.length+(code.map fun i => i.op.cost).sum := by
  induction code generalizing P with
  | nil => simp [emitWordProgram]
  | cons i is ih =>
      rw [emitWordProgram]
      have h := i.op.size_bound P zero one (regs ∘ i.read)
      let S := emitWordInstruction P zero one regs i
      have h' := ih S.1 (S.2.1 zero) (S.2.1 one) S.2.2
      simp only [List.map_cons,List.sum_cons]
      apply h'.trans
      have hS : S.1.gates.length ≤ P.gates.length+i.op.cost := h
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right hS ((is.map fun i => i.op.cost).sum)

theorem emitWordInstruction_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (i : WordInstruction m) (x : Fin n → Bool)
    (hz : P.bit x zero=false) (ho : P.bit x one=true)
    (hs : i.op.valid ((fun j => signedValue (P.bit x ∘ regs j)) ∘ i.read)) :
    let T := emitWordInstruction P zero one regs i
    (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) =
      runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i := by
  let S := i.op.extend P zero one (regs ∘ i.read)
  change (fun j => signedValue (S.1.bit x ∘ Function.update
    (fun j => S.2.1 ∘ regs j) i.write S.2.2 j)) = _
  funext j
  by_cases hj : j=i.write
  · subst j
    rw [Function.update_self]
    change signedValue (S.1.bit x ∘ S.2.2) = _
    rw [show runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i i.write =
      i.op.value ((fun j => signedValue (P.bit x ∘ regs j)) ∘ i.read) from Function.update_self ..]
    exact i.op.correct P zero one (regs ∘ i.read) x hz ho hs
  · rw [Function.update_of_ne hj]
    change signedValue (S.1.bit x ∘ (S.2.1 ∘ regs j)) = _
    rw [show S.1.bit x ∘ (S.2.1 ∘ regs j) = P.bit x ∘ regs j from
      funext (fun k => i.op.preserve P zero one (regs j k) (regs ∘ i.read) x)]
    unfold runWordInstruction
    rw [Function.update_of_ne hj]

theorem emitWordProgram_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (regs : WordState P m) (code : List (WordInstruction m)) (x : Fin n → Bool)
    (hz : P.bit x zero=false) (ho : P.bit x one=true)
    (hs : WordProgramSafe (fun j => signedValue (P.bit x ∘ regs j)) code) :
    let T := emitWordProgram P zero one regs code
    (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) =
      runWordProgram (fun j => signedValue (P.bit x ∘ regs j)) code := by
  induction code generalizing P with
  | nil => rfl
  | cons i is ih =>
      rw [emitWordProgram]
      let S := emitWordInstruction P zero one regs i
      have hv : (fun j => signedValue (S.1.bit x ∘ S.2.2 j)) =
        runWordInstruction (fun j => signedValue (P.bit x ∘ regs j)) i :=
        emitWordInstruction_correct P zero one regs i x hz ho hs.1
      have hz' : S.1.bit x (S.2.1 zero) = false :=
        (i.op.preserve P zero one zero (regs ∘ i.read) x).trans hz
      have ho' : S.1.bit x (S.2.1 one) = true :=
        (i.op.preserve P zero one one (regs ∘ i.read) x).trans ho
      have hs' : WordProgramSafe (fun j => signedValue (S.1.bit x ∘ S.2.2 j)) is := by
        rw [hv]
        exact hs.2
      have H := ih S.1 (S.2.1 zero) (S.2.1 one) S.2.2 hz' ho' hs'
      dsimp only at H
      rw [hv] at H
      exact H


theorem signedValue_natural_magnitude {m : ℕ} (a : Fin (m+1) → Bool) :
    (signedValue a).natAbs = valueLE (fun i : Fin m => a i.succ) := by
  unfold signedValue
  split_ifs <;> simp



end HermiteWordCircuit.Prefix


open QAlgorithms QuantumLTF.Example HermiteWordCircuit.Prefix
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace HermiteWordCircuit.Prefix

private theorem paddedMagnitude {m t : ℕ} (ht : t ≤ m) (x : Fin t → Bool) :
    valueLE (fun i : Fin m => if h : i.val<t then x ⟨i.val,h⟩ else false) = valueLE x := by
  classical
  rw [valueLE_sum,valueLE_sum]
  let e : Fin t ↪ Fin m := Fin.castLEEmb ht
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (e i).val < t := i.isLt
    rw [dif_pos hi]
    rfl
  · intro j _ hj
    have H : ¬ j.val<t := fun h => hj (Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    simp [H,digit]

private theorem valueBE_model {q : ℕ} (x : Qubits q) : valueBE x = bitsValue x := by
  rw [valueBE_sum,bitsValue]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp [digit]

private theorem valueLE_testBit {m : ℕ} (a : ℕ) :
    valueLE (fun i : Fin m => a.testBit i.val) = a%(2^m) := by
  induction m generalizing a with
  | zero => simp [valueLE,Nat.mod_one]
  | succ m ih =>
      rw [valueLE]
      have E : (fun i : Fin m => a.testBit i.succ.val) =
          fun i => (a/2).testBit i.val := by
        funext i
        rw [Nat.testBit_div_two]
        rfl
      rw [E,ih]
      have HB : digit (a.testBit 0) = a%2 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [pow_zero,Nat.div_one,digit,decide_eq_true_eq]
        have := Nat.mod_lt a (by decide : 0 < 2)
        split_ifs <;> omega
      change digit (a.testBit 0)+2*(a/2%2^m) = a%2^(m+1)
      rw [HB,pow_succ,mul_comm (2^m) 2]
      exact (Nat.mod_mul (x := a) (a := 2) (b := 2^m)).symm

private theorem bitsValue_inj {q : ℕ} : Function.Injective (bitsValue (q := q)) := by
  intro a b h
  apply (bitsEquivFin q).injective
  apply Fin.ext
  simpa only [bitsEquivFin_apply, bitsToNat, bitsValue] using h

theorem natToBits_digits {q k : ℕ} (hk : k<2^q) :
    natToBits q k = fun i => k.testBit i.rev.val := by
  apply bitsValue_inj
  have E : bitsValue (natToBits q k) = k := by
    change bitsToNat (natToBits q k) = k
    rw [← bitsEquivFin_apply]
    simp [natToBits,Nat.mod_eq_of_lt hk]
  rw [E,← valueBE_model]
  change k = valueBE ((fun i : Fin q => k.testBit i.val) ∘ Fin.rev)
  rw [valueBE_rev,valueLE_testBit,Nat.mod_eq_of_lt hk]

def inputWire {n : ℕ} (P : Prefix n) (i : Fin n) : Wire P :=
  ⟨i.val,by have := i.isLt; omega⟩

@[simp] theorem inputWire_bit {n : ℕ} (P : Prefix n) (i : Fin n) (x : Qubits n) :
    P.bit x (inputWire P i) = x i := starts_with_inputs P x i

def inputMagnitude {n m t : ℕ} (P : Prefix n) (zero : Wire P) (e : Fin t ↪ Fin n) :
    SignedWord P m :=
  Fin.cons zero (fun i => if h : i.val<t then inputWire P (e (⟨i.val,h⟩:Fin t).rev) else zero)

theorem inputMagnitude_correct {n m t : ℕ} (P : Prefix n) (zero : Wire P)
    (e : Fin t ↪ Fin n) (ht : t ≤ m) (x : Qubits n) (hz : P.bit x zero = false) :
    signedValue (P.bit x ∘ inputMagnitude (m := m) P zero e) = (bitsValue (x ∘ e):ℤ) := by
  have E : P.bit x ∘ inputMagnitude (m := m) P zero e =
      Fin.cons false (fun i : Fin m => if h : i.val<t then ((x ∘ e) ∘ Fin.rev) ⟨i.val,h⟩
        else false) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hz
    · simp only [Function.comp_apply,inputMagnitude,Fin.cons_succ]
      split_ifs <;> simp [hz]
  rw [E,signedValue_cons,if_neg (by decide : ¬false=true),paddedMagnitude ht,
    valueLE_rev,valueBE_model]

def inputFlag {n m : ℕ} (P : Prefix n) (zero : Wire P) (bit : Fin n) : SignedWord P m :=
  let w := inputWire P bit
  Fin.cons w (fun i : Fin m => if i.val=0 then w else zero)

theorem inputFlag_correct {n m : ℕ} (P : Prefix n) (zero : Wire P) (bit : Fin n)
    (hm : 0 < m) (x : Qubits n) (hz : P.bit x zero=false) :
    signedValue (P.bit x ∘ inputFlag (m := m) P zero bit) = if x bit then (-1:ℤ) else 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  change signedValue (P.bit x ∘ Fin.cons (inputWire P bit)
    (fun i : Fin (r+1) => if i.val=0 then inputWire P bit else zero)) = _
  have E : P.bit x ∘ Fin.cons (inputWire P bit)
      (fun i : Fin (r+1) => if i.val=0 then inputWire P bit else zero) =
        Fin.cons (x bit) (Fin.cons (x bit) (fun _ : Fin r => false)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact inputWire_bit _ _ _
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [hz]
  rw [E,signedValue_cons,valueLE]
  simp only [Fin.cons_zero,Fin.cons_succ,valueLE_const_false,mul_zero,add_zero]
  cases x bit <;> rfl

def tagInput (q p : ℕ) : Fin q ↪ Fin ((q+q)+p) :=
  (Fin.castAddEmb q).trans (Fin.castAddEmb p)

def sampleInput (q p : ℕ) : Fin q ↪ Fin ((q+q)+p) :=
  (Fin.natAddEmb q).trans (Fin.castAddEmb p)

def coinInput (q p : ℕ) : Fin p ↪ Fin ((q+q)+p) :=
  Fin.natAddEmb (q+q)

def evaluatorRegs {q p m : ℕ} (P : Prefix ((q+q)+p)) (zero : Wire P)
    (hq : 2 ≤ q) (j : ℕ) : SignedWord P m :=
  match j with
  | 0 => inputMagnitude P zero (tagInput q p)
  | 1 => inputMagnitude P zero (sampleInput q p)
  | 2 => inputFlag P zero (tagInput q p ⟨q-1,by omega⟩)
  | 3 => inputFlag P zero (tagInput q p ⟨q-2,by omega⟩)
  | 4 => inputMagnitude P zero (coinInput q p)
  | _ => fun _ => zero

def evaluatorRegValues {q p : ℕ} (k : ℕ) (z : Qubits q) (r : Qubits p) (j : ℕ) : ℤ :=
  match j with
  | 0 => k
  | 1 => bitsValue z
  | 2 => if k%2=1 then -1 else 0
  | 3 => if (k/2)%2=1 then -1 else 0
  | 4 => bitsValue r
  | _ => 0

theorem evaluatorRegs_correct {q p m : ℕ} (P : Prefix ((q+q)+p)) (zero : Wire P)
    (hq : 2 ≤ q) (hm : 0 < m) (hqm : q ≤ m) (hpm : p ≤ m)
    (k : ℕ) (hk : k<2^q) (z : Qubits q) (r : Qubits p)
    (hz : P.bit (Fin.append (Fin.append (natToBits q k) z) r) zero = false) :
    let x := Fin.append (Fin.append (natToBits q k) z) r
    ∀ j, signedValue (P.bit x ∘ evaluatorRegs (m := m) P zero hq j) = evaluatorRegValues k z r j := by
  intro x j
  have eTag : x ∘ tagInput q p = natToBits q k := by
    funext i
    exact (Fin.append_left _ _ _).trans (Fin.append_left _ _ _)
  have eSample : x ∘ sampleInput q p = z := by
    funext i
    exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
  have eCoin : x ∘ coinInput q p = r := by
    funext i
    exact Fin.append_right _ _ _
  have ht : bitsValue (natToBits q k) = k := by
    change bitsToNat (natToBits q k) = k
    rw [← bitsEquivFin_apply]
    simp [natToBits,Nat.mod_eq_of_lt hk]
  match j with
  | 0 => rw [evaluatorRegs,inputMagnitude_correct _ _ _ hqm _ hz,eTag,ht]; rfl
  | 1 => rw [evaluatorRegs,inputMagnitude_correct _ _ _ hqm _ hz,eSample]; rfl
  | 2 =>
      rw [evaluatorRegs,inputFlag_correct _ _ _ hm _ hz]
      change (if (x ∘ tagInput q p) ⟨q-1,by omega⟩ then (-1:ℤ) else 0) = _
      rw [eTag,natToBits_digits hk]
      change (if k.testBit ((⟨q-1,by omega⟩ : Fin q).rev).val then (-1:ℤ) else 0) = _
      have E : ((⟨q-1,by omega⟩ : Fin q).rev).val = 0 := by simp [Fin.val_rev]; omega
      rw [E,Nat.testBit_eq_decide_div_mod_eq]
      simp [evaluatorRegValues]
  | 3 =>
      rw [evaluatorRegs,inputFlag_correct _ _ _ hm _ hz]
      change (if (x ∘ tagInput q p) ⟨q-2,by omega⟩ then (-1:ℤ) else 0) = _
      rw [eTag,natToBits_digits hk]
      change (if k.testBit ((⟨q-2,by omega⟩ : Fin q).rev).val then (-1:ℤ) else 0) = _
      have E : ((⟨q-2,by omega⟩ : Fin q).rev).val = 1 := by simp [Fin.val_rev]; omega
      rw [E,Nat.testBit_eq_decide_div_mod_eq]
      simp [evaluatorRegValues]
  | 4 => rw [evaluatorRegs,inputMagnitude_correct _ _ _ hpm _ hz,eCoin]; rfl
  | j+5 =>
      change signedValue (P.bit x ∘ (fun _ : Fin (m+1) => zero)) = 0
      have E : P.bit x ∘ (fun _ : Fin (m+1) => zero) = fun _ => false := funext (fun _ => hz)
      rw [E]
      simp [signedValue,valueLE_const_false]

end HermiteWordCircuit.Prefix

open QAlgorithms
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace HermiteWordCircuit.Prefix
def zeroOne (n : ℕ) (hn : 0 < n) :
    Σ Q : Prefix n, Wire Q × Wire Q :=
  let P := empty n
  let w : Wire P := ⟨0,by simpa [P,empty] using hn⟩
  let N := P.append .not w w
  let a := P.lift .not w w w
  let b := P.last .not w w
  let Z := N.append .and a b
  let Q := Z.append .or (N.lift .and a b a) (N.lift .and a b b)
  ⟨Q,Z.lift .or (N.lift .and a b a) (N.lift .and a b b) (N.last .and a b),
    Z.last .or (N.lift .and a b a) (N.lift .and a b b)⟩

theorem zeroOne_size (n : ℕ) (hn : 0 < n) : (zeroOne n hn).1.gates.length = 3 := by
  simp only [zeroOne,append_length,empty]
  rfl

theorem zeroOne_correct (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) :
    let T := zeroOne n hn
    T.1.bit x T.2.1=false ∧ T.1.bit x T.2.2=true := by
  simp only [zeroOne,lift_bit,last_bit]
  let P := empty n
  let w : Wire P := ⟨0,by simpa [P,empty] using hn⟩
  change (P.bit x w && !P.bit x w) = false ∧ (P.bit x w || !P.bit x w) = true
  cases P.bit x w <;> decide

theorem signedWord_read_indicator {m : ℕ} (hm : 0 < m) (a : Fin (m+1) → Bool)
    (v : ℕ) (hv : v ≤ 1) (h : signedValue a = (v:ℤ)) :
    a (⟨1,by omega⟩ : Fin (m+1)) = decide (v=1) := by
  have E := congrArg Int.natAbs h
  rw [signedValue_natural_magnitude] at E
  change valueLE (fun i : Fin m => a i.succ) = v at E
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [valueLE] at E
  have E' : digit (a (0:Fin (l+1)).succ) = v := by
    have H := congrArg (fun x : ℕ => x%2) E
    rw [show (digit (a (0:Fin (l+1)).succ)+2*(valueLE fun i : Fin l => a i.succ.succ))%2 =
      digit (a (0:Fin (l+1)).succ)%2 from Nat.add_mul_mod_self_left ..] at H
    have Hc : digit (a (0:Fin (l+1)).succ) < 2 := by cases a (0:Fin (l+1)).succ <;> decide
    rwa [Nat.mod_eq_of_lt Hc,Nat.mod_eq_of_lt (by omega)] at H
  have eu : (⟨1,by omega⟩ : Fin (l+1+1)) = (0:Fin (l+1)).succ := Fin.ext rfl
  rw [eu]
  cases h' : a (0:Fin (l+1)).succ
  · have h0 : v = 0 := by rw [h'] at E'; exact E'.symm
    simp [h0]
  · have h1 : v = 1 := by rw [h'] at E'; exact E'.symm
    simp [h1]

theorem toCircuit_eval {n m : ℕ} (P : Prefix n) (outs : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.toCircuit outs).eval x i = P.bit x (outs i) := rfl


end HermiteWordCircuit.Prefix

set_option autoImplicit false

open Matrix QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal

private theorem threshold_sum {M : ℕ} (T : ℕ) (hT : T ≤ M) :
    (∑ j : Fin M, (if j.val < T then (1:ℂ) else -1)) = 2*T-M := by
  let s := (Finset.univ : Finset (Fin M)).filter (fun j => j.val < T)
  let e : Fin T ≃ ↥s :=
    { toFun := fun j => ⟨j.castLE hT,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
      invFun := fun j => ⟨j.val.val,(Finset.mem_filter.mp j.property).2⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun j => Subtype.ext (Fin.ext rfl) }
  have hc : s.card = T := by
    have H := Fintype.card_congr e
    simpa using H.symm
  have he (j : Fin M) : (if j.val < T then (1:ℂ) else -1) =
      (if j.val < T then 2 else 0)-1 := by split_ifs <;> norm_num
  simp_rw [he,Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  change (∑ _ ∈ s, (2:ℂ)) - (∑ _ : Fin M, (1:ℂ)) = _
  simp [hc,mul_comm]

private noncomputable def flat {M : ℕ} : Fin M → ℂ :=
  fun _ => (Real.sqrt (M:ℝ):ℂ)⁻¹

theorem oscillator_signed_threshold {M : ℕ} (hM : 0 < M) (T : ℕ) (hT : T ≤ M) :
    star (flat (M := M)) ⬝ᵥ
      (Matrix.diagonal (fun j : Fin M => if j.val < T then (1:ℂ) else -1) *ᵥ flat) =
      2*(T:ℂ)/(M:ℂ)-1 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hs : (Real.sqrt (M:ℝ):ℂ)^2 = (M:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hM'.le]
    rfl
  change dotProduct (star (flat (M := M)))
    (Matrix.diagonal (fun j : Fin M => if j.val < T then (1:ℂ) else -1) *ᵥ flat) = _
  unfold dotProduct
  simp_rw [Matrix.mulVec_diagonal]
  let r := (Real.sqrt (M:ℝ):ℂ)⁻¹
  have hr : star r = r := by dsimp [r]; rw [map_inv₀,Complex.conj_ofReal]
  calc
    _ = r^2*(∑ j : Fin M, (if j.val < T then (1:ℂ) else -1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change star r * ((if j.val<T then (1:ℂ) else -1)*r) = _
      rw [hr]
      ring
    _ = _ := by
      rw [threshold_sum T hT]
      dsimp [r]
      rw [inv_pow,hs]
      field_simp [show (M:ℂ) ≠ 0 by exact_mod_cast hM.ne'] <;> ring

theorem oscillator_quantized_threshold {M : ℕ} (hM : 0 < M) (x : ℝ)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    ∃ T : ℕ, T ≤ M ∧ |2*(T:ℝ)/M-1-x| ≤ 2/(M:ℝ) := by
  let y := (M:ℝ)*(1+x)/2
  have hy : 0 ≤ y := by
    have H : 0 ≤ 1+x := by linarith [hx.1]
    unfold y
    positivity
  have hyM : y ≤ M := by unfold y; nlinarith [mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg M : 0 ≤ (M:ℝ))]
  have hMp : 0 < (M:ℝ) := by exact_mod_cast hM
  refine ⟨⌊y⌋₊,(Nat.floor_mono hyM).trans_eq (Nat.floor_natCast M),?_⟩
  have h₀ := Nat.floor_le hy
  have h₁ := Nat.lt_floor_add_one y
  have H : 2*(↑⌊y⌋₊:ℝ)/(M:ℝ)-1-x = 2*((↑⌊y⌋₊:ℝ)-y)/(M:ℝ) := by
    dsimp [y]
    field_simp [hMp.ne']
    ring
  rw [H,abs_div,abs_of_pos hMp,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ hMp.le
  rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
  linarith

theorem oscillator_threshold_word_mean (b T : ℕ) (hT : T ≤ 2^b) :
    (((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b, if bitsValue r < T then (1:ℂ) else -1) =
      ((2*(T:ℝ)/(2:ℝ)^b-1:ℝ):ℂ) := by
  let e := bitsEquivFin b
  have E : (∑ r : Qubits b, if bitsValue r < T then (1:ℂ) else -1) =
      ∑ j : Fin (2^b), if j.val < T then (1:ℂ) else -1 := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro r _
    have eVal : (e r : ℕ) = bitsValue r := bitsEquivFin_apply r
    rw [eVal]
  have H := threshold_sum T hT
  rw [E,H]
  push_cast
  have hp : (2:ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hp]
  <;> ring

theorem oscillator_threshold_word_stability (b T : ℕ) (hT : T ≤ 2^b) (x y ε : ℝ)
    (hApprox : |x-y| ≤ ε) (hRound : |2*(T:ℝ)/(2:ℝ)^b-1-x| ≤ ε) :
    ‖(((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b, if !(decide (bitsValue r<T)) then (-1:ℂ) else 1)
        -(y:ℂ)‖ ≤ 2*ε := by
  have E (r : Qubits b) :
      (if !(decide (bitsValue r<T)) then (-1:ℂ) else 1) =
      (if bitsValue r<T then (1:ℂ) else -1) := by
    by_cases h : bitsValue r<T <;> simp [h]
  simp_rw [E]
  rw [oscillator_threshold_word_mean b T hT,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ = |(2*(T:ℝ)/(2:ℝ)^b-1-x)+(x-y)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem oscillator_signed_comparator_mean {q p : ℕ} (C : BoolCircuit ((q+q)+p) 1)
    (k : ℕ) (z : Qubits q) (T : ℕ) (hT : T ≤ 2^p)
    (hEval : ∀ r : Qubits p, C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 =
      decide (T ≤ bitsValue r)) (a E : ℝ)
    (hE : |2*(T:ℝ)/(2:ℝ)^p-1-a| ≤ E) :
    ‖(((2:ℝ)^p:ℝ):ℂ)⁻¹*(∑ r : Qubits p,
          if C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 then (-1:ℂ) else 1) -
      (a:ℂ)‖ ≤ E := by
  have H (r : Qubits p) :
      (if C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 then (-1:ℂ) else 1) =
        if bitsValue r < T then (1:ℂ) else -1 := by
    rw [hEval]
    by_cases h : bitsValue r < T
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  simp_rw [H]
  rw [oscillator_threshold_word_mean p T hT,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hE

theorem oscillator_cubic_budget (A B W : ℕ) (q b m l s : ℕ)
    (hb : b ≤ A*(q+1)) (hm : m+1 ≤ B*(q+1))
    (hl : l ≤ W*(q+1)) (hs : s ≤ 3+64*(m+1)^2*l) :
    b+s ≤ (A+3+64*B^2*W)*(q+1)^3 := by
  have h₀ : 1 ≤ q+1 := by omega
  have h₁ : 1 ≤ (q+1)^3 := one_le_pow₀ h₀
  have h₂ : q+1 ≤ (q+1)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h₀ (by decide : 1 ≤ 3))
  have hSq : (m+1)^2 ≤ B^2*(q+1)^2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hm _
  calc
    _ ≤ A*(q+1)+(3+64*(m+1)^2*l) := Nat.add_le_add hb hs
    _ ≤ A*(q+1)^3+(3*(q+1)^3+(64*(B^2*(q+1)^2))*(W*(q+1))) := by
      gcongr
      simpa using Nat.mul_le_mul_left 3 h₁
    _ = _ := by ring

/-- It suffices to build a cubic-size circuit for the integer threshold comparator. -/
theorem oscillator_bulk_signed_evaluator_from_comparator
    (K : ℕ) (B η γ : ℝ)
    (hdet : ∃ c : ℕ, ∀ D q : ℕ, 2 ≤ D → 16*D ≤ 2^q →
      ∀ δ : ℝ, (2:ℝ)⁻¹^q ≤ δ → δ < 1/2 →
        ∃ (b : ℕ) (C : BoolCircuit ((q+q)+b) 1), C.WellFormed ∧ b+C.size ≤ c*(q+1)^3 ∧
          ∀ (k : Fin D) (z : Qubits q),
          let w := (q+(k.val+1).log2)/2+2
          2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) →
          ∃ T : ℕ, T ≤ 2^b ∧
            (∀ r : Qubits b, C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 =
              decide (T ≤ bitsValue r)) ∧
            |2*(T:ℝ)/(2:ℝ)^b-1-
              Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤ γ*η*δ) :
    ∃ c : ℕ, ∀ D q : ℕ, 2 ≤ D → 16*D ≤ 2^q →
      ∀ δ : ℝ, (2:ℝ)⁻¹^q ≤ δ → δ < 1/2 →
        ∃ (b : ℕ) (C : BoolCircuit ((q+q)+b) 1), C.WellFormed ∧
          b+C.size ≤ c*(q+1)^3 ∧ ∀ (k : Fin D) (z : Qubits q),
        let w := (q+(k.val+1).log2)/2+2
        2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) →
        ‖(((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b,
            if C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 then (-1:ℂ) else 1) -
          ((Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ)‖ ≤ γ*η*δ := by
  obtain ⟨c,h⟩ := hdet
  refine ⟨c,?_⟩
  intro D q hD hG δ hδ hδ₁
  obtain ⟨b,C,hC,hSize,hEval⟩ := h D q hD hG δ hδ hδ₁
  refine ⟨b,C,hC,hSize,?_⟩
  intro k z w hz
  obtain ⟨T,hT,hTE,he⟩ := hEval k z hz
  exact oscillator_signed_comparator_mean C k z T hT hTE _ _ he

open QAlgorithms QuantumLTF.Example HermiteWordCircuit HermiteWordCircuit.Prefix

namespace HermiteEvaluatorProgram

theorem circuit_of_integer_trace (q p m : ℕ) (hq : 2 ≤ q) (hm : 0 < m)
    (hqm : q ≤ m) (hpm : p ≤ m) (L : List (WordInstruction m)) (A cost : ℕ)
    (validPoint : ℕ → Qubits q → Prop) (cutoff : ℕ → Qubits q → ℕ)
    (hCost : (L.map fun i => i.op.cost).sum ≤ cost)
    (hSafe : ∀ k (z : Qubits q) (coins : Qubits p), k < 2^q → validPoint k z →
      WordProgramSafe (evaluatorRegValues k z coins) L)
    (hRun : ∀ k (z : Qubits q) (coins : Qubits p), k < 2^q → validPoint k z →
      runWordProgram (evaluatorRegValues k z coins) L A =
        if cutoff k z ≤ bitsValue coins then 1 else 0) :
    ∃ B : BoolCircuit ((q+q)+p) 1, B.WellFormed ∧ B.size ≤ 3+cost ∧
      ∀ k (z : Qubits q) (coins : Qubits p), k < 2^q → validPoint k z →
        B.eval (Fin.append (Fin.append (natToBits q k) z) coins) 0 =
          decide (cutoff k z ≤ bitsValue coins) := by
  let Z := zeroOne ((q+q)+p) (by omega)
  let R := evaluatorRegs (m := m) Z.1 Z.2.1 hq
  let T := emitWordProgram Z.1 Z.2.1 Z.2.2 R L
  let out : Fin 1 → Wire T.1 := fun _ => T.2.2 A ⟨1,by omega⟩
  refine ⟨T.1.toCircuit out,T.1.toCircuit_valid out,?_,?_⟩
  · have H := emitWordProgram_size Z.1 Z.2.1 Z.2.2 R L
    simp only [BoolCircuit.size, toCircuit]
    change T.1.gates.length ≤ 3+cost
    have hz : Z.1.gates.length = 3 := zeroOne_size _ _
    rw [hz] at H
    exact H.trans (Nat.add_le_add_left hCost 3)
  · intro k z coins hk hv
    let x := Fin.append (Fin.append (natToBits q k) z) coins
    have hZ := zeroOne_correct ((q+q)+p) (by omega) x
    have he : (fun j => signedValue (Z.1.bit x ∘ R j)) = evaluatorRegValues k z coins :=
      funext (evaluatorRegs_correct Z.1 Z.2.1 hq hm hqm hpm k hk z coins hZ.1)
    have hS : WordProgramSafe (fun j => signedValue (Z.1.bit x ∘ R j)) L := by
      rw [he]
      exact hSafe k z coins hk hv
    have hE := emitWordProgram_correct Z.1 Z.2.1 Z.2.2 R L x hZ.1 hZ.2 hS
    change (fun j => signedValue (T.1.bit x ∘ T.2.2 j)) = _ at hE
    rw [he] at hE
    have H := congrFun hE A
    have HRun := hRun k z coins hk hv
    change signedValue (T.1.bit x ∘ T.2.2 A) = _ at H
    rw [HRun] at H
    rw [toCircuit_eval]
    change (T.1.bit x ∘ T.2.2 A) ⟨1,by omega⟩ = _
    split_ifs at H with h
    · simpa only [h,decide_true] using signedWord_read_indicator hm _ 1 (by decide) H
    · simpa only [h,decide_false, Nat.zero_ne_one] using signedWord_read_indicator hm _ 0 (by decide) H

end HermiteEvaluatorProgram

open QAlgorithms QuantumLTF.Example HermiteWordCircuit HermiteWordCircuit.Prefix
open Section5Verified.HermiteArithmetic

namespace HermitePortableCompiler

private theorem implementation_exists {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    ∃ j : WordInstruction (r*2), Implements j i := by
  obtain ⟨op,dst⟩ := i
  have H := qht_arithmetic_word_other r hr
  cases op with
  | constant a => exact H.1 a dst
  | neg a => exact H.2.1 a dst
  | add a b => exact qht_arithmetic_word_add r a b dst
  | mul a b => exact H.2.2.1 a b dst
  | div a b => exact qht_arithmetic_word_div r a b dst
  | sqrt a => exact H.2.2.2.1 a dst
  | select a b c => exact H.2.2.2.2 a b c dst

noncomputable def lowerInstruction {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    WordInstruction (r*2) :=
  Classical.choose (implementation_exists hr i)

theorem lowerStep {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (i : Instruction) :
    runWordInstruction u (lowerInstruction hr i) = i.step u :=
  (Classical.choose_spec (implementation_exists hr i)).1 u

theorem lowerValid {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (i : Instruction) :
    (lowerInstruction hr i).op.valid (u ∘ (lowerInstruction hr i).read) ↔ i.op.fits (r*2) u :=
  (Classical.choose_spec (implementation_exists hr i)).2.1 u

theorem lowerRun {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (is : List Instruction) :
    runWordProgram u (is.map (lowerInstruction hr)) = run u is := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    change runWordProgram (runWordInstruction u (lowerInstruction hr i))
      (is.map (lowerInstruction hr)) = run (i.step u) is
    rw [lowerStep,ih]

theorem lowerSafe {r : ℕ} (hr : 3 ≤ r) (u : ℕ → ℤ) (is : List Instruction) :
    WordProgramSafe u (is.map (lowerInstruction hr)) ↔ safe (r*2) u is := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    change (let j := lowerInstruction hr i
      j.op.valid (u ∘ j.read) ∧ WordProgramSafe (runWordInstruction u j) (is.map (lowerInstruction hr))) ↔
      (i.op.fits (r*2) u ∧ safe (r*2) (i.step u) is)
    dsimp only
    rw [lowerValid hr u i,lowerStep,ih]

theorem lowerCost {r : ℕ} (hr : 3 ≤ r) (i : Instruction) :
    (lowerInstruction hr i).op.cost ≤ 64*(r*2+1)^2 :=
  (Classical.choose_spec (implementation_exists hr i)).2.2

theorem lowerProgramCost {r : ℕ} (hr : 3 ≤ r) (is : List Instruction) :
    ((is.map (lowerInstruction hr)).map fun i => i.op.cost).sum ≤ 64*(r*2+1)^2*is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (lowerCost hr i) ih).trans_eq (Nat.add_comm ..)

end HermitePortableCompiler

open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open HermiteWordCircuit.Prefix HermitePortableCompiler
open QuantumLTF.Membership.Supplement
open Section5Verified.HermiteArithmetic

theorem solution :
    ∀ (K : ℕ) (B η γ : ℝ), 0 < B → 0 < η → 0 < γ → γ ≤ 1/(10*B) →
      (∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) →
      ∃ c : ℕ, ∀ D q : ℕ, 2 ≤ D → 16*D ≤ 2^q →
        ∀ δ : ℝ, (2:ℝ)⁻¹^q ≤ δ → δ < 1/2 →
          ∃ (b : ℕ) (C : BoolCircuit ((q+q)+b) 1), C.WellFormed ∧
            b+C.size ≤ c*(q+1)^3 ∧ ∀ (k : Fin D) (z : Qubits q),
          let w := (q+(k.val+1).log2)/2+2
          2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) →
          ‖(((2:ℝ)^b:ℝ):ℂ)⁻¹*(∑ r : Qubits b,
              if C.eval (Fin.append (Fin.append (natToBits q k) z) r) 0 then (-1:ℂ) else 1) -
            ((Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z)):ℝ):ℂ)‖ ≤ γ*η*δ := by
  intro K B η γ hB hη hγ hγB hProfile
  obtain ⟨A,W,M,h⟩ := qht_bulk_fixed_point_trace K B η γ hB hη hγ hγB hProfile
  refine ⟨A+3+64*W^2*M,?_⟩
  intro D q hD hGrid δ hδ hδ'
  obtain ⟨b,r,is,out,T,hr,hqWidth,hbWidth,hb,hwidth,hlen,htrace⟩ :=
    h D q hD hGrid δ hδ hδ'
  have hq : 2 ≤ q := by
    by_contra! h
    have H : q = 0 ∨ q = 1 := by omega
    rcases H with H|H <;> subst q <;> norm_num at hGrid <;> omega
  let inside (k : ℕ) (z : Qubits q) : Prop :=
    k < D ∧ (let w := (q+(k+1).log2)/2+2
      2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1))
  let cutoff (k : ℕ) (z : Qubits q) : ℕ := if hk : k < D then T ⟨k,hk⟩ z else 0
  let code := is.map (lowerInstruction hr)
  have hSafe (k : ℕ) (z : Qubits q) (coins : Qubits b) (hi : inside k z) :
      WordProgramSafe (evaluatorRegValues k z coins) code := by
    have H := (htrace ⟨k,hi.1⟩ z hi.2).2.2 coins
    exact (lowerSafe hr _ _).mpr H.1
  have hOutput (k : ℕ) (z : Qubits q) (coins : Qubits b) (hi : inside k z) :
      runWordProgram (evaluatorRegValues k z coins) code out =
        if cutoff k z ≤ bitsValue coins then 1 else 0 := by
    have H := (htrace ⟨k,hi.1⟩ z hi.2).2.2 coins
    change runWordProgram (initial k z coins) (is.map (lowerInstruction hr)) out = _
    rw [lowerRun]
    simpa only [cutoff,dif_pos hi.1] using H.2
  obtain ⟨C,hC,hSize,hEval⟩ := HermiteEvaluatorProgram.circuit_of_integer_trace q b (r*2) hq
    (by omega) hqWidth hbWidth code out _ inside cutoff (lowerProgramCost hr is)
    (fun k z coins _ hi => hSafe k z coins hi) (fun k z coins _ hi => hOutput k z coins hi)
  refine ⟨b,C,hC,?_,?_⟩
  · exact oscillator_cubic_budget A W M q b (r*2) is.length C.size hb hwidth hlen hSize
  · intro k z w hz
    have hK : k.val < 2^q := by have := k.isLt; omega
    have hi : inside k.val z := ⟨k.isLt,hz⟩
    have HE (coins : Qubits b) : C.eval (Fin.append (Fin.append (natToBits q k) z) coins) 0 =
        decide (T k z ≤ bitsValue coins) := by
      simpa only [cutoff,dif_pos k.isLt] using hEval k.val z coins hK hi
    have H := htrace k z hz
    exact oscillator_signed_comparator_mean C k z (T k z) H.1 HE _ _ H.2.1
