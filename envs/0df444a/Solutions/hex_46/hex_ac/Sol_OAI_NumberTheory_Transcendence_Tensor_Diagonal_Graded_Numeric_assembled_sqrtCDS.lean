-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled_sqrtCDS
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:23:24.387084+00:00
-- url     : https://prove2.me/submissions/73870d5c-3b46-41a1-ab64-f8e00a6ccd3e

import Definitions.hex_27.hex_0a.Def_SqrtCDS_Rewriting
import Definitions.hex_2f.hex_00.Def_SqrtCDS_Routing
import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.NatCard

-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSL.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

namespace Codec

variable {β : Type} (c : Codec α)

def trivial (α : Type) [Subsingleton α] : Codec α where
  idx := Empty
  val _ := Empty.elim
  inj _ _ _ := Subsingleton.elim _ _

def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective

end Codec

def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)

variable {S D E : Signals σ} {w k : ℕ}

theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb

theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]

namespace Makes

theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs

theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left

theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left

theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)

theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

theorem refl : Makes w S k S := .stop Set.subset_union_left

theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)

theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))

theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)

end Makes

namespace Bit

variable {b : σ → Bool}

theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk

theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))

theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h

theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb

theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩

end Bit

namespace Test

variable {P : σ → Prop}

theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk

theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _

theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h

theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)

end Test

theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)

namespace Digits

variable {x : σ → ℤ}

theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk

theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _

end Digits

namespace Codec.Easy

variable {c : Codec α} {x : σ → α}

end Codec.Easy

namespace Codec.Fast

variable {c : Codec α}

theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩

end Fast
end Codec
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLLogic.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}

variable {S : Signals σ} {w k l m : ℕ}

theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ

theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit

variable {a b c : σ → Bool}

theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))

theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _

theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

end Bit

namespace Test

variable {P Q : σ → Prop}

theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)

theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)

theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _

theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)

theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

end Test

section Comp

variable {c : Codec τ} {y : σ → τ}

end Comp

section CompWord

variable [Finite I] {u : σ → I → Bool}

end CompWord

theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)

section Cover

variable [Finite I] {P : I → σ → Prop}

end Cover

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr
    (fun _ => ⟨fun ha => c.inj (funext ha), by simp +contextual⟩)

@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl

@[simp] theorem len_trivial [Subsingleton α] : (Codec.trivial α).len = 0 := by
  change Nat.card Empty = 0
  simp

@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl

@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl

@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl

end Codec
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}

variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)

/-- One derivation of all the low `n` bits of `x`. -/
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)

namespace Low

variable {x y : σ → ℤ}

theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk

theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h

theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h

theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)

theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)

theorem cut (h : Low w S k n x) (hle : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hle,rfl⟩)

theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩

theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)

theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩

theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)

theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩

theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have h' : Low w T 0 n x := input Set.subset_union_left
  have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
  apply after _ (Makes.union h ha)
  simpa only [Nat.mul_one, Nat.zero_add] using
    of_bit (x:=fun s => if a s then x s else 0) (fun i hi =>
      (Bit.ite ha'.test (h'.bit hi) (.const (k:=0) (Int.testBit 0 i))).congr
        (by intro s; cases a s <;> rfl))

private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

private def parity (a b c : Bool) : Bool := xor (xor a b) c

private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega

theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)

theorem add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)

theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)

theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)

private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]

theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih (h'.cut (by omega)) g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        omega)

end Low

namespace Digits

variable {x y : σ → ℤ}

theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)

theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]

theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx

theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd

theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd

theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd

theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)

theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)

theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)

end Digits

namespace Codec

@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp

theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩

end Codec

theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h

theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq (g.signed n hy)

/-- Specialization of `Digits` to naturals. -/
def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)

namespace NDigits

variable {x y : σ → ℕ}

theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h

theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i

theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk

theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _

theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s

theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s

theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)

theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)

theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)

end NDigits

namespace Codec

@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp

@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _

theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)

theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h

end Codec

theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)

namespace Codec

theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))

theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩

theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)

end Codec
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorGraded.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

variable {σ α β I : Type}

namespace Budget

variable (b : Budget) {n m : ℕ}

theorem pow' (n : ℕ) {k} (hk : k ≤ 32) : b.fuel n ^ k ≤ b.fuel (n+1) :=
  le_trans (Nat.pow_le_pow_right (by have := b.big n; omega) hk) (b.pow n)

theorem jump (n) : 4096 * b.fuel n ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (b.big n)
  _ ≤ _ := b.pow' n (by decide)

theorem mono : Monotone b.fuel :=
  monotone_nat_of_le_succ fun n => by have := b.jump n; omega

theorem base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)

theorem square (n) : 4096 * b.fuel n ≤ b.fuel n ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (b.big n)

end Budget
end Graded
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorNumeric.lean

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)

theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits

theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩

  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩

end Graded
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end



theorem solution :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep
