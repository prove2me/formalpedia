-- Prove2me | solution 1 for Prove2MeErdosHammerConvexDensities.binary_probability
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T09:16:20.611909+00:00
-- url     : https://prove2.me/submissions/1d3489be-8acd-4628-9ddc-61757c98f6eb

import Definitions.hex_de.hex_25.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities
open scoped BigOperators

namespace HammerK

def phi (l1 l2 l3 bu bv bw : Bool) : Bool :=
  match l1, l2, l3 with
  | true, true, true => !bv
  | false, true, false => !bw
  | true, false, false => !bu
  | true, false, true => bw
  | false, false, false => bv
  | false, true, true => bu
  | _, _, _ => false

def consB (l1 l2 l3 : Bool) : Bool := !(l1 && l2 && !l3) && !(!l1 && !l2 && l3)

def bitB (bx bY l : Bool) : Bool := (bx || !bY || l) && (!bx || bY || !l)

def all2 (p : Bool → Bool) : Bool := p false && p true

theorem of_all2 {p : Bool → Bool} (h : all2 p = true) (b : Bool) : p b = true := by
  unfold all2 at h
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

def ok10 (L1 L2 L3 L4 L5 L6 Ba Bb Bc Bi : Bool) : Bool :=
  !(consB L1 L2 L3 && consB L1 L4 L5 && consB L4 L6 L2 && consB L5 L6 L3 &&
    bitB Ba Bb L1 && bitB Ba Bc L5 && bitB Bb Bc L4 &&
    bitB Ba Bi L3 && bitB Bb Bi L2 && bitB Bc Bi L6 &&
    (phi L1 L2 L3 Ba Bb Bi == phi L1 L4 L5 Ba Bb Bc) &&
    (phi L4 L6 L2 Bb Bc Bi == phi L1 L4 L5 Ba Bb Bc) &&
    (phi (!L5) L3 L6 Bc Ba Bi == phi L1 L4 L5 Ba Bb Bc))

theorem ok10_all :
    (all2 fun L1 => all2 fun L2 => all2 fun L3 => all2 fun L4 => all2 fun L5 =>
     all2 fun L6 => all2 fun Ba => all2 fun Bb => all2 fun Bc => all2 fun Bi =>
       ok10 L1 L2 L3 L4 L5 L6 Ba Bb Bc Bi) = true := rfl

theorem phi_no_inside :
    ∀ L1 L2 L3 L4 L5 L6 Ba Bb Bc Bi : Bool,
    consB L1 L2 L3 = true → consB L1 L4 L5 = true →
    consB L4 L6 L2 = true → consB L5 L6 L3 = true →
    bitB Ba Bb L1 = true → bitB Ba Bc L5 = true → bitB Bb Bc L4 = true →
    bitB Ba Bi L3 = true → bitB Bb Bi L2 = true → bitB Bc Bi L6 = true →
    phi L1 L2 L3 Ba Bb Bi = phi L1 L4 L5 Ba Bb Bc →
    phi L4 L6 L2 Bb Bc Bi = phi L1 L4 L5 Ba Bb Bc →
    phi (!L5) L3 L6 Bc Ba Bi = phi L1 L4 L5 Ba Bb Bc → False := by
  intro L1 L2 L3 L4 L5 L6 Ba Bb Bc Bi c1 c2 c3 c4 b1 b2 b3 b4 b5 b6 p1 p2 p3
  have h := of_all2 (of_all2 (of_all2 (of_all2 (of_all2 (of_all2 (of_all2 (of_all2 (of_all2
    (of_all2 ok10_all L1) L2) L3) L4) L5) L6) Ba) Bb) Bc) Bi
  simp [ok10, c1, c2, c3, c4, b1, b2, b3, b4, b5, b6, p1, p2, p3] at h

open scoped Classical

variable {d : ℕ}

theorem lex_irrefl (a : Word d) : ¬ LexLt a a := by
  rintro ⟨i, h1, h2, -⟩; rw [h1] at h2; exact Bool.false_ne_true h2

theorem lex_asymm {a b : Word d} (h : LexLt a b) : ¬ LexLt b a := by
  obtain ⟨i, h1, h2, h3⟩ := h
  rintro ⟨i', h1', h2', h3'⟩
  rcases lt_trichotomy i i' with hi | hi | hi
  · have := h3' i hi; rw [h1, h2] at this; exact Bool.noConfusion this
  · subst hi; rw [h2] at h1'; exact Bool.noConfusion h1'
  · have := h3 i' hi; rw [h1', h2'] at this; exact Bool.noConfusion this

theorem lex_trans {a b c : Word d} (h : LexLt a b) (h' : LexLt b c) : LexLt a c := by
  obtain ⟨i, h1, h2, h3⟩ := h
  obtain ⟨i', h1', h2', h3'⟩ := h'
  rcases lt_trichotomy i i' with hi | hi | hi
  · refine ⟨i, h1, ?_, fun j hj => ?_⟩
    · rw [← h3' i hi]; exact h2
    · rw [h3 j hj, h3' j (hj.trans hi)]
  · subst hi; rw [h2] at h1'; exact Bool.noConfusion h1'
  · refine ⟨i', ?_, h2', fun j hj => ?_⟩
    · rw [h3 i' hi]; exact h1'
    · rw [h3 j (hj.trans hi), h3' j hj]

theorem lex_total {a b : Word d} (h : a ≠ b) : LexLt a b ∨ LexLt b a := by
  let s : Set (Fin d) := {i | a i ≠ b i}
  have hex : s.Nonempty := by
    by_contra hc; exact h (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
  let i := WellFounded.min wellFounded_lt s hex
  have hi : a i ≠ b i := WellFounded.min_mem wellFounded_lt s hex
  have hlt : ∀ j, j < i → a j = b j := by
    intro j hj; by_contra hc
    exact WellFounded.not_lt_min wellFounded_lt s hc hj
  cases ha : a i <;> cases hb : b i
  · rw [ha, hb] at hi; exact absurd rfl hi
  · exact Or.inl ⟨i, ha, hb, hlt⟩
  · exact Or.inr ⟨i, hb, ha, fun j hj => (hlt j hj).symm⟩
  · rw [ha, hb] at hi; exact absurd rfl hi

theorem lex_succ (a b : Word (d+1)) :
    LexLt a b ↔ (a 0 = false ∧ b 0 = true) ∨ (a 0 = b 0 ∧ LexLt (Fin.tail a) (Fin.tail b)) := by
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨h1, h2⟩
    | succ i =>
      refine Or.inr ⟨h3 0 (Fin.succ_pos i), i, h1, h2, fun j hj => h3 j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  · rintro (⟨h1, h2⟩ | ⟨h0, i, h1, h2, h3⟩)
    · exact ⟨0, h1, h2, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    · refine ⟨i.succ, h1, h2, fun j hj => ?_⟩
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact h3 j (Fin.succ_lt_succ_iff.mp hj)

theorem up_succ (a b c : Word (d+1)) :
    Up a b c ↔ (a 0 = false ∧ b 0 = false ∧ c 0 = true) ∨
      (a 0 = b 0 ∧ b 0 = c 0 ∧ Up (Fin.tail a) (Fin.tail b) (Fin.tail c)) := by
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨h1, h2, h3⟩
    | succ i =>
      exact Or.inr ⟨(h4 0 (Fin.succ_pos i)).1, (h4 0 (Fin.succ_pos i)).2, i, h1, h2, h3,
        fun j hj => h4 j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h0, h0', i, h1, h2, h3, h4⟩)
    · exact ⟨0, h1, h2, h3, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
    · refine ⟨i.succ, h1, h2, h3, fun j hj => ?_⟩
      cases j using Fin.cases with
      | zero => exact ⟨h0, h0'⟩
      | succ j => exact h4 j (Fin.succ_lt_succ_iff.mp hj)

theorem pt_sorted {p q r : Word d} (hpq : LexLt p q) (hqr : LexLt q r) :
    (PositiveTurn p q r ↔ Up p q r) ∧ (PositiveTurn q r p ↔ Up p q r) ∧
    (PositiveTurn r p q ↔ Up p q r) ∧ (PositiveTurn p r q ↔ ¬ Up p q r) ∧
    (PositiveTurn r q p ↔ ¬ Up p q r) ∧ (PositiveTurn q p r ↔ ¬ Up p q r) := by
  have hpr := lex_trans hpq hqr
  have n1 := lex_asymm hpq
  have n2 := lex_asymm hqr
  have n3 := lex_asymm hpr
  simp only [PositiveTurn, OrderedTurn, ReversedTurn, hpq, hqr, hpr, n1, n2, n3,
    true_and, false_and, and_false, or_false, false_or]

theorem word_eq_iff (x y : Word (d+1)) : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]

theorem lex_same {x y : Word (d+1)} (h : x 0 = y 0) :
    LexLt x y ↔ LexLt (Fin.tail x) (Fin.tail y) := by
  rw [lex_succ, h]; cases y 0 <;> simp

theorem lex_cross {x y : Word (d+1)} (hx : x 0 = false) (hy : y 0 = true) : LexLt x y :=
  (lex_succ x y).2 (Or.inl ⟨hx, hy⟩)

theorem not_lex_cross {x y : Word (d+1)} (hx : x 0 = true) (hy : y 0 = false) :
    ¬ LexLt x y := by
  rw [lex_succ, hx, hy]; simp

theorem up_same {x y z : Word (d+1)} (h1 : x 0 = y 0) (h2 : y 0 = z 0) :
    Up x y z ↔ Up (Fin.tail x) (Fin.tail y) (Fin.tail z) := by
  rw [up_succ, h1, h2]; cases z 0 <;> simp

theorem pt_same {x y z : Word (d+1)} (h1 : x 0 = y 0) (h2 : y 0 = z 0) :
    PositiveTurn x y z ↔ PositiveTurn (Fin.tail x) (Fin.tail y) (Fin.tail z) := by
  have h3 : x 0 = z 0 := h1.trans h2
  simp only [PositiveTurn, OrderedTurn, ReversedTurn, lex_same h1, lex_same h2, lex_same h3,
    lex_same h1.symm, lex_same h2.symm, lex_same h3.symm, up_same h1 h2, up_same h2 h3.symm,
    up_same h3.symm h1, up_same h3 h2.symm, up_same h2.symm h1.symm, up_same h1.symm h3]

def IsUpF {ι : Type*} (f : ι → Word d) : Prop :=
  ∀ a b c, LexLt (f a) (f b) → LexLt (f b) (f c) → Up (f a) (f b) (f c)

def IsDownF {ι : Type*} (f : ι → Word d) : Prop :=
  ∀ a b c, LexLt (f a) (f b) → LexLt (f b) (f c) → ¬ Up (f a) (f b) (f c)

def ConvF {ι : Type*} (f : ι → Word d) : Prop :=
  ∀ i a b c : ι, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
    ¬ StrictlyInside (f i) (f a) (f b) (f c)

section Const
variable {ι : Type*} {f : ι → Word (d+1)} {c : Bool}

theorem conv_const (hc : ∀ i, f i 0 = c) : ConvF f ↔ ConvF (fun i => Fin.tail (f i)) := by
  have key : ∀ a b e, PositiveTurn (f a) (f b) (f e) ↔
      PositiveTurn (Fin.tail (f a)) (Fin.tail (f b)) (Fin.tail (f e)) := fun a b e =>
    pt_same ((hc a).trans (hc b).symm) ((hc b).trans (hc e).symm)
  simp only [ConvF, StrictlyInside, key]

theorem inj_const (hc : ∀ i, f i 0 = c) :
    Function.Injective f ↔ Function.Injective (fun i => Fin.tail (f i)) := by
  constructor
  · intro h a b hab; exact h ((word_eq_iff _ _).2 ⟨(hc a).trans (hc b).symm, hab⟩)
  · intro h a b hab; exact h (((word_eq_iff _ _).1 hab).2)

theorem up_const (hc : ∀ i, f i 0 = c) : IsUpF f ↔ IsUpF (fun i => Fin.tail (f i)) := by
  have k1 : ∀ a b, LexLt (f a) (f b) ↔ LexLt (Fin.tail (f a)) (Fin.tail (f b)) := fun a b =>
    lex_same ((hc a).trans (hc b).symm)
  have k2 : ∀ a b e, Up (f a) (f b) (f e) ↔
      Up (Fin.tail (f a)) (Fin.tail (f b)) (Fin.tail (f e)) :=
    fun a b e => up_same ((hc a).trans (hc b).symm) ((hc b).trans (hc e).symm)
  simp only [IsUpF, k1, k2]

theorem down_const (hc : ∀ i, f i 0 = c) : IsDownF f ↔ IsDownF (fun i => Fin.tail (f i)) := by
  have k1 : ∀ a b, LexLt (f a) (f b) ↔ LexLt (Fin.tail (f a)) (Fin.tail (f b)) := fun a b =>
    lex_same ((hc a).trans (hc b).symm)
  have k2 : ∀ a b e, Up (f a) (f b) (f e) ↔
      Up (Fin.tail (f a)) (Fin.tail (f b)) (Fin.tail (f e)) :=
    fun a b e => up_same ((hc a).trans (hc b).symm) ((hc b).trans (hc e).symm)
  simp only [IsDownF, k1, k2]

end Const

theorem cons_ok {x y z : Word d} (hxy : x ≠ y) (hyz : y ≠ z) (_hxz : x ≠ z) :
    consB (decide (LexLt x y)) (decide (LexLt y z)) (decide (LexLt x z)) = true := by
  by_cases h1 : LexLt x y <;> by_cases h2 : LexLt y z <;> by_cases h3 : LexLt x z <;>
    simp [consB, h1, h2, h3]
  all_goals first
    | exact h3 (lex_trans h1 h2)
    | exact lex_asymm h3 (lex_trans ((lex_total hyz).resolve_left h2)
        ((lex_total hxy).resolve_left h1))

theorem bit_ok (x y : Word (d+1)) : bitB (x 0) (y 0) (decide (LexLt x y)) = true := by
  cases hx : x 0 <;> cases hy : y 0
  · simp [bitB]
  · simp [bitB, lex_cross hx hy]
  · simp [bitB, not_lex_cross hx hy]
  · simp [bitB]

theorem dec_rev {x y : Word d} (h : x ≠ y) :
    decide (LexLt y x) = !decide (LexLt x y) := by
  rcases lex_total h with h1 | h1
  · simp [h1, lex_asymm h1]
  · simp [h1, lex_asymm h1]

theorem not_up_011 {x y z : Word (d+1)} (hx : x 0 = false) (hy : y 0 = true) : ¬ Up x y z := by
  rw [up_succ, hx, hy]; simp

theorem bit_mono {x y : Word (d+1)} (h : LexLt x y) (hx : x 0 = true) : y 0 = true := by
  rcases (lex_succ x y).1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [hx] at h1; exact Bool.noConfusion h1
  · rw [← h1, hx]

theorem bit_mono' {x y : Word (d+1)} (h : LexLt x y) (hy : y 0 = false) : x 0 = false := by
  cases hx : x 0
  · rfl
  · rw [bit_mono h hx] at hy; exact Bool.noConfusion hy

theorem ne_of_lex {ι : Type*} {f : ι → Word d} {x y : ι} (h : LexLt (f x) (f y)) : x ≠ y := by
  rintro rfl; exact lex_irrefl _ h

section Split
variable {ι : Type*} (f : ι → Word (d+1)) (β : ι → Bool) (hβ : ∀ i, f i 0 = β i)
include hβ

theorem up_sorted_split
    (hU : IsUpF (fun i : {i // β i = false} => Fin.tail (f i)))
    (hD : IsDownF (fun i : {i // ¬ β i = false} => Fin.tail (f i)))
    {a b c : ι} (hab : LexLt (f a) (f b)) (hbc : LexLt (f b) (f c)) :
    Up (f a) (f b) (f c) ↔ f b 0 = false := by
  rw [up_succ]
  rw [lex_succ] at hab hbc
  cases ha : f a 0 <;> cases hb : f b 0 <;> cases hc : f c 0 <;>
    simp only [ha, hb, hc, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
      true_and, and_true, or_false, false_or, iff_true, iff_false] at hab hbc ⊢
  · exact hU ⟨a, (hβ a).symm.trans ha⟩ ⟨b, (hβ b).symm.trans hb⟩ ⟨c, (hβ c).symm.trans hc⟩ hab hbc
  · exact hD ⟨a, by rw [← hβ, ha]; simp⟩ ⟨b, by rw [← hβ, hb]; simp⟩
      ⟨c, by rw [← hβ, hc]; simp⟩ hab hbc

theorem pt_phi
    (hU : IsUpF (fun i : {i // β i = false} => Fin.tail (f i)))
    (hD : IsDownF (fun i : {i // ¬ β i = false} => Fin.tail (f i)))
    {u v w : ι} (huv : f u ≠ f v) (hvw : f v ≠ f w) (huw : f u ≠ f w) :
    PositiveTurn (f u) (f v) (f w) ↔
      phi (decide (LexLt (f u) (f v))) (decide (LexLt (f v) (f w))) (decide (LexLt (f u) (f w)))
        (f u 0) (f v 0) (f w 0) = true := by
  rcases lex_total huv with h1 | h1 <;> rcases lex_total hvw with h2 | h2 <;>
    rcases lex_total huw with h3 | h3
  · rw [(pt_sorted h1 h2).1, up_sorted_split f β hβ hU hD h1 h2]
    simp [h1, h2, h3, phi]
  · exact absurd (lex_trans h1 h2) (lex_asymm h3)
  · rw [(pt_sorted h3 h2).2.2.2.1, up_sorted_split f β hβ hU hD h3 h2]
    simp [h1, lex_asymm h2, h3, phi]
  · rw [(pt_sorted h3 h1).2.1, up_sorted_split f β hβ hU hD h3 h1]
    simp [h1, lex_asymm h2, lex_asymm h3, phi]
  · rw [(pt_sorted h1 h3).2.2.2.2.2, up_sorted_split f β hβ hU hD h1 h3]
    simp [lex_asymm h1, h2, h3, phi]
  · rw [(pt_sorted h2 h3).2.2.1, up_sorted_split f β hβ hU hD h2 h3]
    simp [lex_asymm h1, h2, lex_asymm h3, phi]
  · exact absurd (lex_trans h2 h1) (lex_asymm h3)
  · rw [(pt_sorted h2 h1).2.2.2.2.1, up_sorted_split f β hβ hU hD h2 h1]
    simp [lex_asymm h1, lex_asymm h2, lex_asymm h3, phi]

theorem conv_of_split (hinj : Function.Injective f)
    (hU : IsUpF (fun i : {i // β i = false} => Fin.tail (f i)))
    (hD : IsDownF (fun i : {i // ¬ β i = false} => Fin.tail (f i))) : ConvF f := by
  intro i a b c hia hib hic hab hac hbc hin
  have nia := hinj.ne hia
  have nib := hinj.ne hib
  have nic := hinj.ne hic
  have nab := hinj.ne hab
  have nac := hinj.ne hac
  have nbc := hinj.ne hbc
  unfold StrictlyInside at hin
  rw [pt_phi f β hβ hU hD nab (Ne.symm nib) (Ne.symm nia), pt_phi f β hβ hU hD nab nbc nac,
    pt_phi f β hβ hU hD nbc (Ne.symm nic) (Ne.symm nib),
    pt_phi f β hβ hU hD (Ne.symm nac) (Ne.symm nia) (Ne.symm nic), dec_rev nac] at hin
  exact phi_no_inside _ _ _ _ _ _ _ _ _ _
    (cons_ok nab (Ne.symm nib) (Ne.symm nia)) (cons_ok nab nbc nac)
    (cons_ok nbc (Ne.symm nic) (Ne.symm nib)) (cons_ok nac (Ne.symm nic) (Ne.symm nia))
    (bit_ok (f a) (f b)) (bit_ok (f a) (f c)) (bit_ok (f b) (f c))
    (bit_ok (f a) (f i)) (bit_ok (f b) (f i)) (bit_ok (f c) (f i))
    (Bool.eq_iff_iff.mpr hin.1) (Bool.eq_iff_iff.mpr hin.2.1) (Bool.eq_iff_iff.mpr hin.2.2)

theorem split_of_conv (hc : ConvF f)
    (h0 : ∃ i, β i = false) (h1 : ∃ i, β i = true) :
    IsUpF (fun i : {i // β i = false} => Fin.tail (f i)) ∧
    IsDownF (fun i : {i // ¬ β i = false} => Fin.tail (f i)) := by
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc'⟩ hab hbc
    by_contra hup
    obtain ⟨s, hs⟩ := h1
    rw [← hβ] at ha hb hc' hs
    have pq : LexLt (f a) (f b) := (lex_same (ha.trans hb.symm)).2 hab
    have qr : LexLt (f b) (f c) := (lex_same (hb.trans hc'.symm)).2 hbc
    have rs : LexLt (f c) (f s) := lex_cross hc' hs
    have pr := lex_trans pq qr
    have qs := lex_trans qr rs
    have nup : ¬ Up (f a) (f b) (f c) := by
      rw [up_same (ha.trans hb.symm) (hb.trans hc'.symm)]; exact hup
    have u1 : Up (f a) (f c) (f s) := (up_succ _ _ _).2 (Or.inl ⟨ha, hc', hs⟩)
    have u2 : Up (f b) (f c) (f s) := (up_succ _ _ _).2 (Or.inl ⟨hb, hc', hs⟩)
    have u3 : Up (f a) (f b) (f s) := (up_succ _ _ _).2 (Or.inl ⟨ha, hb, hs⟩)
    apply hc b a c s (ne_of_lex pq).symm (ne_of_lex qr) (ne_of_lex qs) (ne_of_lex pr)
      (ne_of_lex (lex_trans pr rs)) (ne_of_lex rs)
    unfold StrictlyInside
    rw [(pt_sorted pq qr).2.2.2.1, (pt_sorted pr rs).1, (pt_sorted qr rs).2.1,
      (pt_sorted pq qs).2.2.1]
    exact ⟨iff_of_true nup u1, iff_of_true u2 u1, iff_of_true u3 u1⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc'⟩ hab hbc hup
    obtain ⟨s, hs⟩ := h0
    simp only [Bool.not_eq_false] at ha hb hc'
    rw [← hβ] at ha hb hc' hs
    have pq : LexLt (f a) (f b) := (lex_same (ha.trans hb.symm)).2 hab
    have qr : LexLt (f b) (f c) := (lex_same (hb.trans hc'.symm)).2 hbc
    have sp : LexLt (f s) (f a) := lex_cross hs ha
    have pr := lex_trans pq qr
    have sq := lex_trans sp pq
    have upq : Up (f a) (f b) (f c) := by
      rw [up_same (ha.trans hb.symm) (hb.trans hc'.symm)]; exact hup
    apply hc b s a c (ne_of_lex sq).symm (ne_of_lex pq).symm (ne_of_lex qr) (ne_of_lex sp)
      (ne_of_lex (lex_trans sq qr)) (ne_of_lex pr)
    unfold StrictlyInside
    rw [(pt_sorted sp pq).1, (pt_sorted sp pr).1, (pt_sorted pq qr).2.2.2.1,
      (pt_sorted sq qr).2.2.1]
    exact ⟨iff_of_false (not_up_011 hs ha) (not_up_011 hs ha), iff_of_false (not_not.2 upq)
      (not_up_011 hs ha), iff_of_false (not_up_011 hs hb) (not_up_011 hs ha)⟩

theorem inj_split : Function.Injective f ↔
    Function.Injective (fun i : {i // β i = false} => Fin.tail (f i)) ∧
    Function.Injective (fun i : {i // ¬ β i = false} => Fin.tail (f i)) := by
  constructor
  · intro h
    refine ⟨fun a b hab => Subtype.ext (h ((word_eq_iff _ _).2 ⟨?_, hab⟩)),
      fun a b hab => Subtype.ext (h ((word_eq_iff _ _).2 ⟨?_, hab⟩))⟩
    · rw [hβ, hβ, a.2, b.2]
    · rw [hβ, hβ]; have := a.2; have := b.2; simp_all
  · rintro ⟨h0, h1⟩ a b hab
    obtain ⟨hb0, ht⟩ := (word_eq_iff _ _).1 hab
    rw [hβ, hβ] at hb0
    cases ha : β a
    · have hb : β b = false := hb0 ▸ ha
      exact congrArg Subtype.val (h0 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) ht)
    · have hb : β b = true := hb0 ▸ ha
      exact congrArg Subtype.val (h1 (a₁ := ⟨a, by simp [ha]⟩) (a₂ := ⟨b, by simp [hb]⟩) ht)

theorem conv_split (h0 : ∃ i, β i = false) (h1 : ∃ i, β i = true) :
    (Function.Injective f ∧ ConvF f) ↔
    ((Function.Injective (fun i : {i // β i = false} => Fin.tail (f i)) ∧
        IsUpF (fun i : {i // β i = false} => Fin.tail (f i))) ∧
      (Function.Injective (fun i : {i // ¬ β i = false} => Fin.tail (f i)) ∧
        IsDownF (fun i : {i // ¬ β i = false} => Fin.tail (f i)))) := by
  rw [inj_split f β hβ]
  constructor
  · rintro ⟨hi, hc⟩
    have := split_of_conv f β hβ hc h0 h1
    exact ⟨⟨hi.1, this.1⟩, ⟨hi.2, this.2⟩⟩
  · rintro ⟨⟨hi0, hU⟩, ⟨hi1, hD⟩⟩
    exact ⟨⟨hi0, hi1⟩, conv_of_split f β hβ ((inj_split f β hβ).2 ⟨hi0, hi1⟩) hU hD⟩

theorem up_split (h0 : ∃ i, β i = false) :
    (Function.Injective f ∧ IsUpF f) ↔
    ((Function.Injective (fun i : {i // β i = false} => Fin.tail (f i)) ∧
        IsUpF (fun i : {i // β i = false} => Fin.tail (f i))) ∧
      (Function.Injective (fun i : {i // ¬ β i = false} => Fin.tail (f i)) ∧
        ∀ a b : {i // ¬ β i = false}, a = b)) := by
  rw [inj_split f β hβ]
  constructor
  · rintro ⟨hi, hu⟩
    have hinj : Function.Injective f := (inj_split f β hβ).2 hi
    refine ⟨⟨hi.1, ?_⟩, ⟨hi.2, ?_⟩⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
      rw [← hβ] at ha hb hc
      have := hu a b c ((lex_same (ha.trans hb.symm)).2 hab) ((lex_same (hb.trans hc.symm)).2 hbc)
      exact (up_same (ha.trans hb.symm) (hb.trans hc.symm)).1 this
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      by_contra hne
      have hab : a ≠ b := fun e => hne (Subtype.ext e)
      obtain ⟨s, hs⟩ := h0
      simp only [Bool.not_eq_false] at ha hb
      rw [← hβ] at ha hb hs
      rcases lex_total (hinj.ne hab) with h | h
      · exact not_up_011 hs ha (hu s a b (lex_cross hs ha) h)
      · exact not_up_011 hs hb (hu s b a (lex_cross hs hb) h)
  · rintro ⟨⟨hi0, hU⟩, ⟨hi1, hS⟩⟩
    refine ⟨⟨hi0, hi1⟩, ?_⟩
    intro a b c hab hbc
    cases hb : f b 0
    · have ha := bit_mono' hab hb
      cases hc : f c 0
      · have := hU ⟨a, (hβ a).symm.trans ha⟩ ⟨b, (hβ b).symm.trans hb⟩ ⟨c, (hβ c).symm.trans hc⟩
          ((lex_same (ha.trans hb.symm)).1 hab) ((lex_same (hb.trans hc.symm)).1 hbc)
        exact (up_same (ha.trans hb.symm) (hb.trans hc.symm)).2 this
      · exact (up_succ _ _ _).2 (Or.inl ⟨ha, hb, hc⟩)
    · have hc := bit_mono hbc hb
      exfalso
      have := hS ⟨b, by rw [← hβ, hb]; simp⟩ ⟨c, by rw [← hβ, hc]; simp⟩
      exact ne_of_lex hbc (congrArg Subtype.val this)

theorem down_split (h1 : ∃ i, β i = true) :
    (Function.Injective f ∧ IsDownF f) ↔
    ((Function.Injective (fun i : {i // β i = false} => Fin.tail (f i)) ∧
        ∀ a b : {i // β i = false}, a = b) ∧
      (Function.Injective (fun i : {i // ¬ β i = false} => Fin.tail (f i)) ∧
        IsDownF (fun i : {i // ¬ β i = false} => Fin.tail (f i)))) := by
  rw [inj_split f β hβ]
  constructor
  · rintro ⟨hi, hu⟩
    have hinj : Function.Injective f := (inj_split f β hβ).2 hi
    refine ⟨⟨hi.1, ?_⟩, ⟨hi.2, ?_⟩⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      by_contra hne
      have hab : a ≠ b := fun e => hne (Subtype.ext e)
      obtain ⟨s, hs⟩ := h1
      rw [← hβ] at ha hb hs
      rcases lex_total (hinj.ne hab) with h | h
      · exact hu a b s h (lex_cross hb hs) ((up_succ _ _ _).2 (Or.inl ⟨ha, hb, hs⟩))
      · exact hu b a s h (lex_cross ha hs) ((up_succ _ _ _).2 (Or.inl ⟨hb, ha, hs⟩))
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
      simp only [Bool.not_eq_false] at ha hb hc
      rw [← hβ] at ha hb hc
      have := hu a b c ((lex_same (ha.trans hb.symm)).2 hab) ((lex_same (hb.trans hc.symm)).2 hbc)
      rwa [up_same (ha.trans hb.symm) (hb.trans hc.symm)] at this
  · rintro ⟨⟨hi0, hS⟩, ⟨hi1, hD⟩⟩
    refine ⟨⟨hi0, hi1⟩, ?_⟩
    intro a b c hab hbc
    cases hb : f b 0
    · have ha := bit_mono' hab hb
      exfalso
      have := hS ⟨a, (hβ a).symm.trans ha⟩ ⟨b, (hβ b).symm.trans hb⟩
      exact ne_of_lex hab (congrArg Subtype.val this)
    · have hc := bit_mono hbc hb
      cases ha : f a 0
      · exact not_up_011 ha hb
      · have := hD ⟨a, by rw [← hβ, ha]; simp⟩ ⟨b, by rw [← hβ, hb]; simp⟩
          ⟨c, by rw [← hβ, hc]; simp⟩
          ((lex_same (ha.trans hb.symm)).1 hab) ((lex_same (hb.trans hc.symm)).1 hbc)
        rwa [up_same (ha.trans hb.symm) (hb.trans hc.symm)]

end Split

/-! ### Part C: Counting & Recurrences -/

def GoodU {ι : Type} (f : ι → Word d) : Prop := Function.Injective f ∧ IsUpF f
def GoodD {ι : Type} (f : ι → Word d) : Prop := Function.Injective f ∧ IsDownF f
def GoodV {ι : Type} (f : ι → Word d) : Prop := Function.Injective f ∧ ConvF f
def GoodS {ι : Type} (f : ι → Word d) : Prop := Function.Injective f ∧ ∀ a b : ι, a = b

noncomputable def U (j d : ℕ) : ℕ := Fintype.card {f : Fin j → Word d // GoodU f}
noncomputable def D (j d : ℕ) : ℕ := Fintype.card {f : Fin j → Word d // GoodD f}
noncomputable def V (k d : ℕ) : ℕ := Fintype.card {f : Fin k → Word d // GoodV f}

theorem card_word (d : ℕ) : Fintype.card (Word d) = 2 ^ d := by simp [Word]

noncomputable def reindexEquiv {ι₁ ι₂ : Type} (e : ι₁ ≃ ι₂) (P1 : (ι₁ → Word d) → Prop)
    (P2 : (ι₂ → Word d) → Prop) (hP : ∀ f : ι₂ → Word d, P1 (f ∘ e) ↔ P2 f) :
    {f : ι₂ → Word d // P2 f} ≃ {f : ι₁ → Word d // P1 f} where
  toFun x := ⟨x.1 ∘ e, (hP x.1).2 x.2⟩
  invFun y := ⟨y.1 ∘ e.symm, (hP (y.1 ∘ e.symm)).1 (by
    have : (y.1 ∘ e.symm) ∘ e = y.1 := funext fun i => by simp
    rw [this]; exact y.2)⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv y := Subtype.ext (funext fun i => by simp)

theorem inj_comp_equiv {ι₁ ι₂ : Type} (e : ι₁ ≃ ι₂) (f : ι₂ → Word d) :
    Function.Injective (f ∘ e) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    have := h (a₁ := e.symm x) (a₂ := e.symm y) (by simp [hxy])
    simpa using congrArg e this
  · exact fun h => h.comp e.injective

theorem goodU_comp {ι₁ ι₂ : Type} (e : ι₁ ≃ ι₂) (f : ι₂ → Word d) :
    GoodU (f ∘ e) ↔ GoodU f := by
  refine and_congr (inj_comp_equiv e f) ⟨fun h a b c h1 h2 => ?_, fun h a b c h1 h2 => h _ _ _ h1 h2⟩
  simpa using h (e.symm a) (e.symm b) (e.symm c) (by simpa using h1) (by simpa using h2)

theorem goodD_comp {ι₁ ι₂ : Type} (e : ι₁ ≃ ι₂) (f : ι₂ → Word d) :
    GoodD (f ∘ e) ↔ GoodD f := by
  refine and_congr (inj_comp_equiv e f) ⟨fun h a b c h1 h2 => ?_, fun h a b c h1 h2 => h _ _ _ h1 h2⟩
  simpa using h (e.symm a) (e.symm b) (e.symm c) (by simpa using h1) (by simpa using h2)

theorem goodV_comp {ι₁ ι₂ : Type} (e : ι₁ ≃ ι₂) (f : ι₂ → Word d) :
    GoodV (f ∘ e) ↔ GoodV f := by
  refine and_congr (inj_comp_equiv e f) ⟨fun h i a b c h1 h2 h3 h4 h5 h6 => ?_,
    fun h i a b c h1 h2 h3 h4 h5 h6 => h _ _ _ _ (e.injective.ne h1) (e.injective.ne h2)
      (e.injective.ne h3) (e.injective.ne h4) (e.injective.ne h5) (e.injective.ne h6)⟩
  have := h (e.symm i) (e.symm a) (e.symm b) (e.symm c) (e.symm.injective.ne h1)
    (e.symm.injective.ne h2) (e.symm.injective.ne h3) (e.symm.injective.ne h4)
    (e.symm.injective.ne h5) (e.symm.injective.ne h6)
  simpa using this

theorem card_goodU (d : ℕ) {ι : Type} [Fintype ι]
    {inst : Fintype {f : ι → Word d // GoodU f}} {m : ℕ} (h : Fintype.card ι = m) :
    @Fintype.card {f : ι → Word d // GoodU f} inst = U m d := by
  unfold U
  convert Fintype.card_congr
    (reindexEquiv (Fintype.equivFinOfCardEq h) GoodU GoodU (goodU_comp _)).symm

theorem card_goodD (d : ℕ) {ι : Type} [Fintype ι]
    {inst : Fintype {f : ι → Word d // GoodD f}} {m : ℕ} (h : Fintype.card ι = m) :
    @Fintype.card {f : ι → Word d // GoodD f} inst = D m d := by
  unfold D
  convert Fintype.card_congr
    (reindexEquiv (Fintype.equivFinOfCardEq h) GoodD GoodD (goodD_comp _)).symm

theorem card_sub_one (d : ℕ) {ι : Type} [Fintype ι]
    {inst : Fintype {g : ι → Word d // GoodS g}}
    (h : Fintype.card ι = 1) :
    @Fintype.card {g : ι → Word d // GoodS g} inst = 2 ^ d := by
  have hall : ∀ a b : ι, a = b := Fintype.card_le_one_iff.mp (by omega)
  have hp : ∀ g : ι → Word d, GoodS g :=
    fun _ => ⟨fun a b _ => hall a b, hall⟩
  have h1 : @Fintype.card {g : ι → Word d // GoodS g} inst =
      Fintype.card (ι → Word d) := by
    convert Fintype.card_congr (Equiv.subtypeUnivEquiv hp)
  rw [h1, Fintype.card_fun, card_word, h, pow_one]

theorem card_sub_gt_one (d : ℕ) {ι : Type} [Fintype ι]
    {inst : Fintype {g : ι → Word d // GoodS g}}
    (h : 1 < Fintype.card ι) :
    @Fintype.card {g : ι → Word d // GoodS g} inst = 0 := by
  rw [@Fintype.card_eq_zero_iff _ inst]
  refine ⟨fun ⟨_, _, hall⟩ => ?_⟩
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h
  exact hab (hall a b)

theorem U_zero (d : ℕ) : U 0 d = 1 := by
  unfold U
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun f : Fin 0 → Word d =>
    ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩))]
  simp

theorem D_zero (d : ℕ) : D 0 d = 1 := by
  unfold D
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun f : Fin 0 → Word d =>
    ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩))]
  simp

theorem U_one (d : ℕ) : U 1 d = 2 ^ d := by
  unfold U
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun f : Fin 1 → Word d =>
    ⟨fun a b _ => Subsingleton.elim a b,
      fun a b _ hab _ => absurd (Subsingleton.elim a b ▸ hab) (lex_irrefl _)⟩))]
  rw [Fintype.card_fun, card_word, Fintype.card_fin, pow_one]

theorem D_one (d : ℕ) : D 1 d = 2 ^ d := by
  unfold D
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun f : Fin 1 → Word d =>
    ⟨fun a b _ => Subsingleton.elim a b,
      fun a b _ hab _ => absurd (Subsingleton.elim a b ▸ hab) (lex_irrefl _)⟩))]
  rw [Fintype.card_fun, card_word, Fintype.card_fin, pow_one]

noncomputable def zeroSet {m : ℕ} (f : Fin m → Word (d+1)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => f i 0 = false)

noncomputable def βS {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : Bool :=
  if i ∈ S then false else true

noncomputable def mkF {m : ℕ} (S : Finset (Fin m)) (g : Fin m → Word d) : Fin m → Word (d+1) :=
  fun i => Fin.cons (βS S i) (g i)

theorem zeroSet_eq_iff {m : ℕ} (f : Fin m → Word (d+1)) (S : Finset (Fin m)) :
    zeroSet f = S ↔ ∀ i, f i 0 = βS S i := by
  constructor
  · intro h i
    have hi : i ∈ zeroSet f ↔ i ∈ S := by rw [h]
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hS : i ∈ S
    · simp [βS, hS, hi.2 hS]
    · simp only [βS, hS, ↓reduceIte]
      cases hf : f i 0
      · exact absurd (hi.1 hf) hS
      · rfl
  · intro h
    ext i
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, h i, βS]
    by_cases hS : i ∈ S <;> simp [hS]

theorem zeroSet_mkF {m : ℕ} (S : Finset (Fin m)) (g : Fin m → Word d) :
    zeroSet (mkF S g) = S :=
  (zeroSet_eq_iff _ _).2 fun i => by simp [mkF]

theorem tail_mkF {m : ℕ} (S : Finset (Fin m)) (g : Fin m → Word d) (i : Fin m) :
    Fin.tail (mkF S g i) = g i := by simp [mkF]

theorem mkF_tail {m : ℕ} {f : Fin m → Word (d+1)} {S : Finset (Fin m)} (h : zeroSet f = S) :
    mkF S (fun i => Fin.tail (f i)) = f :=
  funext fun i => by simp only [mkF, ← (zeroSet_eq_iff f S).1 h i, Fin.cons_self_tail]

theorem card_eq_sum_zeroSet {m : ℕ} (P : (Fin m → Word (d+1)) → Prop) :
    Fintype.card {f : Fin m → Word (d+1) // P f} =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        Fintype.card {f : Fin m → Word (d+1) // P f ∧ zeroSet f = S} := by
  have hp : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext S; simp
  rw [hp, ← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun x => ⟨zeroSet x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨y.2.1, y.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, _, rfl⟩⟩ => rfl }

noncomputable def fiberEquiv {m : ℕ} (P : (Fin m → Word (d+1)) → Prop) (S : Finset (Fin m)) :
    {f : Fin m → Word (d+1) // P f ∧ zeroSet f = S} ≃ {g : Fin m → Word d // P (mkF S g)} where
  toFun x := ⟨fun i => Fin.tail (x.1 i), by rw [mkF_tail x.2.2]; exact x.2.1⟩
  invFun y := ⟨mkF S y.1, y.2, zeroSet_mkF S y.1⟩
  left_inv x := Subtype.ext (mkF_tail x.2.2)
  right_inv y := Subtype.ext (funext fun i => tail_mkF S y.1 i)

theorem card_βS_false {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card {i : Fin m // βS S i = false} = S.card := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (p := fun i : Fin m => βS S i = false)
    (q := fun i : Fin m => i ∈ S) (fun i => by simp [βS]))]
  exact Fintype.card_coe S

theorem card_βS_true {m : ℕ} (S : Finset (Fin m)) :
    Fintype.card {i : Fin m // ¬ βS S i = false} = m - S.card := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (p := fun i : Fin m => ¬ βS S i = false)
    (q := fun i : Fin m => i ∈ Sᶜ) (fun i => by simp [βS]))]
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

theorem card_split_prod {m : ℕ} (S : Finset (Fin m))
    (P : (Fin m → Word (d+1)) → Prop)
    (Q0 : ({i : Fin m // βS S i = false} → Word d) → Prop)
    (Q1 : ({i : Fin m // ¬ βS S i = false} → Word d) → Prop)
    (hiff : ∀ g : Fin m → Word d, P (mkF S g) ↔
      Q0 (fun i => g i.1) ∧ Q1 (fun i => g i.1)) :
    Fintype.card {f : Fin m → Word (d+1) // P f ∧ zeroSet f = S} =
      Fintype.card {g0 // Q0 g0} * Fintype.card {g1 // Q1 g1} := by
  rw [Fintype.card_congr (fiberEquiv P S), ← Fintype.card_prod]
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin m => βS S i = false) (fun _ => Word d)
  have he : ∀ g : Fin m → Word d, P (mkF S g) ↔ Q0 (e g).1 ∧ Q1 (e g).2 := hiff
  exact Fintype.card_congr ((Equiv.subtypeEquiv e (fun g => he g)).trans Equiv.subtypeProdEquivProd)

theorem exists_βS_of_card {m : ℕ} (S : Finset (Fin m)) (h0 : S.card ≠ 0) (hm : S.card ≠ m) :
    (∃ i, βS S i = false) ∧ (∃ i, βS S i = true) := by
  have hle : S.card ≤ m := by simpa using S.card_le_univ
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
  have hc : 0 < Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨i1, hi1⟩ := Finset.card_pos.mp hc
  rw [Finset.mem_compl] at hi1
  exact ⟨⟨i0, by simp [βS, hi0]⟩, ⟨i1, by simp [βS, hi1]⟩⟩

theorem sum_range_split {m : ℕ} (hm : 2 ≤ m) (G : ℕ → ℕ) :
    ∑ j ∈ Finset.range (m + 1), G j = G 0 + G m + ∑ j ∈ Finset.Ico 1 m, G j := by
  have hset : Finset.range (m + 1) = insert 0 (insert m (Finset.Ico 1 m)) := by
    ext j; simp; omega
  rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), add_assoc]

theorem U_rec (m d : ℕ) (hm : 2 ≤ m) :
    U m (d+1) = 2 * U m d + m * 2 ^ d * U (m - 1) d := by
  unfold U at *
  set FU : ℕ → ℕ := fun j =>
    if j = 0 ∨ j = m then U m d else if j = m - 1 then U (m - 1) d * 2 ^ d else 0
  rw [card_eq_sum_zeroSet]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      Fintype.card {f : Fin m → Word (d+1) // GoodU f ∧ zeroSet f = S} = FU S.card := by
    intro S _
    by_cases h0 : S.card = 0
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      simp only [Finset.card_empty, FU, true_or, ↓reduceIte]
      rw [Fintype.card_congr (fiberEquiv GoodU ∅)]
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g => ?_)
      have hc : ∀ i : Fin m, (mkF ∅ g i) 0 = true := fun i => by simp [mkF, βS]
      simpa only [GoodU, tail_mkF, Equiv.refl_apply] using and_congr (inj_const hc) (up_const hc)
    · by_cases hM : S.card = m
      · have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hM)
        subst hS
        simp only [Finset.card_univ, Fintype.card_fin, FU, or_true, ↓reduceIte]
        rw [Fintype.card_congr (fiberEquiv GoodU Finset.univ)]
        refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g => ?_)
        have hc : ∀ i : Fin m, (mkF Finset.univ g i) 0 = false := fun i => by simp [mkF, βS]
        simpa only [GoodU, tail_mkF, Equiv.refl_apply] using and_congr (inj_const hc) (up_const hc)
      · obtain ⟨e0, _⟩ := exists_βS_of_card S h0 hM
        have hle : S.card ≤ m := by simpa using S.card_le_univ
        simp only [FU, h0, hM, or_self, ↓reduceIte]
        rw [card_split_prod S GoodU GoodU GoodS]
        · rw [card_goodU d (card_βS_false S)]
          by_cases hm1 : S.card = m - 1
          · rw [if_pos hm1, hm1, card_sub_one d]
            rw [card_βS_true S, hm1]; omega
          · rw [if_neg hm1, card_sub_gt_one d, mul_zero]
            rw [card_βS_true S]; omega
        · intro g
          simpa only [GoodU, GoodS, tail_mkF] using
            up_split (mkF S g) (βS S) (fun i => by simp [mkF]) e0
  rw [Finset.sum_congr rfl hfib, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_range_split hm]
  have hmid : ∑ j ∈ Finset.Ico 1 m, m.choose j * FU j = m.choose (m - 1) * FU (m - 1) := by
    refine Finset.sum_eq_single (m - 1) (fun j hj hne => ?_) (fun hnot => ?_)
    · rw [Finset.mem_Ico] at hj
      have : FU j = 0 := by simp [FU, show j ≠ 0 by omega, show j ≠ m by omega, hne]
      rw [this, mul_zero]
    · exfalso; apply hnot; rw [Finset.mem_Ico]; omega
  rw [hmid]
  have hFU0 : FU 0 = U m d := by simp [FU]
  have hFUm : FU m = U m d := by simp [FU]
  have hFUm1 : FU (m - 1) = U (m - 1) d * 2 ^ d := by
    simp [FU, show m - 1 ≠ 0 by omega, show m - 1 ≠ m by omega]
  have hch : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [Nat.choose_zero_right, Nat.choose_self, hFU0, hFUm, hFUm1, hch]
  unfold U; ring

theorem D_rec (m d : ℕ) (hm : 2 ≤ m) :
    D m (d+1) = 2 * D m d + m * 2 ^ d * D (m - 1) d := by
  unfold D at *
  set FD : ℕ → ℕ := fun j =>
    if j = 0 ∨ j = m then D m d else if j = 1 then 2 ^ d * D (m - 1) d else 0
  rw [card_eq_sum_zeroSet]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      Fintype.card {f : Fin m → Word (d+1) // GoodD f ∧ zeroSet f = S} = FD S.card := by
    intro S _
    by_cases h0 : S.card = 0
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      simp only [Finset.card_empty, FD, true_or, ↓reduceIte]
      rw [Fintype.card_congr (fiberEquiv GoodD ∅)]
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g => ?_)
      have hc : ∀ i : Fin m, (mkF ∅ g i) 0 = true := fun i => by simp [mkF, βS]
      simpa only [GoodD, tail_mkF, Equiv.refl_apply] using and_congr (inj_const hc) (down_const hc)
    · by_cases hM : S.card = m
      · have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hM)
        subst hS
        simp only [Finset.card_univ, Fintype.card_fin, FD, or_true, ↓reduceIte]
        rw [Fintype.card_congr (fiberEquiv GoodD Finset.univ)]
        refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g => ?_)
        have hc : ∀ i : Fin m, (mkF Finset.univ g i) 0 = false := fun i => by simp [mkF, βS]
        simpa only [GoodD, tail_mkF, Equiv.refl_apply] using and_congr (inj_const hc) (down_const hc)
      · obtain ⟨_, e1⟩ := exists_βS_of_card S h0 hM
        simp only [FD, h0, hM, or_self, ↓reduceIte]
        rw [card_split_prod S GoodD GoodS GoodD]
        · rw [card_goodD d (card_βS_true S)]
          by_cases h1 : S.card = 1
          · rw [if_pos h1, h1, card_sub_one d]
            rw [card_βS_false S, h1]
          · rw [if_neg h1, card_sub_gt_one d, zero_mul]
            rw [card_βS_false S]; omega
        · intro g
          simpa only [GoodD, GoodS, tail_mkF] using
            down_split (mkF S g) (βS S) (fun i => by simp [mkF]) e1
  rw [Finset.sum_congr rfl hfib, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_range_split hm]
  have hmid : ∑ j ∈ Finset.Ico 1 m, m.choose j * FD j = m.choose 1 * FD 1 := by
    refine Finset.sum_eq_single 1 (fun j hj hne => ?_) (fun hnot => ?_)
    · rw [Finset.mem_Ico] at hj
      have : FD j = 0 := by simp [FD, show j ≠ 0 by omega, show j ≠ m by omega, hne]
      rw [this, mul_zero]
    · exfalso; apply hnot; rw [Finset.mem_Ico]; omega
  rw [hmid]
  have hFD0 : FD 0 = D m d := by simp [FD]
  have hFDm : FD m = D m d := by simp [FD]
  have hFD1 : FD 1 = 2 ^ d * D (m - 1) d := by simp [FD, show 1 ≠ m by omega]
  rw [Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hFD0, hFDm, hFD1]
  unfold D; ring

theorem V_rec (k d : ℕ) (hk : 2 ≤ k) :
    V k (d+1) = 2 * V k d + ∑ j ∈ Finset.Ico 1 k, k.choose j * U j d * D (k - j) d := by
  unfold V at *
  set FV : ℕ → ℕ := fun j =>
    if j = 0 ∨ j = k then V k d else U j d * D (k - j) d
  rw [card_eq_sum_zeroSet]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      Fintype.card {f : Fin k → Word (d+1) // GoodV f ∧ zeroSet f = S} = FV S.card := by
    intro S _
    by_cases h0 : S.card = 0
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      simp only [Finset.card_empty, FV, true_or, ↓reduceIte]
      rw [Fintype.card_congr (fiberEquiv GoodV ∅)]
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g => ?_)
      have hc : ∀ i : Fin k, (mkF ∅ g i) 0 = true := fun i => by simp [mkF, βS]
      simpa only [GoodV, tail_mkF, Equiv.refl_apply] using and_congr (inj_const hc) (conv_const hc)
    · by_cases hM : S.card = k
      · have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hM)
        subst hS
        simp only [Finset.card_univ, Fintype.card_fin, FV, or_true, ↓reduceIte]
        rw [Fintype.card_congr (fiberEquiv GoodV Finset.univ)]
        refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun g => ?_)
        have hc : ∀ i : Fin k, (mkF Finset.univ g i) 0 = false := fun i => by simp [mkF, βS]
        simpa only [GoodV, tail_mkF, Equiv.refl_apply] using and_congr (inj_const hc) (conv_const hc)
      · obtain ⟨e0, e1⟩ := exists_βS_of_card S h0 hM
        simp only [FV, h0, hM, or_self, ↓reduceIte]
        rw [card_split_prod S GoodV GoodU GoodD]
        · rw [card_goodU d (card_βS_false S), card_goodD d (card_βS_true S)]
        · intro g
          simpa only [GoodV, GoodU, GoodD, tail_mkF] using
            conv_split (mkF S g) (βS S) (fun i => by simp [mkF]) e0 e1
  rw [Finset.sum_congr rfl hfib, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_range_split hk]
  have hFV0 : FV 0 = V k d := by simp [FV]
  have hFVk : FV k = V k d := by simp [FV]
  have hmid : ∑ j ∈ Finset.Ico 1 k, k.choose j * FV j =
      ∑ j ∈ Finset.Ico 1 k, k.choose j * U j d * D (k - j) d := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have : FV j = U j d * D (k - j) d := by simp [FV, show j ≠ 0 by omega, show j ≠ k by omega]
    rw [this, mul_assoc]
  rw [Nat.choose_zero_right, Nat.choose_self, hFV0, hFVk, hmid]
  unfold V; ring

theorem ncard_binaryConvex (k d : ℕ) :
    Set.ncard {w : Fin k ↪ Word d | BinaryConvex w} = V k d := by
  let F : Finset (Fin k ↪ Word d) := Finset.univ.filter fun w => BinaryConvex w
  have hs : ({w : Fin k ↪ Word d | BinaryConvex w} : Set _) = ↑F := by ext w; simp [F]
  rw [hs, Set.ncard_coe_finset, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1, x.1.injective, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2.2⟩⟩
      left_inv := fun x => Subtype.ext (DFunLike.coe_injective rfl)
      right_inv := fun _ => rfl }

end HammerK

/-! ### Limit Analysis (Part 1) -/

namespace HammerLimit843
open Filter Topology

lemma contr_lemma (e δ : ℕ → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (he : ∀ n, 0 ≤ e n)
    (hrec : ∀ᶠ n in atTop, e (n+1) ≤ ρ * e n + δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < ε * (1 - ρ) / 2 := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have h1 : ∀ᶠ n in atTop, δ n < ε * (1 - ρ) / 2 := hδ.eventually (gt_mem_nhds hpos)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hrec.and h1)
  have key : ∀ m, e (N0 + m) ≤ ρ^m * e N0 + ε/2 := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have h := hN0 (N0+m) (by omega)
      rw [← add_assoc]
      calc e (N0+m+1) ≤ ρ * e (N0+m) + δ (N0+m) := h.1
        _ ≤ ρ * (ρ^m * e N0 + ε/2) + ε*(1-ρ)/2 := by
          have := h.2.le
          gcongr
        _ = ρ^(m+1) * e N0 + ε/2 := by ring
  have h2 : Tendsto (fun m => ρ^m * e N0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (e N0)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N0 + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = N0 + m := ⟨n - N0, by omega⟩
  have h3 := key m
  have h4 := hM m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he _)]
  linarith

lemma affine_lim (x α β : ℕ → ℝ) (a b L : ℝ) (ha : |a| < 1) (hL : a * L + b = L)
    (hα : Tendsto α atTop (𝓝 a)) (hβ : Tendsto β atTop (𝓝 b))
    (hrec : ∀ᶠ n in atTop, x (n+1) = α n * x n + β n) : Tendsto x atTop (𝓝 L) := by
  have hαρ : ∀ᶠ n in atTop, |α n| ≤ (|a| + 1)/2 := by
    have : Tendsto (fun n => |α n|) atTop (𝓝 |a|) := hα.abs
    exact this.eventually (ge_mem_nhds (by linarith))
  have hδ : Tendsto (fun n => |α n * L + β n - L|) atTop (𝓝 0) := by
    have : Tendsto (fun n => α n * L + β n - L) atTop (𝓝 (a * L + b - L)) :=
      ((hα.mul_const L).add hβ).sub_const L
    rw [hL, sub_self] at this
    simpa using this.abs
  have he := contr_lemma (fun n => |x n - L|) (fun n => |α n * L + β n - L|) ((|a| + 1)/2)
    (by positivity) (by linarith [abs_nonneg a]) (fun n => abs_nonneg _) ?_ hδ
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using he
  · filter_upwards [hrec, hαρ] with n h1 h2
    show |x (n+1) - L| ≤ (|a| + 1)/2 * |x n - L| + |α n * L + β n - L|
    rw [h1]
    calc |α n * x n + β n - L| = |α n * (x n - L) + (α n * L + β n - L)| := by
          congr 1; ring
      _ ≤ |α n * (x n - L)| + |α n * L + β n - L| := abs_add_le _ _
      _ ≤ (|a| + 1)/2 * |x n - L| + |α n * L + β n - L| := by
          rw [abs_mul]; gcongr

lemma descF_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial j : ℝ) / (n:ℝ)^j) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range j, (1 - (i:ℝ)/n)) atTop
      (𝓝 (∏ _i ∈ Finset.range j, (1 - 0))) := by
    apply tendsto_finsetProd
    intro i _
    exact tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (i:ℝ))
  simp only [sub_zero, Finset.prod_const_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have _hnj : j ≤ n := le_trans (le_max_left _ _) hn
  have _hn0 : (n:ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hpow : (n:ℝ)^j = ∏ _i ∈ Finset.range j, (n:ℝ) := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega)]
  field_simp

noncomputable def P (j d : ℕ) : ℝ := ((2^d).descFactorial j : ℝ) / ((2:ℝ)^d)^j

lemma P_lim (j : ℕ) : Tendsto (fun d => P j d) atTop (𝓝 1) := by
  have h := (descF_ratio j).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  refine h.congr (fun d => ?_)
  simp [P, Function.comp]

lemma P_lim' (j : ℕ) : Tendsto (fun d => P j (d+1)) atTop (𝓝 1) :=
  (P_lim j).comp (tendsto_add_atTop_nat 1)

lemma ff_ne (j d : ℕ) (h : j ≤ d) : ((2^d).descFactorial j : ℝ) ≠ 0 := by
  have : j ≤ 2^d := le_trans h (d.lt_two_pow_self).le
  exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))

lemma cupProb_succ (m : ℕ) :
    cupProb (m+2) = (m+2 : ℝ)/((2 : ℝ)^(m+2)-2)*cupProb (m+1) := by
  rw [cupProb]

lemma cup_limit (U : ℕ → ℕ → ℕ) (hU0 : ∀ d, U 0 d = 1) (hU1 : ∀ d, U 1 d = 2^d)
    (hUrec : ∀ j d, 2 ≤ j → U j (d+1) = 2 * U j d + j * 2^d * U (j-1) d) :
    ∀ j, Tendsto (fun d => (U j d : ℝ) / ((2^d).descFactorial j : ℝ)) atTop
      (𝓝 (cupProb j)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  match j, ih with
  | 0, _ =>
    have : cupProb 0 = 1 := by rw [cupProb]
    rw [this]
    refine tendsto_const_nhds.congr (fun d => ?_)
    simp [hU0]
  | 1, _ =>
    have : cupProb 1 = 1 := by rw [cupProb]
    rw [this]
    refine tendsto_const_nhds.congr (fun d => ?_)
    simp [hU1]
  | m+2, ih =>
    have ihm := ih (m+1) (by omega)
    have h2pos : (4:ℝ) ≤ 2^(m+2) := by
      have : (2:ℝ)^(m+2) = 2^m * 4 := by ring
      rw [this]
      have : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
      nlinarith
    apply affine_lim _ (fun d => 2 * P (m+2) d / (P (m+2) (d+1) * 2^(m+2)))
      (fun d => ((m+2:ℝ) * P (m+1) d / (P (m+2) (d+1) * 2^(m+2))) *
        ((U (m+1) d : ℝ) / ((2^d).descFactorial (m+1) : ℝ)))
      (2 / 2^(m+2)) ((m+2:ℝ) / 2^(m+2) * cupProb (m+1))
    · rw [abs_of_pos (by positivity)]
      rw [div_lt_one (by positivity)]
      linarith
    · rw [cupProb_succ]
      have : (2:ℝ)^(m+2) - 2 ≠ 0 := by linarith
      field_simp
      ring
    · have h := ((P_lim (m+2)).const_mul 2).div ((P_lim' (m+2)).mul_const (2^(m+2)))
        (by norm_num)
      rw [show (2:ℝ) * 1 / (1 * 2^(m+2)) = 2 / 2^(m+2) by ring] at h
      exact h
    · have h := (((P_lim (m+1)).const_mul (m+2:ℝ)).div ((P_lim' (m+2)).mul_const (2^(m+2)))
        (by norm_num)).mul ihm
      rw [show (m+2:ℝ) * 1 / (1 * 2^(m+2)) = (m+2:ℝ) / 2^(m+2) by ring] at h
      exact h
    · filter_upwards [eventually_ge_atTop (m+2)] with d hd
      have hrec := hUrec (m+2) d (by omega)
      simp only [show m + 2 - 1 = m + 1 by omega] at hrec
      have _hF1 := ff_ne (m+2) d hd
      have _hF0 := ff_ne (m+1) d (by omega)
      have hF2 := ff_ne (m+2) (d+1) (by omega)
      simp only [P]
      rw [hrec]
      push_cast
      rw [pow_succ]
      have _hN : (2:ℝ)^d ≠ 0 := by positivity
      rw [pow_succ] at hF2
      field_simp
      ring

theorem hammer_limit (U D V : ℕ → ℕ → ℕ)
    (hU0 : ∀ d, U 0 d = 1) (hU1 : ∀ d, U 1 d = 2^d)
    (hUrec : ∀ j d, 2 ≤ j → U j (d+1) = 2 * U j d + j * 2^d * U (j-1) d)
    (hD0 : ∀ d, D 0 d = 1) (hD1 : ∀ d, D 1 d = 2^d)
    (hDrec : ∀ j d, 2 ≤ j → D j (d+1) = 2 * D j d + j * 2^d * D (j-1) d)
    (hVrec : ∀ k d, 2 ≤ k → V k (d+1) = 2 * V k d + ∑ j ∈ Finset.Ico 1 k, k.choose j * U j d * D (k-j) d) :
    ∀ k, 2 ≤ k → Tendsto (fun d => (V k d : ℝ) / ((2^d).descFactorial k : ℝ)) atTop (𝓝 (convexProb k)) := by
  intro k hk
  have hu := cup_limit U hU0 hU1 hUrec
  have hw := cup_limit D hD0 hD1 hDrec
  have h2pos : (4:ℝ) ≤ 2^k := by
    have : (2:ℝ)^k = 2^(k-2) * 4 := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
    rw [this]
    have : (1:ℝ) ≤ 2^(k-2) := one_le_pow₀ (by norm_num)
    nlinarith
  apply affine_lim _ (fun d => 2 * P k d / (P k (d+1) * 2^k))
    (fun d => ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) *
      ((U j d : ℝ) / ((2^d).descFactorial j : ℝ)) *
      ((D (k-j) d : ℝ) / ((2^d).descFactorial (k-j) : ℝ)) *
      (P j d * P (k-j) d / (P k (d+1) * 2^k)))
    (2 / 2^k) ((∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * cupProb j * cupProb (k-j)) / 2^k)
  · rw [abs_of_pos (by positivity)]
    rw [div_lt_one (by positivity)]
    linarith
  · rw [convexProb, if_neg (by omega)]
    have : (2:ℝ)^k - 2 ≠ 0 := by linarith
    field_simp
    ring
  · have h := ((P_lim k).const_mul 2).div ((P_lim' k).mul_const (2^k)) (by norm_num)
    rw [show (2:ℝ) * 1 / (1 * 2^k) = 2 / 2^k by ring] at h
    exact h
  · rw [Finset.sum_div]
    apply tendsto_finsetSum
    intro j _hj
    have h := (((hu j).const_mul (k.choose j : ℝ)).mul (hw (k-j))).mul
      (((P_lim j).mul (P_lim (k-j))).div ((P_lim' k).mul_const (2^k)) (by norm_num))
    rw [show (k.choose j : ℝ) * cupProb j * cupProb (k-j) * (1 * 1 / (1 * 2^k)) =
      (k.choose j : ℝ) * cupProb j * cupProb (k-j) / 2^k by ring] at h
    exact h
  · filter_upwards [eventually_ge_atTop k] with d hd
    have hrec := hVrec k d hk
    have _hFk := ff_ne k d hd
    have hF2 := ff_ne k (d+1) (by omega)
    have _hN : (2:ℝ)^d ≠ 0 := by positivity
    rw [hrec]
    push_cast
    rw [add_div, Finset.sum_div]
    congr 1
    · simp only [P]
      rw [pow_succ]
      rw [pow_succ] at hF2
      field_simp
      ring
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      have _hFj := ff_ne j d (by omega)
      have _hFkj := ff_ne (k-j) d (by omega)
      have hpow : ((2:ℝ)^d)^k = ((2:ℝ)^d)^j * ((2:ℝ)^d)^(k-j) := by
        rw [← pow_add]; congr 1; omega
      simp only [P]
      rw [pow_succ, pow_succ (2:ℝ) d, mul_pow, hpow]
      rw [pow_succ] at hF2
      field_simp

end HammerLimit843

/-! ### Asymptotic Exponent (Part 2) -/

namespace HammerPart2

lemma log2_eq (x : ℝ) : log2 x = Real.logb 2 x := rfl

lemma pow_sub_two_ge (k : ℕ) : (2:ℝ)^(k+1) ≤ (2:ℝ)^(k+2) - 2 := by
  have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have e1 : (2:ℝ)^(k+2) = 4 * 2^k := by ring
  have e2 : (2:ℝ)^(k+1) = 2 * 2^k := by ring
  linarith

lemma pow_sub_two_pos (k : ℕ) : (0:ℝ) < (2:ℝ)^(k+2) - 2 :=
  lt_of_lt_of_le (by positivity) (pow_sub_two_ge k)

lemma cup_pos : ∀ k : ℕ, 0 < cupProb k
  | 0 => by simp [cupProb]
  | 1 => by simp [cupProb]
  | k+2 => by
    rw [cupProb]
    have h1 := cup_pos (k+1)
    have h2 := pow_sub_two_pos k
    positivity

lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2:ℝ)^n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

lemma cup_log_bounds : ∀ k : ℕ,
    -((k:ℝ)*(k+1))/2 ≤ Real.logb 2 (cupProb k) ∧
    Real.logb 2 (cupProb k) ≤ -((k:ℝ)*(k-1))/2 + k * Real.logb 2 ((k:ℝ)+1)
  | 0 => by simp [cupProb]
  | 1 => by
      have : Real.logb 2 ((1:ℝ)+1) = 1 := by
        norm_num [Real.logb_self_eq_one]
      simp only [cupProb, Real.logb_one, Nat.cast_one, this]
      constructor <;> norm_num
  | k+2 => by
    obtain ⟨ih1, ih2⟩ := cup_log_bounds (k+1)
    have hc := cup_pos (k+1)
    have hd := pow_sub_two_pos k
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    have hrec : Real.logb 2 (cupProb (k+2)) = Real.logb 2 ((k:ℝ)+2)
        - Real.logb 2 ((2:ℝ)^(k+2)-2) + Real.logb 2 (cupProb (k+1)) := by
      rw [cupProb, Real.logb_mul (by positivity) hc.ne', Real.logb_div (by positivity) hd.ne']
    have hA : Real.logb 2 ((2:ℝ)^(k+2)-2) ≥ (k:ℝ)+1 := by
      have := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) (pow_sub_two_ge k)
      rw [logb_two_pow] at this; push_cast at this; linarith
    have hB : Real.logb 2 ((2:ℝ)^(k+2)-2) ≤ (k:ℝ)+2 := by
      have := Real.logb_le_logb_of_le (b:=2) (by norm_num) hd
        (show (2:ℝ)^(k+2)-2 ≤ 2^(k+2) by linarith)
      rw [logb_two_pow] at this; push_cast at this; linarith
    have hC : 0 ≤ Real.logb 2 ((k:ℝ)+2) := Real.logb_nonneg (by norm_num) (by linarith)
    have hD : Real.logb 2 ((k:ℝ)+2) ≤ Real.logb 2 ((k:ℝ)+3) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hE : ((k:ℝ)+2) * Real.logb 2 ((k:ℝ)+2) ≤ ((k:ℝ)+2) * Real.logb 2 ((k:ℝ)+3) :=
      mul_le_mul_of_nonneg_left hD (by linarith)
    have e1 : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := by push_cast; ring
    have e2 : ((k+2:ℕ):ℝ) = (k:ℝ)+2 := by push_cast; ring
    have e3 : (k:ℝ)+1+1 = (k:ℝ)+2 := by ring
    have e4 : (k:ℝ)+2+1 = (k:ℝ)+3 := by ring
    rw [e1, e3] at ih1 ih2
    rw [e2, e4, hrec]
    constructor <;> linarith

lemma den_bounds (k : ℕ) (hk : 2 ≤ k) :
    0 < (2:ℝ)^k - 2 ∧ (k:ℝ) - 1 ≤ Real.logb 2 ((2:ℝ)^k - 2) ∧
      Real.logb 2 ((2:ℝ)^k - 2) ≤ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hd := pow_sub_two_pos n
  refine ⟨hd, ?_, ?_⟩
  · have := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) (pow_sub_two_ge n)
    rw [logb_two_pow] at this; push_cast at this ⊢; linarith
  · have := Real.logb_le_logb_of_le (b:=2) (by norm_num) hd
        (show (2:ℝ)^(n+2)-2 ≤ 2^(n+2) by linarith)
    rw [logb_two_pow] at this; exact this

lemma cup_upper_le (j k : ℕ) (hjk : j ≤ k) :
    Real.logb 2 (cupProb j) ≤ -((j:ℝ)*(j-1))/2 + j * Real.logb 2 ((k:ℝ)+1) := by
  have h := (cup_log_bounds j).2
  have hj : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have : Real.logb 2 ((j:ℝ)+1) ≤ Real.logb 2 ((k:ℝ)+1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) j)
  linarith

theorem hammer_part2 : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      |log2 (convexProb k)+(k : ℝ)^2/4| ≤ C*k*log2 ((k : ℝ)+1) := by
  refine ⟨10, by norm_num, ?_⟩
  intro k hk
  rw [log2_eq, log2_eq]
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hd, hd1, hd2⟩ := den_bounds k hk
  have hL1 : 1 ≤ Real.logb 2 ((k:ℝ)+1) := by
    have := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num)
      (show (2:ℝ) ≤ (k:ℝ)+1 by linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hkL : (k:ℝ) ≤ k * Real.logb 2 ((k:ℝ)+1) := by
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0:ℝ) ≤ k); linarith
  set f : ℕ → ℝ := fun j => (k.choose j : ℝ) * cupProb j * cupProb (k-j) with hf
  have fpos : ∀ j, j ≤ k → 0 < f j := by
    intro j hj
    have : (0:ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hj
    have := cup_pos j
    have := cup_pos (k-j)
    simp only [hf]; positivity
  have logf : ∀ j, j ≤ k → Real.logb 2 (f j) = Real.logb 2 (k.choose j : ℝ)
      + Real.logb 2 (cupProb j) + Real.logb 2 (cupProb (k-j)) := by
    intro j hj
    have : (0:ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hj
    have := cup_pos j
    have := cup_pos (k-j)
    simp only [hf]
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
  set S := ∑ j ∈ Finset.Ico 1 k, f j with hS
  have hconv : convexProb k = S / ((2:ℝ)^k - 2) := by
    unfold convexProb; rw [if_neg (by omega)]
  have Spos : 0 < S := by
    apply Finset.sum_pos
    · intro j hj; rw [Finset.mem_Ico] at hj; exact fpos j (by omega)
    · exact ⟨1, by rw [Finset.mem_Ico]; omega⟩
  have hlogc : Real.logb 2 (convexProb k) = Real.logb 2 S - Real.logb 2 ((2:ℝ)^k - 2) := by
    rw [hconv, Real.logb_div Spos.ne' hd.ne']
  set B : ℝ := (k:ℝ) - (k:ℝ)^2/4 + k/2 + k * Real.logb 2 ((k:ℝ)+1) with hB
  have fle : ∀ j ∈ Finset.Ico 1 k, f j ≤ (2:ℝ)^B := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjk : j ≤ k := by omega
    have hfj := fpos j hjk
    rw [← Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hfj]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [logf j hjk]
    have hc1 : Real.logb 2 (k.choose j : ℝ) ≤ k := by
      have h2 : (k.choose j : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast Nat.choose_le_two_pow k j
      have := Real.logb_le_logb_of_le (b:=2) (by norm_num)
        (by exact_mod_cast Nat.choose_pos hjk) h2
      rwa [logb_two_pow] at this
    have hu1 := cup_upper_le j k hjk
    have hu2 := cup_upper_le (k-j) k (by omega)
    rw [Nat.cast_sub hjk] at hu2
    have hq : -((j:ℝ)*(j-1))/2 + (-(((k:ℝ)-j)*((k:ℝ)-j-1))/2) ≤ -(k:ℝ)^2/4 + k/2 := by
      linarith [sq_nonneg (2*(j:ℝ) - k)]
    have : (j:ℝ) * Real.logb 2 ((k:ℝ)+1) + ((k:ℝ)-j) * Real.logb 2 ((k:ℝ)+1)
        = k * Real.logb 2 ((k:ℝ)+1) := by ring
    rw [hB]; linarith
  have hSle : S ≤ k * (2:ℝ)^B := by
    have h1 := Finset.sum_le_card_nsmul (Finset.Ico 1 k) f _ fle
    rw [nsmul_eq_mul, Nat.card_Ico] at h1
    have : ((k - 1 : ℕ) : ℝ) ≤ k := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hpos : (0:ℝ) ≤ (2:ℝ)^B := by positivity
    calc S ≤ ((k - 1 : ℕ) : ℝ) * (2:ℝ)^B := h1
      _ ≤ k * (2:ℝ)^B := mul_le_mul_of_nonneg_right this hpos
  have hlogS : Real.logb 2 S ≤ Real.logb 2 (k:ℝ) + B := by
    have := Real.logb_le_logb_of_le (b:=2) (by norm_num) Spos hSle
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
      at this
    exact this
  have hlk : Real.logb 2 (k:ℝ) ≤ Real.logb 2 ((k:ℝ)+1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  set m := k / 2 with hm
  have _hm1 : 1 ≤ m := by omega
  have hmk : m < k := by omega
  have hfm : f m ≤ S := by
    apply Finset.single_le_sum (f := f) (fun j hj => by
      rw [Finset.mem_Ico] at hj; exact (fpos j (by omega)).le)
    rw [Finset.mem_Ico]; omega
  have hlogfm : -(k:ℝ)^2/4 - k/2 - 1/4 ≤ Real.logb 2 (f m) := by
    rw [logf m hmk.le]
    have hc0 : 0 ≤ Real.logb 2 (k.choose m : ℝ) := Real.logb_nonneg (by norm_num)
      (by exact_mod_cast Nat.choose_pos hmk.le)
    have hl1 := (cup_log_bounds m).1
    have hl2 := (cup_log_bounds (k-m)).1
    obtain ⟨a, ha⟩ : ∃ a, a = k - m := ⟨_, rfl⟩
    rw [← ha] at hl2 ⊢
    have hka : (k:ℝ) = m + a := by
      have : k = m + a := by omega
      rw [this]; push_cast; ring
    have hcase : a = m ∨ a = m + 1 := by omega
    rcases hcase with h | h
    · rw [h] at hl2 ⊢; rw [hka, h]; linarith
    · rw [h] at hl2 ⊢; push_cast at hl2; rw [hka, h]; push_cast; linarith
  have hlogS2 : -(k:ℝ)^2/4 - k/2 - 1/4 ≤ Real.logb 2 S :=
    le_trans hlogfm (Real.logb_le_logb_of_le (by norm_num) (fpos m hmk.le) hfm)
  have hLk : Real.logb 2 ((k:ℝ)+1) ≤ k * Real.logb 2 ((k:ℝ)+1) := by
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by linarith)
      (show (0:ℝ) ≤ Real.logb 2 ((k:ℝ)+1) by linarith)
    linarith
  rw [hlogc, abs_le]
  constructor <;> linarith

end HammerPart2

theorem solution:
    (∀ k : ℕ, 2 ≤ k → Filter.Tendsto (binaryFraction k) Filter.atTop (nhds (convexProb k))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      |log2 (convexProb k)+(k : ℝ)^2/4| ≤ C*k*log2 ((k : ℝ)+1) := by
  refine ⟨fun k hk => ?_, HammerPart2.hammer_part2⟩
  have h := HammerLimit843.hammer_limit HammerK.U HammerK.D HammerK.V
    HammerK.U_zero HammerK.U_one HammerK.U_rec
    HammerK.D_zero HammerK.D_one HammerK.D_rec
    HammerK.V_rec k hk
  have hbf : binaryFraction k = fun d => (HammerK.V k d : ℝ) / ((2 ^ d).descFactorial k : ℝ) :=
    funext fun d => by simp [binaryFraction, HammerK.ncard_binaryConvex]
  rwa [hbf]
