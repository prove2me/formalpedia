-- Prove2me | solution 1 for BordenaveCollins.norm_sum_cfun_mul_trace_Bprod_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-16T02:20:41.128637+00:00
-- url     : https://prove2.me/submissions/d63a192d-2304-49d2-be93-00df54e6334c

import Mathlib
import Definitions.hex_f5.hex_e8.Def_BordenaveCollins

section
/-!
# Strong convergence of random permutations and perfect matchings: auxiliary definitions

Definitions used only inside the proof of `DerandSq.theorem_2_14` (reduced words, colourings of the
closed path of a word, the model operators and their spectral functional, the bridge from
noncommutative polynomials to the group algebra).
-/

open Finset

noncomputable section

namespace BordenaveCollins

/-! ## The group and its letters -/

/-- The inverse letter. -/
def bar {r s : ℕ} : Lt r s → Lt r s
  | Sum.inl (i, b) => Sum.inl (i, !b)
  | Sum.inr j => Sum.inr j

/-- A reduced word: no letter is followed by its inverse. -/
def Red {r s : ℕ} (u : List (Lt r s)) : Prop := u.IsChain (fun a b => b ≠ bar a)

/-! ## The random model -/

/-! ## Colourings of the closed path of a word

A path is `x : Fin (u.length + 1) → α` with `x t = letter_t (x (t+1))` (so that
`x t = wordPerm ω (u.drop t) y`). -/

/-! ## Matrix coefficients -/

end BordenaveCollins

end

/-! ## Definitions of the bridge and crude bounds -/

open Finset Filter Topology Polynomial
open scoped Classical

end

section
/-!
# Part F1: normal forms in `F_r * Γ_s` (van der Waerden's trick)
-/

open Finset

noncomputable section

namespace BordenaveCollins.PartF1

open BordenaveCollins

variable {r s : ℕ}

/-! ## Group lemmas for `G r s`

(`rw`/`simp` with the generic group lemmas fail on `G r s` because of an instance diamond in
`Monoid.Coprod (…) (Gam s)`; these restatements are syntactically in the form of the Blueprint.) -/

theorem g_mul_inv_cancel (a : G r s) : a * a⁻¹ = 1 := mul_inv_cancel a
theorem g_inv_mul_cancel (a : G r s) : a⁻¹ * a = 1 := inv_mul_cancel a
theorem g_inv_inv (a : G r s) : a⁻¹⁻¹ = a := inv_inv a
theorem g_inv_eq_of_mul_eq_one_right {a b : G r s} (h : a * b = 1) : a⁻¹ = b := by
  have h2 : a⁻¹ * (a * b) = a⁻¹ := by rw [h, mul_one]
  rw [← mul_assoc, g_inv_mul_cancel, one_mul] at h2
  exact h2.symm
theorem g_map_inv {H : Type*} [Group H] (f : G r s →* H) (a : G r s) : f a⁻¹ = (f a)⁻¹ :=
  map_inv f a

/-! ## Letters -/

@[simp] theorem bar_bar (a : Lt r s) : bar (bar a) = a := by
  rcases a with ⟨i, b⟩ | j <;> simp [bar]

theorem genL_bar (a : Lt r s) : genL (bar a) = (genL a)⁻¹ := by
  rcases a with ⟨i, b⟩ | j
  · cases b
    · exact (g_inv_inv _).symm
    · rfl
  · simp only [bar, genL]
    refine (g_inv_eq_of_mul_eq_one_right ?_).symm
    rw [← map_mul, DerandSq.mGen_mul_self, map_one]

theorem genL_mul_genL_bar (a : Lt r s) : genL a * genL (bar a) = 1 := by
  rw [genL_bar, g_mul_inv_cancel]

/-! ## Word products -/

@[simp] theorem wprod_nil : wprod ([] : List (Lt r s)) = 1 := rfl

@[simp] theorem wprod_cons (a : Lt r s) (u : List (Lt r s)) :
    wprod (a :: u) = genL a * wprod u := by
  simp [wprod]

@[simp] theorem wprod_append (u v : List (Lt r s)) : wprod (u ++ v) = wprod u * wprod v := by
  simp [wprod]

/-! ## The push action on reduced words -/

/-- Cancel the head if it is the inverse letter, otherwise push. -/
def push (a : Lt r s) : List (Lt r s) → List (Lt r s)
  | [] => [a]
  | b :: t => if b = bar a then t else a :: b :: t

@[simp] theorem push_nil (a : Lt r s) : push a [] = [a] := rfl

theorem push_cons_bar (a : Lt r s) (t : List (Lt r s)) : push a (bar a :: t) = t := by
  simp [push]

theorem push_cons_ne (a b : Lt r s) (t : List (Lt r s)) (h : b ≠ bar a) :
    push a (b :: t) = a :: b :: t := by
  simp [push, h]

theorem red_nil : Red ([] : List (Lt r s)) := List.isChain_nil

theorem red_cons_cons {a b : Lt r s} {t : List (Lt r s)} :
    Red (a :: b :: t) ↔ b ≠ bar a ∧ Red (b :: t) := List.isChain_cons_cons

theorem Red.tail' {a : Lt r s} {t : List (Lt r s)} (h : Red (a :: t)) : Red t :=
  List.IsChain.tail h

theorem red_push (a : Lt r s) (u : List (Lt r s)) (h : Red u) : Red (push a u) := by
  cases u with
  | nil => exact List.isChain_singleton _
  | cons b t =>
    by_cases hb : b = bar a
    · subst hb; rw [push_cons_bar]; exact Red.tail' h
    · rw [push_cons_ne _ _ _ hb]; exact red_cons_cons.2 ⟨hb, h⟩

theorem push_bar_push (a : Lt r s) (u : List (Lt r s)) (h : Red u) :
    push (bar a) (push a u) = u := by
  cases u with
  | nil => simp [push]
  | cons b t =>
    by_cases hb : b = bar a
    · subst hb
      rw [push_cons_bar]
      cases t with
      | nil => rfl
      | cons c t =>
        have hc : c ≠ bar (bar a) := (red_cons_cons.1 h).1
        rw [push_cons_ne _ _ _ hc]
    · rw [push_cons_ne _ _ _ hb]
      simp [push]

theorem push_push_bar (a : Lt r s) (u : List (Lt r s)) (h : Red u) :
    push a (push (bar a) u) = u := by
  simpa using push_bar_push (bar a) u h

theorem push_of_red_cons {a : Lt r s} {t : List (Lt r s)} (h : Red (a :: t)) :
    push a t = a :: t := by
  cases t with
  | nil => rfl
  | cons b t => exact push_cons_ne _ _ _ (red_cons_cons.1 h).1

theorem length_push_le (a : Lt r s) (u : List (Lt r s)) :
    (push a u).length ≤ u.length + 1 := by
  cases u with
  | nil => simp
  | cons b t =>
    by_cases hb : b = bar a
    · subst hb; rw [push_cons_bar]; simp; omega
    · rw [push_cons_ne _ _ _ hb]; simp

theorem wprod_push (a : Lt r s) (u : List (Lt r s)) : wprod (push a u) = genL a * wprod u := by
  cases u with
  | nil => simp
  | cons b t =>
    by_cases hb : b = bar a
    · subst hb
      rw [push_cons_bar, wprod_cons, ← mul_assoc, genL_mul_genL_bar, one_mul]
    · rw [push_cons_ne _ _ _ hb]; simp

/-- Reduced words. -/
abbrev RL (r s : ℕ) := {u : List (Lt r s) // Red u}

/-- The permutation of reduced words given by a letter. -/
def pushP (a : Lt r s) : Equiv.Perm (RL r s) where
  toFun u := ⟨push a u.1, red_push a u.1 u.2⟩
  invFun u := ⟨push (bar a) u.1, red_push (bar a) u.1 u.2⟩
  left_inv u := Subtype.ext (push_bar_push a u.1 u.2)
  right_inv u := Subtype.ext (push_push_bar a u.1 u.2)

@[simp] theorem pushP_apply (a : Lt r s) (u : RL r s) : (pushP a u).1 = push a u.1 := rfl

theorem pushP_inv (a : Lt r s) : (pushP a)⁻¹ = pushP (bar a) := by
  ext u : 2
  rfl

theorem pushP_inr_sq (j : Fin s) :
    pushP (Sum.inr j : Lt r s) * pushP (Sum.inr j : Lt r s) = 1 := by
  have h := pushP_inv (Sum.inr j : Lt r s)
  have hb : bar (Sum.inr j : Lt r s) = Sum.inr j := rfl
  rw [hb] at h
  nth_rewrite 1 [← h]
  exact inv_mul_cancel _

/-- The homomorphism `Z₂ → Perm α` of an involution. -/
def invHomP {α : Type*} (σ : Equiv.Perm α) (hσ : σ * σ = 1) :
    Multiplicative (ZMod 2) →* Equiv.Perm α where
  toFun a := σ ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    have key : ∀ a b : ZMod 2, σ ^ (a + b).val = σ ^ a.val * σ ^ b.val := by
      intro a b
      fin_cases a <;> fin_cases b
      · show σ ^ (0 : ZMod 2).val = σ ^ (0 : ZMod 2).val * σ ^ (0 : ZMod 2).val
        simp
      · show σ ^ (1 : ZMod 2).val = σ ^ (0 : ZMod 2).val * σ ^ (1 : ZMod 2).val
        simp
      · show σ ^ (1 : ZMod 2).val = σ ^ (1 : ZMod 2).val * σ ^ (0 : ZMod 2).val
        simp
      · show σ ^ ((1 : ZMod 2) + 1).val = σ ^ (1 : ZMod 2).val * σ ^ (1 : ZMod 2).val
        have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
        rw [h11]; simp [ZMod.val_one, hσ]
    exact key _ _

theorem invHomP_gen {α : Type*} (σ : Equiv.Perm α) (hσ : σ * σ = 1) :
    invHomP σ hσ (Multiplicative.ofAdd (1 : ZMod 2)) = σ := by
  show σ ^ (1 : ZMod 2).val = σ
  simp [ZMod.val_one]

/-- The action of `G r s` on reduced words. -/
def hom (r s : ℕ) : G r s →* Equiv.Perm (RL r s) :=
  Monoid.Coprod.lift (FreeGroup.lift fun i => pushP (Sum.inl (i, true)))
    (Monoid.CoprodI.lift fun j => invHomP (pushP (Sum.inr j)) (pushP_inr_sq j))

theorem hom_genL (a : Lt r s) : hom r s (genL a) = pushP a := by
  rcases a with ⟨i, b⟩ | j
  · cases b
    · have : hom r s (genL (Sum.inl (i, true))) = pushP (Sum.inl (i, true)) := by
        simp [hom, genL]
      show hom r s (genL (Sum.inl (i, true)))⁻¹ = _
      rw [g_map_inv, this, pushP_inv]; rfl
    · simp [hom, genL]
  · simp only [hom, genL, Monoid.Coprod.lift_apply_inr, DerandSq.mGen]
    rw [Monoid.CoprodI.lift_of]
    exact invHomP_gen _ _

/-- The normal form: the reduced word of `g`. -/
def nf (g : G r s) : List (Lt r s) := (hom r s g ⟨[], red_nil⟩).1

theorem red_nf (g : G r s) : Red (nf g) := (hom r s g ⟨[], red_nil⟩).2

@[simp] theorem nf_one : nf (1 : G r s) = [] := by simp [nf]

theorem hom_genL_mul (a : Lt r s) (g : G r s) (v : RL r s) :
    (hom r s (genL a * g) v).1 = push a (hom r s g v).1 := by
  rw [map_mul, hom_genL]; rfl

theorem hom_wprod_nil (u : List (Lt r s)) (hu : Red u) :
    hom r s (wprod u) ⟨[], red_nil⟩ = ⟨u, hu⟩ := by
  induction u with
  | nil => simp
  | cons a t ih =>
    apply Subtype.ext
    rw [wprod_cons, hom_genL_mul, ih (Red.tail' hu)]
    exact push_of_red_cons hu

theorem nf_wprod (u : List (Lt r s)) (hu : Red u) : nf (wprod u) = u :=
  congrArg Subtype.val (hom_wprod_nil u hu)

theorem wprod_hom (g : G r s) : ∀ v : RL r s, wprod (hom r s g v).1 = g * wprod v.1 := by
  have hone : ∀ v : RL r s, wprod (hom r s 1 v).1 = 1 * wprod v.1 := by intro v; simp
  have hmul : ∀ x y : G r s, (∀ v : RL r s, wprod (hom r s x v).1 = x * wprod v.1) →
      (∀ v : RL r s, wprod (hom r s y v).1 = y * wprod v.1) →
      ∀ v : RL r s, wprod (hom r s (x * y) v).1 = x * y * wprod v.1 := by
    intro x y hx hy v
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_assoc]
  have hgen : ∀ (a : Lt r s) (v : RL r s),
      wprod (hom r s (genL a) v).1 = genL a * wprod v.1 := by
    intro a v
    rw [hom_genL, pushP_apply, wprod_push]
  induction g using Monoid.Coprod.induction_on with
  | inl x =>
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact hgen (Sum.inl (i, true))
    | inv_of i _ => exact hgen (Sum.inl (i, false))
    | mul x y hx hy => rw [map_mul]; exact hmul _ _ hx hy
  | inr y =>
    induction y using Monoid.CoprodI.induction_on with
    | one => simp
    | of j m =>
      have hm : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
      rcases hm m with rfl | rfl
      · simp
      · exact hgen (Sum.inr j)
    | mul x y hx hy => rw [map_mul]; exact hmul _ _ hx hy
  | mul x y hx hy => exact hmul x y hx hy

theorem wprod_nf (g : G r s) : wprod (nf g) = g := by
  have := wprod_hom g ⟨[], red_nil⟩
  simpa [nf] using this

theorem length_hom_wprod_le (u : List (Lt r s)) (v : RL r s) :
    (hom r s (wprod u) v).1.length ≤ u.length + v.1.length := by
  induction u with
  | nil => simp
  | cons a t ih =>
    rw [wprod_cons, hom_genL_mul]
    have := length_push_le a (hom r s (wprod t) v).1
    simp only [List.length_cons]
    omega

theorem length_nf_wprod_le (u : List (Lt r s)) : (nf (wprod u)).length ≤ u.length := by
  have := length_hom_wprod_le u ⟨[], red_nil⟩
  simp only [List.length_nil, add_zero] at this
  exact this

/-- Any word for `g` bounds `len g`. -/
theorem len_le_of_wprod {u : List (Lt r s)} {g : G r s} (h : wprod u = g) : len g ≤ u.length :=
  Nat.sInf_le ⟨u, rfl, h⟩

theorem len_eq_length_nf (g : G r s) : len g = (nf g).length := by
  apply le_antisymm (len_le_of_wprod (wprod_nf g))
  have hne : {n | ∃ u : List (Lt r s), u.length = n ∧ wprod u = g}.Nonempty :=
    ⟨_, nf g, rfl, wprod_nf g⟩
  obtain ⟨u, hu, hg⟩ := Nat.sInf_mem hne
  show _ ≤ len g
  unfold len
  rw [← hu, ← hg]
  exact length_nf_wprod_le u

@[simp] theorem len_one : len (1 : G r s) = 0 := by rw [len_eq_length_nf, nf_one]; rfl

/-! ## The stubs -/

theorem nf_exists (r s : ℕ) : ∃ nf : G r s → List (Lt r s),
    (∀ g, Red (nf g)) ∧ (∀ g, wprod (nf g) = g) ∧ (∀ u, Red u → nf (wprod u) = u) ∧
      ∀ g, len g = (nf g).length :=
  ⟨nf, red_nf, wprod_nf, nf_wprod, len_eq_length_nf⟩

end BordenaveCollins.PartF1
end
end

section
/-!
# The statements proved in Part F1, under their Blueprint names
-/

open Finset Filter Topology Polynomial
open scoped Classical

noncomputable section

namespace BordenaveCollins

variable {r s : ℕ}

/-- Reduced words are a normal form, and `len` is the length of the reduced word. -/
theorem nf_exists (r s : ℕ) : ∃ nf : G r s → List (Lt r s),
    (∀ g, Red (nf g)) ∧ (∀ g, wprod (nf g) = g) ∧ (∀ u, Red u → nf (wprod u) = u) ∧
      ∀ g, len g = (nf g).length :=
  PartF1.nf_exists r s

theorem genL_bar (a : Lt r s) : genL (bar a) = (genL a)⁻¹ :=
  PartF1.genL_bar a

end BordenaveCollins

end
end

section
/-!
# Part P2, module 1: normal forms, word lengths, involutions, balls

Everything here is derived from the Part F stubs `BordenaveCollins.nf_exists` and `BordenaveCollins.genL_bar`.
-/

open Finset
open scoped Classical

noncomputable section

namespace BordenaveCollins.PartP2

variable {r₀ s₀ : ℕ}

/-- Optional letters. -/
abbrev Lo (r₀ s₀ : ℕ) := Option (Lt r₀ s₀)

/-- The normal form (a choice from `nf_exists`). -/
def nf (g : G r₀ s₀) : List (Lt r₀ s₀) := Classical.choose (nf_exists r₀ s₀) g

lemma nf_red (g : G r₀ s₀) : Red (nf g) := (Classical.choose_spec (nf_exists r₀ s₀)).1 g

lemma wprod_nf (g : G r₀ s₀) : wprod (nf g) = g := (Classical.choose_spec (nf_exists r₀ s₀)).2.1 g

lemma nf_wprod (u : List (Lt r₀ s₀)) (h : Red u) : nf (wprod u) = u :=
  (Classical.choose_spec (nf_exists r₀ s₀)).2.2.1 u h

lemma len_eq (g : G r₀ s₀) : len g = (nf g).length :=
  (Classical.choose_spec (nf_exists r₀ s₀)).2.2.2 g

/-! ### Bridging lemmas (the `Inv` instance of `Monoid.Coprod` is not syntactically the group one) -/

lemma g_mul_inv_rev (a b : G r₀ s₀) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
lemma g_mul_inv_cancel (a : G r₀ s₀) : a * a⁻¹ = 1 := mul_inv_cancel a
lemma g_inv_mul_cancel (a : G r₀ s₀) : a⁻¹ * a = 1 := inv_mul_cancel a
lemma g_inv_inv (a : G r₀ s₀) : a⁻¹⁻¹ = a := inv_inv a
lemma g_inv_one : (1 : G r₀ s₀)⁻¹ = 1 := inv_one
lemma g_mul_inv_cancel_left (a b : G r₀ s₀) : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
lemma g_inv_mul_cancel_left (a b : G r₀ s₀) : a⁻¹ * (a * b) = b := inv_mul_cancel_left a b
lemma g_inv_inj {a b : G r₀ s₀} (h : a⁻¹ = b⁻¹) : a = b := by
  rw [← g_inv_inv a, h, g_inv_inv]
lemma g_inv_eq_self {a : G r₀ s₀} (h : a * a = 1) : a⁻¹ = a := by
  have h2 : a⁻¹ * (a * a) = a := g_inv_mul_cancel_left a a
  rw [h, mul_one] at h2
  exact h2
lemma g_inv_mul_eq_one {a b : G r₀ s₀} : a⁻¹ * b = 1 ↔ a = b := by
  constructor
  · intro h
    have := g_mul_inv_cancel_left a b
    rw [h, mul_one] at this
    exact this
  · rintro rfl; exact g_inv_mul_cancel a
lemma g_mul_eq_iff {a b c : G r₀ s₀} : a * b = c ↔ b = a⁻¹ * c := by
  constructor
  · rintro rfl; rw [g_inv_mul_cancel_left]
  · rintro rfl; rw [g_mul_inv_cancel_left]

lemma g_mul_inv_cancel_right (a b : G r₀ s₀) : a * b * b⁻¹ = a := by
  rw [mul_assoc, g_mul_inv_cancel, mul_one]
lemma g_mul_right_cancel {a b c : G r₀ s₀} (h : a * c = b * c) : a = b := by
  rw [← g_mul_inv_cancel_right a c, h, g_mul_inv_cancel_right]
lemma g_mul_eq_right {a b : G r₀ s₀} : a * b = b ↔ a = 1 := by
  constructor
  · intro h
    rw [← g_mul_inv_cancel_right a b, h, g_mul_inv_cancel]
  · rintro rfl; exact one_mul b

lemma wprod_nil : wprod ([] : List (Lt r₀ s₀)) = 1 := by simp [wprod]

lemma wprod_cons (a : Lt r₀ s₀) (u : List (Lt r₀ s₀)) : wprod (a :: u) = genL a * wprod u := by
  simp [wprod]

lemma wprod_append (u v : List (Lt r₀ s₀)) : wprod (u ++ v) = wprod u * wprod v := by
  simp [wprod]

lemma wprod_singleton (a : Lt r₀ s₀) : wprod [a] = genL a := by simp [wprod]

lemma bar_bar (a : Lt r₀ s₀) : bar (bar a) = a := by
  rcases a with ⟨i, b⟩ | j <;> simp [bar]

lemma red_nil : Red ([] : List (Lt r₀ s₀)) := List.IsChain.nil

lemma red_singleton (a : Lt r₀ s₀) : Red [a] := List.isChain_singleton a

lemma red_cons_cons (a b : Lt r₀ s₀) (l : List (Lt r₀ s₀)) :
    Red (a :: b :: l) ↔ b ≠ bar a ∧ Red (b :: l) := List.isChain_cons_cons

lemma nf_one : nf (1 : G r₀ s₀) = [] := by
  have := nf_wprod ([] : List (Lt r₀ s₀)) red_nil
  rwa [wprod_nil] at this

lemma nf_eq_nil {g : G r₀ s₀} : nf g = [] ↔ g = 1 :=
  ⟨fun h => by rw [← wprod_nf g, h, wprod_nil], fun h => by rw [h, nf_one]⟩

lemma nf_genL (x : Lt r₀ s₀) : nf (genL x) = [x] := by
  have := nf_wprod [x] (red_singleton x)
  rwa [wprod_singleton] at this

lemma len_le_length (u : List (Lt r₀ s₀)) : len (wprod u) ≤ u.length :=
  Nat.sInf_le ⟨u, rfl, rfl⟩

lemma len_one : len (1 : G r₀ s₀) = 0 := by rw [len_eq, nf_one]; rfl

lemma len_eq_zero {g : G r₀ s₀} : len g = 0 ↔ g = 1 := by
  rw [len_eq, List.length_eq_zero_iff, nf_eq_nil]

lemma len_genL (x : Lt r₀ s₀) : len (genL x) = 1 := by rw [len_eq, nf_genL]; rfl

lemma nf_genL_mul (x : Lt r₀ s₀) (T : G r₀ s₀) :
    nf (genL x * T) <:+ nf T ∨ nf (genL x * T) = x :: nf T := by
  rcases hu : nf T with _ | ⟨y, tl⟩
  · right
    have hT : T = 1 := nf_eq_nil.mp hu
    rw [hT, mul_one, nf_genL]
  · have hT : wprod (y :: tl) = T := by rw [← hu, wprod_nf]
    have hred0 : Red (y :: tl) := by rw [← hu]; exact nf_red T
    by_cases hy : y = bar x
    · left
      have hred : Red tl := List.IsChain.tail hred0
      have : genL x * T = wprod tl := by
        rw [← hT, wprod_cons, hy, genL_bar, g_mul_inv_cancel_left]
      rw [this, nf_wprod tl hred]; exact List.suffix_cons _ _
    · right
      have hred : Red (x :: y :: tl) := (red_cons_cons _ _ _).mpr ⟨hy, hred0⟩
      have := nf_wprod _ hred
      rwa [wprod_cons, hT] at this

lemma nf_genO_mul (a : Lo r₀ s₀) (T : G r₀ s₀) :
    nf (genO a * T) <:+ nf T ∨ ∃ p, nf (genO a * T) = p :: nf T := by
  rcases a with _ | x
  · left
    have : genO (none : Lo r₀ s₀) = 1 := rfl
    rw [this, one_mul]
  · rcases nf_genL_mul x T with h | h
    · exact Or.inl h
    · exact Or.inr ⟨x, h⟩

/-! ### Products of optional letters -/

/-- The group element of a list of optional letters. -/
def iprodL (w : List (Lo r₀ s₀)) : G r₀ s₀ := (w.map genO).prod

lemma iprodL_nil : iprodL ([] : List (Lo r₀ s₀)) = 1 := by simp [iprodL]

lemma iprodL_cons (a : Lo r₀ s₀) (w : List (Lo r₀ s₀)) :
    iprodL (a :: w) = genO a * iprodL w := by simp [iprodL]

lemma iprodL_append (w w' : List (Lo r₀ s₀)) :
    iprodL (w ++ w') = iprodL w * iprodL w' := by simp [iprodL]

lemma iprod_eq {m : ℕ} (i : Fin m → Lo r₀ s₀) : iprod i = iprodL (List.ofFn i) := by
  simp only [iprod, iprodL, List.map_ofFn]
  rfl

theorem walk_hit (v : G r₀ s₀) : ∀ w : List (Lo r₀ s₀),
    nf v <:+ nf (iprodL w) → ∃ l, l ≤ w.length ∧ iprodL (w.drop l) = v := by
  intro w
  induction w with
  | nil =>
    intro h
    refine ⟨0, le_rfl, ?_⟩
    rw [iprodL_nil, nf_one] at h
    have := List.eq_nil_of_suffix_nil h
    simpa [iprodL_nil] using (nf_eq_nil.mp this).symm
  | cons a w ih =>
    intro h
    by_cases hs : nf v <:+ nf (iprodL w)
    · obtain ⟨l, hl, hv⟩ := ih hs
      exact ⟨l + 1, by simp; omega, by simpa using hv⟩
    · refine ⟨0, by simp, ?_⟩
      rw [iprodL_cons] at h
      rcases nf_genO_mul a (iprodL w) with h1 | ⟨p, hp⟩
      · exact absurd (h.trans h1) hs
      · rw [hp] at h
        rcases List.suffix_cons_iff.mp h with h2 | h2
        · simp only [List.drop_zero, iprodL_cons]
          rw [← wprod_nf v, h2, ← hp, wprod_nf]
        · exact absurd h2 hs

/-! ### Lengths -/

lemma exists_shorter : ∀ u : List (Lt r₀ s₀), ¬ Red u →
    ∃ u' : List (Lt r₀ s₀), u'.length < u.length ∧ wprod u' = wprod u
  | [], h => absurd red_nil h
  | [a], h => absurd (red_singleton a) h
  | a :: b :: l, h => by
    by_cases hb : b = bar a
    · refine ⟨l, by simp only [List.length_cons]; omega, ?_⟩
      rw [wprod_cons, wprod_cons, hb, genL_bar, g_mul_inv_cancel_left]
    · have h' : ¬ Red (b :: l) := fun h2 => h ((red_cons_cons _ _ _).mpr ⟨hb, h2⟩)
      obtain ⟨u', h1, h2⟩ := exists_shorter (b :: l) h'
      exact ⟨a :: u', by simpa using h1, by rw [wprod_cons, wprod_cons a, h2]⟩

lemma nf_of_length_le (u : List (Lt r₀ s₀)) (h : u.length ≤ len (wprod u)) :
    nf (wprod u) = u := by
  apply nf_wprod
  by_contra hr
  obtain ⟨u', h1, h2⟩ := exists_shorter u hr
  have := len_le_length u'
  rw [h2] at this
  omega

lemma len_mul_le (x y : G r₀ s₀) : len (x * y) ≤ len x + len y := by
  have := len_le_length (nf x ++ nf y)
  rwa [wprod_append, wprod_nf, wprod_nf, List.length_append, ← len_eq, ← len_eq] at this

lemma nf_mul_of_len (x y : G r₀ s₀) (h : len (x * y) = len x + len y) :
    nf (x * y) = nf x ++ nf y := by
  have := nf_of_length_le (nf x ++ nf y)
    (by rw [wprod_append, wprod_nf, wprod_nf, List.length_append, ← len_eq, ← len_eq, h])
  rwa [wprod_append, wprod_nf, wprod_nf] at this

lemma len_prod_le : ∀ xs : List (G r₀ s₀), len xs.prod ≤ (xs.map len).sum
  | [] => by simp [len_one]
  | x :: xs => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (len_mul_le _ _).trans (Nat.add_le_add_left (len_prod_le xs) _)

theorem nf_prod : ∀ xs : List (G r₀ s₀), len xs.prod = (xs.map len).sum →
    nf xs.prod = (xs.map nf).flatten
  | [], _ => by simp [nf_one]
  | x :: xs, h => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons, List.flatten_cons] at h ⊢
    have h1 := len_mul_le x xs.prod
    have h2 := len_prod_le xs
    rw [nf_mul_of_len x xs.prod (by omega), nf_prod xs (by omega)]

/-! ### Inverse words -/

/-- The inverse word. -/
def ibar (u : List (Lt r₀ s₀)) : List (Lt r₀ s₀) := (u.map bar).reverse

lemma ibar_nil : ibar ([] : List (Lt r₀ s₀)) = [] := rfl

lemma ibar_cons (a : Lt r₀ s₀) (u : List (Lt r₀ s₀)) : ibar (a :: u) = ibar u ++ [bar a] := by
  simp [ibar]

lemma ibar_append (u v : List (Lt r₀ s₀)) : ibar (u ++ v) = ibar v ++ ibar u := by
  simp [ibar]

lemma ibar_length (u : List (Lt r₀ s₀)) : (ibar u).length = u.length := by simp [ibar]

lemma wprod_ibar (u : List (Lt r₀ s₀)) : wprod (ibar u) = (wprod u)⁻¹ := by
  induction u with
  | nil => simp [ibar_nil, wprod_nil]
  | cons a u ih =>
    rw [ibar_cons, wprod_append, ih, wprod_singleton, genL_bar, wprod_cons, g_mul_inv_rev]

lemma red_ibar (u : List (Lt r₀ s₀)) (h : Red u) : Red (ibar u) := by
  unfold Red ibar
  rw [List.isChain_reverse, List.isChain_map]
  refine List.IsChain.imp (fun a b hab => ?_) h
  show bar a ≠ bar (bar b)
  rw [bar_bar]
  exact fun h => hab h.symm

lemma nf_inv (g : G r₀ s₀) : nf g⁻¹ = ibar (nf g) := by
  have := nf_wprod (ibar (nf g)) (red_ibar _ (nf_red g))
  rwa [wprod_ibar, wprod_nf] at this

lemma len_inv (g : G r₀ s₀) : len g⁻¹ = len g := by
  rw [len_eq, nf_inv, ibar_length, ← len_eq]

lemma wprod_replicate (c : List (Lt r₀ s₀)) (k : ℕ) :
    wprod (List.replicate k c).flatten = wprod c ^ k := by
  induction k with
  | zero => simp [wprod_nil]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wprod_append, ih, pow_succ']

/-- The normal form of a reduced conjugate of a power. -/
theorem nf_conj_pow (a z : G r₀ s₀) (k : ℕ)
    (h : len (a * z ^ k * a⁻¹) = 2 * len a + k * len z) :
    nf (a * z ^ k * a⁻¹) = nf a ++ (List.replicate k (nf z)).flatten ++ ibar (nf a) := by
  have hp : (a :: (List.replicate k z ++ [a⁻¹])).prod = a * z ^ k * a⁻¹ := by
    simp [mul_assoc]
  have hl : ((a :: (List.replicate k z ++ [a⁻¹])).map len).sum = 2 * len a + k * len z := by
    simp [len_inv]; ring
  have := nf_prod (a :: (List.replicate k z ++ [a⁻¹])) (by rw [hp, hl, h])
  rw [hp] at this
  rw [this]
  simp [nf_inv]

/-- The normal form of a reduced conjugate of a letter. -/
theorem nf_conj_letter (a : G r₀ s₀) (x : Lt r₀ s₀)
    (h : len (a * genL x * a⁻¹) = 2 * len a + 1) :
    nf (a * genL x * a⁻¹) = nf a ++ [x] ++ ibar (nf a) := by
  have hp : ([a, genL x, a⁻¹] : List (G r₀ s₀)).prod = a * genL x * a⁻¹ := by
    simp [mul_assoc]
  have hl : (([a, genL x, a⁻¹] : List (G r₀ s₀)).map len).sum = 2 * len a + 1 := by
    simp [len_inv, len_genL]; ring
  have := nf_prod [a, genL x, a⁻¹] (by rw [hp, hl, h])
  rw [hp] at this
  rw [this]
  simp [nf_inv, nf_genL]

/-! ### Involutions -/

lemma bar_fixed (x : Lt r₀ s₀) (h : x = bar x) : ∃ j : Fin s₀, x = Sum.inr j := by
  rcases x with ⟨i, b⟩ | j
  · simp [bar] at h
  · exact ⟨j, rfl⟩

lemma palin : ∀ (n : ℕ) (u : List (Lt r₀ s₀)), u.length = n → Red u → u = ibar u → u ≠ [] →
    ∃ (α : List (Lt r₀ s₀)) (j : Fin s₀), u = α ++ [Sum.inr j] ++ ibar α := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hred hpal hne
    rcases u with _ | ⟨x, u'⟩
    · exact absurd rfl hne
    rcases List.eq_nil_or_concat' u' with rfl | ⟨v, y, rfl⟩
    · have hx : x = bar x := by simpa [ibar] using hpal
      obtain ⟨j, rfl⟩ := bar_fixed x hx
      exact ⟨[], j, by simp [ibar_nil]⟩
    · rw [ibar_cons, ibar_append] at hpal
      have hpal' : x :: (v ++ [y]) = bar y :: (ibar v ++ [bar x]) := by
        simpa [ibar] using hpal
      obtain ⟨hxy, hrest⟩ := List.cons.inj hpal'
      obtain ⟨hv, hy⟩ := List.append_inj' hrest rfl
      have hy' : y = bar x := by simpa using hy
      subst hy'
      have hvne : v ≠ [] := by
        rintro rfl
        have := (red_cons_cons x (bar x) []).mp hred
        exact this.1 rfl
      have hredv : Red v := hred.infix ⟨[x], [bar x], by simp⟩
      obtain ⟨α, j, hα⟩ := ih v.length (by simp at hn; omega) v rfl hredv hv hvne
      refine ⟨x :: α, j, ?_⟩
      rw [ibar_cons]
      conv_lhs => rw [hα]
      simp

lemma genL_inr_mul_self (j : Fin s₀) :
    genL (Sum.inr j : Lt r₀ s₀) * genL (Sum.inr j : Lt r₀ s₀) = 1 := by
  have h := genL_bar (Sum.inr j : Lt r₀ s₀)
  have hb : bar (Sum.inr j : Lt r₀ s₀) = Sum.inr j := rfl
  rw [hb] at h
  nth_rewrite 2 [h]
  exact g_mul_inv_cancel _

lemma genL_ne_one (x : Lt r₀ s₀) : genL x ≠ 1 := by
  intro h
  have := nf_genL x
  rw [h, nf_one] at this
  exact List.cons_ne_nil _ _ this.symm

theorem inv_of_conj (a : G r₀ s₀) (j : Fin s₀) :
    a * genL (Sum.inr j) * a⁻¹ ≠ 1 ∧
      (a * genL (Sum.inr j) * a⁻¹) * (a * genL (Sum.inr j) * a⁻¹) = 1 := by
  constructor
  · intro h
    apply genL_ne_one (Sum.inr j : Lt r₀ s₀)
    have : genL (Sum.inr j : Lt r₀ s₀) = a⁻¹ * (a * genL (Sum.inr j) * a⁻¹) * a := by
      simp only [mul_assoc, g_inv_mul_cancel_left, g_inv_mul_cancel, mul_one]
    rw [this, h, mul_one, g_inv_mul_cancel]
  · have : (a * genL (Sum.inr j) * a⁻¹) * (a * genL (Sum.inr j) * a⁻¹) =
        a * (genL (Sum.inr j : Lt r₀ s₀) * genL (Sum.inr j)) * a⁻¹ := by
      simp only [mul_assoc, g_inv_mul_cancel_left]
    rw [this, genL_inr_mul_self, mul_one, g_mul_inv_cancel]

theorem inv_exists (g : G r₀ s₀) (h1 : g ≠ 1) (h2 : g * g = 1) :
    ∃ (a : G r₀ s₀) (j : Fin s₀), g = a * genL (Sum.inr j) * a⁻¹ ∧ len g = 2 * len a + 1 := by
  have hinv : g⁻¹ = g := g_inv_eq_self h2
  have hpal : nf g = ibar (nf g) := by
    conv_lhs => rw [← hinv]
    exact nf_inv g
  obtain ⟨α, j, hα⟩ := palin _ (nf g) rfl (nf_red g) hpal (fun h => h1 (nf_eq_nil.mp h))
  have hredα : Red α := by
    have := nf_red g
    rw [hα] at this
    exact this.infix ⟨[], [Sum.inr j] ++ ibar α, by simp⟩
  have hnfa : nf (wprod α) = α := nf_wprod α hredα
  refine ⟨wprod α, j, ?_, ?_⟩
  · conv_lhs => rw [← wprod_nf g, hα]
    rw [wprod_append, wprod_append, wprod_singleton, wprod_ibar]
  · rw [len_eq g, len_eq (wprod α), hnfa, hα]
    simp [ibar_length]; ring

theorem inv_unique (a a' : G r₀ s₀) (j j' : Fin s₀)
    (h : a * genL (Sum.inr j) * a⁻¹ = a' * genL (Sum.inr j') * a'⁻¹)
    (hl : len (a * genL (Sum.inr j) * a⁻¹) = 2 * len a + 1)
    (hl' : len (a' * genL (Sum.inr j') * a'⁻¹) = 2 * len a' + 1) : a = a' ∧ j = j' := by
  have e1 := nf_conj_letter a (Sum.inr j) hl
  have e2 := nf_conj_letter a' (Sum.inr j') hl'
  have hlen : len a = len a' := by rw [h] at hl; omega
  rw [h, e2, List.append_assoc, List.append_assoc] at e1
  obtain ⟨h3, h4⟩ := List.append_inj e1 (by rw [← len_eq, ← len_eq, hlen])
  have ha : a = a' := by rw [← wprod_nf a, ← wprod_nf a', h3]
  refine ⟨ha.symm ▸ rfl, ?_⟩
  · have := (List.cons.inj h4).1
    exact (Sum.inr.inj this).symm

/-! ### Balls -/

/-- The elements that are products of `m` optional letters (= elements of length at most `m`). -/
def Ball (r₀ s₀ m : ℕ) : Finset (G r₀ s₀) :=
  (univ : Finset (Fin m → Lo r₀ s₀)).image iprod

lemma iprodL_mem_Ball (w : List (Lo r₀ s₀)) : iprodL w ∈ Ball r₀ s₀ w.length := by
  refine Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, ?_⟩
  rw [iprod_eq, List.ofFn_get]

lemma iprodL_map_some (u : List (Lt r₀ s₀)) : iprodL (u.map some) = wprod u := by
  induction u with
  | nil => simp [iprodL_nil, wprod_nil]
  | cons a u ih => rw [List.map_cons, iprodL_cons, ih, wprod_cons]; rfl

lemma iprodL_replicate_none (n : ℕ) : iprodL (List.replicate n (none : Lo r₀ s₀)) = 1 := by
  induction n with
  | zero => simp [iprodL_nil]
  | succ n ih => rw [List.replicate_succ, iprodL_cons, ih]; rfl

lemma mem_Ball_of_len {m : ℕ} (g : G r₀ s₀) (h : len g ≤ m) : g ∈ Ball r₀ s₀ m := by
  set w : List (Lo r₀ s₀) := (nf g).map some ++ List.replicate (m - len g) none with hw
  have hlen : w.length = m := by
    simp only [hw, List.length_append, List.length_map, List.length_replicate, ← len_eq]
    omega
  have hprod : iprodL w = g := by
    rw [hw, iprodL_append, iprodL_map_some, iprodL_replicate_none, mul_one, wprod_nf]
  have := iprodL_mem_Ball w
  rwa [hlen, hprod] at this

lemma len_iprodL_le : ∀ w : List (Lo r₀ s₀), len (iprodL w) ≤ w.length
  | [] => by simp [iprodL_nil, len_one]
  | a :: w => by
    rw [iprodL_cons, List.length_cons]
    have ih := len_iprodL_le w
    rcases a with _ | x
    · have : genO (none : Lo r₀ s₀) = 1 := rfl
      rw [this, one_mul]; omega
    · have h1 := len_mul_le (genL x) (iprodL w)
      have h2 := len_genL x
      have : genO (some x) = genL x := rfl
      rw [this]; omega

lemma len_iprod_le {m : ℕ} (i : Fin m → Lo r₀ s₀) : len (iprod i) ≤ m := by
  have := len_iprodL_le (List.ofFn i)
  rwa [← iprod_eq, List.length_ofFn] at this

end BordenaveCollins.PartP2

end
end

section
/-!
# Part P2, module 2: block sums, first-passage kernels, convolution chains
-/

open Finset
open scoped Classical

noncomputable section

namespace BordenaveCollins.PartP2

variable {r₀ s₀ : ℕ}

variable (L : Lin r₀ s₀)

abbrev Mt := Matrix (Fin L.Dm) (Fin L.Dm) ℂ

def Omg : ℕ → ℕ → (List (Lo r₀ s₀) → ℂ) → Mt L
  | _, 0, φ => φ [] • (1 : Mt L)
  | t, n + 1, φ => ∑ a : Lo r₀ s₀, L.B t a * Omg (t + 1) n (fun w => φ (a :: w))

theorem Omg_congr : ∀ (n t : ℕ) (φ ψ : List (Lo r₀ s₀) → ℂ),
    (∀ w, w.length = n → φ w = ψ w) → Omg L t n φ = Omg L t n ψ
  | 0, t, φ, ψ, h => by simp [Omg, h [] rfl]
  | n + 1, t, φ, ψ, h => by
    simp only [Omg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Omg_congr n (t + 1) _ (fun w => ψ (a :: w)) (fun w hw => h _ (by simp [hw]))]

theorem Omg_add : ∀ (n t : ℕ) (φ ψ : List (Lo r₀ s₀) → ℂ),
    Omg L t n (fun w => φ w + ψ w) = Omg L t n φ + Omg L t n ψ
  | 0, t, φ, ψ => by simp [Omg, add_smul]
  | n + 1, t, φ, ψ => by
    simp only [Omg]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Omg_add n (t + 1) (fun w => φ (a :: w)) (fun w => ψ (a :: w)), mul_add]

theorem Omg_smul (c : ℂ) : ∀ (n t : ℕ) (φ : List (Lo r₀ s₀) → ℂ),
    Omg L t n (fun w => c * φ w) = c • Omg L t n φ
  | 0, t, φ => by simp [Omg, smul_smul]
  | n + 1, t, φ => by
    simp only [Omg]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Omg_smul c n (t + 1) (fun w => φ (a :: w)), mul_smul_comm]

theorem Omg_zero : ∀ (n t : ℕ), Omg L t n (fun _ => (0 : ℂ)) = 0
  | 0, t => by simp [Omg]
  | n + 1, t => by simp [Omg, Omg_zero n]

theorem Omg_sum {ι : Type*} (s : Finset ι) (n t : ℕ) (φ : ι → List (Lo r₀ s₀) → ℂ) :
    Omg L t n (fun w => ∑ i ∈ s, φ i w) = ∑ i ∈ s, Omg L t n (φ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Omg_zero L n t
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Omg_add L n t (φ a) (fun w => ∑ i ∈ s, φ i w), ih]

theorem Omg_split (φ1 φ2 : List (Lo r₀ s₀) → ℂ) : ∀ (a t b : ℕ),
    Omg L t (a + b) (fun w => φ1 (w.take a) * φ2 (w.drop a)) = Omg L t a φ1 * Omg L (t + a) b φ2 := by
  intro a
  induction a generalizing φ1 with
  | zero =>
    intro t b
    have := Omg_smul L (φ1 []) b t φ2
    simp only [Omg, List.take_zero, List.drop_zero, zero_add, add_zero, smul_mul_assoc, one_mul]
    exact this
  | succ a ih =>
    intro t b
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    simp only [Omg, List.take_succ_cons, List.drop_succ_cons, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc]
    congr 1
    have := ih (fun y => φ1 (x :: y)) (t + 1) b
    rw [show t + (a + 1) = t + 1 + a by omega]
    exact this

/-! ### Kernels -/

def Fr (t n : ℕ) (u : G r₀ s₀) : Mt L :=
  Omg L t n (fun w => if iprodL w = u then 1 else 0)

def FPc (v : G r₀ s₀) (w : List (Lo r₀ s₀)) : Prop :=
  iprodL w = v ∧ ∀ l, 1 ≤ l → l < w.length → iprodL (w.drop l) ≠ v

def FP (t n : ℕ) (v : G r₀ s₀) : Mt L :=
  Omg L t n (fun w => if FPc v w then 1 else 0)

lemma ite_mul_ite (A B : Prop) [Decidable A] [Decidable B] : ((if A then (1 : ℂ) else 0) * (if B then 1 else 0)) =
    if A ∧ B then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

lemma iprodL_split (w : List (Lo r₀ s₀)) (n : ℕ) :
    iprodL w = iprodL (w.take n) * iprodL (w.drop n) := by
  conv_lhs => rw [← List.take_append_drop n w]
  exact iprodL_append _ _

theorem fr_scalar (V v : G r₀ s₀) (hv : v ≠ 1) (hs : nf v <:+ nf (V * v))
    (w : List (Lo r₀ s₀)) :
    ((if iprodL w = V * v then 1 else 0 : ℂ)) =
      ∑ n' ∈ Finset.range (w.length + 1),
        (if iprodL (w.take n') = V then 1 else 0) * (if FPc v (w.drop n') then 1 else 0) := by
  simp_rw [ite_mul_ite]
  by_cases hW : iprodL w = V * v
  · rw [if_pos hW]
    obtain ⟨l0, hl0, hl0v⟩ := walk_hit v w (by rw [hW]; exact hs)
    set P : ℕ → Prop := fun l => iprodL (w.drop l) = v with hP
    set n0 := Nat.findGreatest P w.length with hn0
    have hspec : P n0 := Nat.findGreatest_spec (P := P) hl0 hl0v
    have hn0le : n0 ≤ w.length := Nat.findGreatest_le _
    have hgreat : ∀ k, n0 < k → k ≤ w.length → ¬ P k := fun k hk hkl =>
      Nat.findGreatest_is_greatest hk hkl
    have hmain : ∀ n', n' ≤ w.length →
        ((iprodL (w.take n') = V ∧ FPc v (w.drop n')) ↔ n' = n0) := by
      intro n' hn'
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- n' < n0
          have hlen : (w.drop n').length = w.length - n' := List.length_drop
          have hlt2 : n0 - n' < (w.drop n').length := by
            rcases Nat.lt_or_ge n0 w.length with h | h
            · omega
            · have : n0 = w.length := le_antisymm hn0le h
              -- then drop n0 w = [] and iprodL = 1 ≠ v
              exfalso
              have hd : w.drop n0 = [] := by simp [this]
              have := hspec
              simp only [hP, hd, iprodL_nil] at this
              exact hv this.symm
          refine h3 (n0 - n') (by omega) hlt2 ?_
          rw [List.drop_drop, Nat.add_sub_cancel' hlt.le]
          exact hspec
        · exact hgreat n' hgt hn' h2
      · rintro rfl
        refine ⟨?_, hspec, ?_⟩
        · have := iprodL_split w n0
          rw [hW] at this
          have h2 : iprodL (w.drop n0) = v := hspec
          rw [h2] at this
          exact (g_mul_right_cancel this).symm
        · intro l hl1 hl2 hlv
          rw [List.drop_drop] at hlv
          exact hgreat (n0 + l) (by omega) (by
            have : (w.drop n0).length = w.length - n0 := List.length_drop
            omega) hlv
    rw [Finset.sum_eq_single n0]
    · rw [if_pos]
      exact (hmain n0 hn0le).mpr rfl
    · intro b hb hbne
      rw [if_neg]
      intro hh
      exact hbne ((hmain b (by have := Finset.mem_range.mp hb; omega)).mp hh)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hW]
    symm
    refine Finset.sum_eq_zero fun n' _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, _⟩
    apply hW
    rw [iprodL_split w n', h1, h2]

theorem Fr_rec (V v : G r₀ s₀) (hv : v ≠ 1) (hs : nf v <:+ nf (V * v))
    (t n : ℕ) :
    Fr L t n (V * v) = ∑ n' ∈ Finset.range (n + 1), Fr L t n' V * FP L (t + n') (n - n') v := by
  unfold Fr FP
  rw [Omg_congr L n t _ (fun w => ∑ n' ∈ Finset.range (n + 1),
      (if iprodL (w.take n') = V then (1 : ℂ) else 0) *
        (if FPc v (w.drop n') then 1 else 0))
      (fun w hw => by rw [fr_scalar V v hv hs w, hw]), Omg_sum]
  refine Finset.sum_congr rfl fun n' hn' => ?_
  have hle : n' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  exact Omg_split L (fun x => if iprodL x = V then (1 : ℂ) else 0)
    (fun y => if FPc v y then (1 : ℂ) else 0) n' t b

/-! ### First passage expansion (Lemma 9.4) -/

def NR (w : List (Lo r₀ s₀)) : Prop := ∀ l, 1 ≤ l → l < w.length → iprodL (w.drop l) ≠ 1

def Rc (w : List (Lo r₀ s₀)) : Prop := iprodL w = 1 ∧ NR w

def γ (s : ℕ) (x : List (Lo r₀ s₀)) : ℂ := if s = 0 then 1 else -(if Rc x then 1 else 0)

def Gam (t s : ℕ) : Mt L := Omg L t s (γ s)

lemma Rc_take_iff (v : G r₀ s₀) (w : List (Lo r₀ s₀)) (hW : iprodL w = v) (i : ℕ)
    (hi : i < w.length) (hv : iprodL (w.drop (i + 1)) = v) :
    Rc (w.take (i + 1)) ↔ ∀ j, j < i → iprodL (w.drop (j + 1)) ≠ v := by
  have hlen : (w.take (i + 1)).length = i + 1 := by simp; omega
  have hsplit : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop _ _).symm
  have hx : iprodL (w.take (i + 1)) = 1 := by
    have := iprodL_split w (i + 1)
    rw [hW, hv] at this
    exact (g_mul_eq_right.mp this.symm)
  have hj : ∀ j, j < i → iprodL (w.drop (j + 1)) = iprodL ((w.take (i + 1)).drop (j + 1)) * v := by
    intro j hji
    conv_lhs => rw [hsplit]
    rw [List.drop_append_of_le_length (by omega), iprodL_append, hv]
  constructor
  · rintro ⟨-, hNR⟩ j hji h
    apply hNR (j + 1) (by omega) (by omega)
    rw [hj j hji] at h
    exact g_mul_eq_right.mp h
  · intro h
    refine ⟨hx, fun l hl1 hl2 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    intro h1
    apply h j (by omega)
    rw [hj j (by omega), h1, one_mul]

theorem fp_scalar (v : G r₀ s₀) (hv : v ≠ 1) (w : List (Lo r₀ s₀)) :
    (if FPc v w then (1 : ℂ) else 0) = ∑ s ∈ Finset.range (w.length + 1),
      γ s (w.take s) * (if iprodL (w.drop s) = v then 1 else 0) := by
  rw [Finset.sum_range_succ']
  simp only [γ, List.take_zero, List.drop_zero, if_true, one_mul, Nat.add_one_ne_zero, if_false]
  by_cases hW : iprodL w = v
  · rw [if_pos hW]
    simp_rw [neg_mul, ite_mul_ite, Finset.sum_neg_distrib, Finset.sum_boole]
    set n := w.length with hn
    set Zs := (Finset.range n).filter (fun i => iprodL (w.drop (i + 1)) = v) with hZs
    have hfil : ((Finset.range n).filter (fun i => Rc (w.take (i + 1)) ∧
        iprodL (w.drop (i + 1)) = v)) = (Zs.filter fun i => ∀ j, j < i → j ∉ Zs) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, hZs]
      constructor
      · rintro ⟨hi, hR, hvi⟩
        refine ⟨⟨hi, hvi⟩, fun j hj hjZ => ?_⟩
        exact (Rc_take_iff v w hW i hi hvi).mp hR j hj hjZ.2
      · rintro ⟨⟨hi, hvi⟩, hj⟩
        refine ⟨hi, (Rc_take_iff v w hW i hi hvi).mpr fun j hji hjv => ?_, hvi⟩
        exact hj j hji ⟨by omega, hjv⟩
    rw [hfil]
    by_cases hZ : Zs.Nonempty
    · set i0 := Zs.min' hZ with hi0
      have hcard : (Zs.filter fun i => ∀ j, j < i → j ∉ Zs) = {i0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hiZ, hj⟩
          have h1 : i0 ≤ i := Finset.min'_le _ _ hiZ
          by_contra hne
          exact hj i0 (lt_of_le_of_ne h1 (Ne.symm hne)) (Finset.min'_mem _ _)
        · rintro rfl
          refine ⟨Finset.min'_mem _ _, fun j hj hjZ => ?_⟩
          exact absurd (Finset.min'_le _ _ hjZ) (not_le.mpr hj)
      rw [hcard, Finset.card_singleton]
      rw [if_neg]
      · norm_num
      · rintro ⟨-, h2⟩
        obtain ⟨i, hiZ⟩ := hZ
        simp only [hZs, Finset.mem_filter, Finset.mem_range] at hiZ
        by_cases hin : i + 1 < n
        · exact h2 (i + 1) (by omega) hin hiZ.2
        · have : i + 1 = n := by omega
          have hd : w.drop (i + 1) = [] := by simp [this, hn]
          rw [hd, iprodL_nil] at hiZ
          exact hv hiZ.2.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hZ
      have : (Zs.filter fun i => ∀ j, j < i → j ∉ Zs) = ∅ := by simp [hZ]
      rw [this, Finset.card_empty, if_pos]
      · norm_num
      · refine ⟨hW, fun l hl1 hl2 hlv => ?_⟩
        have : l - 1 ∈ Zs := by
          simp only [hZs, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [show l - 1 + 1 = l by omega]
          exact hlv
        rw [hZ] at this
        simp at this
  · rw [if_neg (fun h => hW h.1), if_neg hW, add_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : iprodL (w.drop (i + 1)) = v
    · by_cases h2 : Rc (w.take (i + 1))
      · exfalso
        apply hW
        rw [iprodL_split w (i + 1), h2.1, h1, one_mul]
      · simp [h2]
    · simp [h1]

theorem FP_expand (v : G r₀ s₀) (hv : v ≠ 1) (t n : ℕ) :
    FP L t n v = ∑ s ∈ Finset.range (n + 1), Gam L t s * Fr L (t + s) (n - s) v := by
  unfold FP Gam Fr
  rw [Omg_congr L n t _ (fun w => ∑ s ∈ Finset.range (n + 1),
      γ s (w.take s) * (if iprodL (w.drop s) = v then (1 : ℂ) else 0))
      (fun w hw => by rw [fp_scalar v hv w, hw]), Omg_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  rw [Nat.add_sub_cancel_left]
  exact Omg_split L (γ s) (fun y => if iprodL y = v then (1 : ℂ) else 0) s t b

/-! ### Convolution of kernels -/

def cv {α : Type*} [NonUnitalNonAssocSemiring α] (F G : ℕ → ℕ → α) : ℕ → ℕ → α :=
  fun t n => ∑ a ∈ Finset.range (n + 1), F t a * G (t + a) (n - a)

theorem cv_assoc {α : Type*} [NonUnitalSemiring α] (A B C : ℕ → ℕ → α) :
    cv (cv A B) C = cv A (cv B C) := by
  funext t n
  simp only [cv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun b => Finset.Ico b (n + 1))]
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [show n + 1 - b = n - b + 1 by omega]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Nat.add_sub_cancel_left, mul_assoc, ← add_assoc, Nat.sub_add_eq]
  · intro a b
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega

def chainR {α : Type*} [NonUnitalNonAssocSemiring α] (k : ℕ → ℕ → α) :
    List (ℕ → ℕ → α) → (ℕ → ℕ → α)
  | [] => k
  | k' :: ks => cv k (chainR k' ks)

theorem chainR_snoc {α : Type*} [NonUnitalSemiring α] (ks : List (ℕ → ℕ → α)) :
    ∀ (k Z : ℕ → ℕ → α), cv (chainR k ks) Z = chainR k (ks ++ [Z]) := by
  induction ks with
  | nil => intro k Z; rfl
  | cons k' ks ih =>
    intro k Z
    simp only [chainR, List.cons_append]
    rw [cv_assoc, ih]

/-! ### Chains of blocks -/

def FrK (u : G r₀ s₀) : ℕ → ℕ → Mt L := fun t n => Fr L t n u

def FPK (v : G r₀ s₀) : ℕ → ℕ → Mt L := fun t n => FP L t n v

theorem Fr_rec_cv (V v : G r₀ s₀) (hv : v ≠ 1) (hs : nf v <:+ nf (V * v)) :
    FrK L (V * v) = cv (FrK L V) (FPK L v) := by
  funext t n
  exact Fr_rec L V v hv hs t n

theorem FPK_eq (v : G r₀ s₀) (hv : v ≠ 1) :
    FPK L v = cv (Gam L) (FrK L v) := by
  funext t n
  exact FP_expand L v hv t n

def blockList (Bs : List (List (Lt r₀ s₀))) : List (ℕ → ℕ → Mt L) :=
  Bs.flatMap fun B => [Gam L, FrK L (wprod B)]

theorem Fr_chain (B1 : List (Lt r₀ s₀)) :
    ∀ (Bs : List (List (Lt r₀ s₀))), (∀ B ∈ Bs, B ≠ []) →
      Red (B1 ++ Bs.flatten) →
      FrK L (wprod (B1 ++ Bs.flatten)) = chainR (FrK L (wprod B1)) (blockList L Bs) := by
  intro Bs
  induction Bs using List.reverseRecOn with
  | nil => intro _ _; simp [blockList, chainR]
  | append_singleton Bs' B ih =>
    intro hne hred
    have hBne : B ≠ [] := hne B (by simp)
    have hne' : ∀ B' ∈ Bs', B' ≠ [] := fun B' h => hne B' (by simp [h])
    rw [List.flatten_append, List.flatten_singleton, ← List.append_assoc] at hred ⊢
    have hredP : Red (B1 ++ Bs'.flatten) := hred.infix ⟨[], B, by simp⟩
    have hredB : Red B := hred.infix ⟨B1 ++ Bs'.flatten, [], by simp⟩
    have hmkB : nf (wprod B) = B := nf_wprod B hredB
    have hmkPB : nf (wprod (B1 ++ Bs'.flatten ++ B)) = B1 ++ Bs'.flatten ++ B := nf_wprod _ hred
    have hv : wprod B ≠ 1 := by
      intro h
      rw [← nf_eq_nil, hmkB] at h
      exact hBne h
    have hs : nf (wprod B) <:+ nf (wprod (B1 ++ Bs'.flatten) * wprod B) := by
      rw [← wprod_append, hmkPB, hmkB]
      exact List.suffix_append _ _
    rw [wprod_append, Fr_rec_cv L _ _ hv hs, FPK_eq L _ hv, ih hne' hredP]
    simp only [blockList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← cv_assoc, chainR_snoc, chainR_snoc]
    simp

end BordenaveCollins.PartP2

end
end

section
/-!
# Part P2, module 3: operators on `ℓ²(G)`, entry bounds, Bessel
-/

open Finset
open scoped Classical

noncomputable section

namespace BordenaveCollins.PartP2

variable {r₀ s₀ : ℕ}

variable (L : Lin r₀ s₀)

open scoped InnerProductSpace

def delta (v : G r₀ s₀) : DerandSq.L2 (G r₀ s₀) := lp.single 2 v (1 : ℂ)

lemma leftReg_apply (g : G r₀ s₀) (f : DerandSq.L2 (G r₀ s₀)) (h : G r₀ s₀) :
    DerandSq.leftReg g f h = f (g⁻¹ * h) := rfl

theorem tensorOp_apply {a : Type*} [Fintype a] [DecidableEq a] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (σ : Matrix a a ℂ) (ω : E →L[ℂ] E)
    (x : AccessibleMaps.Composite a E) (i : a) :
    (AccessibleMaps.tensorOp σ ω x) i = ∑ j, σ i j • ω (x j) := by
  simp [AccessibleMaps.tensorOp, AccessibleMaps.inject]
  simp [Pi.single_apply]

abbrev Vec := PiLp 2 (fun _ : Fin L.Dm => DerandSq.L2 (G r₀ s₀))

def ev (y : Fin L.Dm) : Vec L := PiLp.single 2 y (delta (1 : G r₀ s₀))

lemma ev_apply (y x : Fin L.Dm) (u : G r₀ s₀) :
    (ev L y) x u = if x = y then (if u = 1 then 1 else 0) else 0 := by
  by_cases h : x = y
  · subst h
    by_cases hu : u = 1 <;> simp [ev, delta, lp.single_apply, hu, Pi.single_apply]
  · simp [ev, h]

lemma ev_norm (y : Fin L.Dm) : ‖ev L y‖ = 1 := by
  simp [ev, delta]

lemma X_apply (j : ℕ) (z : Vec L) (x : Fin L.Dm) (u : G r₀ s₀) :
    (Xop L j z) x u = ∑ x', ∑ a : Lo r₀ s₀, L.B j a x x' * (z x') ((genO a)⁻¹ * u) := by
  unfold Xop
  simp only [ContinuousLinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, tensorOp_apply,
    lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, leftReg_apply]
  rw [Finset.sum_comm]

def XP : ℕ → ℕ → (Vec L →L[ℂ] Vec L)
  | _, 0 => 1
  | t, n + 1 => Xop L t * XP (t + 1) n

theorem Fr_succ (t n : ℕ) (u : G r₀ s₀) :
    Fr L t (n + 1) u = ∑ a : Lo r₀ s₀, L.B t a * Fr L (t + 1) n ((genO a)⁻¹ * u) := by
  unfold Fr
  simp only [Omg]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply Omg_congr
  intro w _
  rw [iprodL_cons]
  simp only [g_mul_eq_iff]

theorem Fr_entry : ∀ (n t : ℕ) (u : G r₀ s₀) (x y : Fin L.Dm),
    Fr L t n u x y = (XP L t n (ev L y)) x u
  | 0, t, u, x, y => by
    simp only [Fr, Omg, XP, iprodL_nil, ContinuousLinearMap.one_apply]
    rw [ev_apply]
    by_cases hxy : x = y <;> by_cases hu : u = 1 <;> simp [hxy, hu, Matrix.one_apply, eq_comm]
  | n + 1, t, u, x, y => by
    rw [Fr_succ]
    simp only [XP, ContinuousLinearMap.mul_apply]
    rw [X_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Fr_entry n (t + 1) _ x' y]

theorem XP_norm (ρ : ℝ) (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) : ∀ n t, ‖XP L t n‖ ≤ ρ ^ n := by
  intro n
  induction n with
  | zero =>
    intro t
    have : XP L t 0 = ContinuousLinearMap.id ℂ _ := rfl
    rw [this, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    intro t
    have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
    have : XP L t (n + 1) = Xop L t * XP L (t + 1) n := rfl
    rw [this, pow_succ']
    have hc : ‖(Xop L t).comp (XP L (t + 1) n)‖ ≤ ‖Xop L t‖ * ‖XP L (t + 1) n‖ :=
      ContinuousLinearMap.opNorm_comp_le (Xop L t) (XP L (t + 1) n)
    exact hc.trans (mul_le_mul (hρ t) (ih (t + 1)) (norm_nonneg _) h0)

lemma entry_le (Z : Vec L) (x : Fin L.Dm) (u : G r₀ s₀) : ‖Z x u‖ ≤ ‖Z‖ :=
  (lp.norm_apply_le_norm (by simp) (Z x) u).trans (PiLp.norm_apply_le Z x)

lemma bessel (Z : Vec L) (S : Finset (G r₀ s₀)) :
    ∑ x, ∑ u ∈ S, ‖Z x u‖ ^ 2 ≤ ‖Z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun x _ => ?_
  have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (Z x) S
  simpa using this

theorem Fr_entry_le (ρ : ℝ) (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (t n : ℕ) (u : G r₀ s₀)
    (x y : Fin L.Dm) : ‖Fr L t n u x y‖ ≤ ρ ^ n := by
  rw [Fr_entry]
  refine (entry_le L _ x u).trans ?_
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ev_norm, mul_one]
  exact XP_norm L ρ hρ n t

theorem Fr_bessel (ρ : ℝ) (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (t n : ℕ) (S : Finset (G r₀ s₀))
    (y : Fin L.Dm) : ∑ x, ∑ u ∈ S, ‖Fr L t n u x y‖ ^ 2 ≤ ρ ^ (2 * n) := by
  simp_rw [Fr_entry]
  refine (bessel L _ S).trans ?_
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have : ‖XP L t n (ev L y)‖ ≤ ρ ^ n := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ev_norm, mul_one]
    exact XP_norm L ρ hρ n t
  calc ‖XP L t n (ev L y)‖ ^ 2 ≤ (ρ ^ n) ^ 2 := by gcongr
    _ = ρ ^ (2 * n) := by rw [← pow_mul, mul_comm]

/-! ### The projection `Q` -/

def Qop : DerandSq.L2 (G r₀ s₀) →L[ℂ] DerandSq.L2 (G r₀ s₀) :=
  ContinuousLinearMap.id ℂ _ - (innerSL ℂ (delta (1 : G r₀ s₀))).smulRight (delta 1)

lemma Qop_apply (f : DerandSq.L2 (G r₀ s₀)) (u : G r₀ s₀) :
    Qop f u = if u = 1 then 0 else f u := by
  have h1 : (innerSL ℂ (delta (1 : G r₀ s₀))) f = f 1 := by
    simp [delta, lp.inner_single_left]
  simp only [Qop, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, h1, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hu : u = 1
  · subst hu; simp [delta, lp.single_apply]
  · simp [delta, lp.single_apply, hu, Pi.single_apply]

lemma Qop_norm (f : DerandSq.L2 (G r₀ s₀)) : ‖Qop f‖ ≤ ‖f‖ := by
  have h1 : f = Qop f + (f 1) • delta (1 : G r₀ s₀) := by
    ext u
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Qop_apply]
    by_cases hu : u = 1
    · subst hu; simp [delta, lp.single_apply]
    · simp [delta, lp.single_apply, hu, Pi.single_apply]
  have h2 : inner ℂ (Qop f) ((f 1) • delta (1 : G r₀ s₀)) = 0 := by
    rw [inner_smul_right]
    simp [delta, lp.inner_single_right, Qop_apply]
  have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Qop f) _ h2
  rw [← h1] at h3
  by_contra hcon
  have hcon := not_le.mp hcon
  nlinarith [norm_nonneg (Qop f), norm_nonneg f, mul_self_nonneg ‖(f 1) • delta (1 : G r₀ s₀)‖]

def Qt : Vec L →L[ℂ] Vec L := AccessibleMaps.tensorOp (1 : Matrix (Fin L.Dm) (Fin L.Dm) ℂ) (Qop (r₀ := r₀) (s₀ := s₀))

lemma Qt_apply (z : Vec L) (x : Fin L.Dm) : (Qt L z) x = Qop (z x) := by
  simp [Qt, tensorOp_apply, Matrix.one_apply]

lemma Qt_norm : ‖Qt L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  have h1 : ‖Qt L z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Qt_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (Qop_norm _) 2
  exact le_of_sq_le_sq h1 (norm_nonneg _)

theorem Omg_succ (t n : ℕ) (φ : List (Lo r₀ s₀) → ℂ) :
    Omg L t (n + 1) φ = ∑ a : Lo r₀ s₀, L.B t a * Omg L (t + 1) n (fun w => φ (a :: w)) := rfl

def YQ : ℕ → ℕ → (Vec L →L[ℂ] Vec L)
  | t, 0 => Xop L t
  | t, s + 1 => Xop L t * Qt L * YQ (t + 1) s

theorem YQ_norm (ρ : ℝ) (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) : ∀ s t, ‖YQ L t s‖ ≤ ρ ^ (s + 1) := by
  intro s
  induction s with
  | zero => intro t; simpa [YQ] using hρ t
  | succ s ih =>
    intro t
    have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
    have : YQ L t (s + 1) = ((Xop L t).comp (Qt L)).comp (YQ L (t + 1) s) := rfl
    rw [this, pow_succ' ρ (s + 1)]
    have hc1 : ‖(Xop L t).comp (Qt L)‖ ≤ ‖Xop L t‖ * ‖Qt L‖ :=
      ContinuousLinearMap.opNorm_comp_le (Xop L t) (Qt L)
    have hc2 : ‖((Xop L t).comp (Qt L)).comp (YQ L (t + 1) s)‖ ≤
        ‖(Xop L t).comp (Qt L)‖ * ‖YQ L (t + 1) s‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h1 : ‖(Xop L t).comp (Qt L)‖ ≤ ρ := by
      refine hc1.trans ?_
      calc ‖Xop L t‖ * ‖Qt L‖ ≤ ρ * 1 :=
            mul_le_mul (hρ t) (Qt_norm L) (norm_nonneg _) h0
        _ = ρ := mul_one _
    exact hc2.trans (mul_le_mul h1 (ih (t + 1)) (norm_nonneg _) h0)

lemma NR_cons (a : Lo r₀ s₀) (w : List (Lo r₀ s₀)) (hw : w ≠ []) :
    NR (a :: w) ↔ iprodL w ≠ 1 ∧ NR w := by
  have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
  constructor
  · intro h
    refine ⟨?_, fun l hl1 hl2 => ?_⟩
    · have := h 1 le_rfl (by simp; omega)
      simpa using this
    · have := h (l + 1) (by omega) (by simp; omega)
      simpa using this
  · rintro ⟨h1, h2⟩ l hl1 hl2
    by_cases hl : l = 1
    · subst hl; simpa using h1
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      have := h2 l' (by omega) (by simp at hl2; omega)
      simpa using this

theorem YQ_entry : ∀ (s t : ℕ) (u : G r₀ s₀) (x y : Fin L.Dm),
    (YQ L t s (ev L y)) x u =
      Omg L t (s + 1) (fun w => if iprodL w = u ∧ NR w then 1 else 0) x y
  | 0, t, u, x, y => by
    have : YQ L t 0 = Xop L t := rfl
    rw [this, X_apply]
    simp only [Omg, Matrix.sum_apply, Matrix.mul_apply, ev_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : iprodL [a] = genO a := by simp [iprodL]
    have h2 : ((if iprodL [a] = u ∧ NR [a] then (1 : ℂ) else 0) • (1 : Mt L)) = 
        (if genO a = u then (1 : ℂ) else 0) • (1 : Mt L) := by
      have : NR [a] := fun l hl1 hl2 => by simp at hl2; omega
      simp [h1, this]
    rw [h2]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hg : genO a = u
    · subst hg; simp [g_inv_mul_cancel]
    · have : (genO a)⁻¹ * u ≠ 1 := fun h => hg (g_inv_mul_eq_one.mp h)
      simp [hg, this]
  | s + 1, t, u, x, y => by
    have : YQ L t (s + 1) = ((Xop L t).comp (Qt L)).comp (YQ L (t + 1) s) := rfl
    rw [this]
    simp only [ContinuousLinearMap.comp_apply]
    rw [X_apply]
    simp only [Qt_apply, Qop_apply, YQ_entry s (t + 1)]
    rw [Omg_succ]
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x' _ => ?_
    congr 1
    by_cases hv : (genO a)⁻¹ * u = 1
    · rw [if_pos hv]
      have : Omg L (t + 1) (s + 1) (fun w => if iprodL (a :: w) = u ∧ NR (a :: w) then (1 : ℂ) else 0)
          = 0 := by
        rw [← Omg_zero L (s + 1) (t + 1)]
        apply Omg_congr
        intro w hw
        have hne : w ≠ [] := by rintro rfl; simp at hw
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rw [NR_cons a w hne] at h2
        rw [iprodL_cons] at h1
        apply h2.1
        have : iprodL w = (genO a)⁻¹ * u := g_mul_eq_iff.mp h1
        rw [this, hv]
      rw [this]; simp
    · rw [if_neg hv]
      have : Omg L (t + 1) (s + 1) (fun w => if iprodL (a :: w) = u ∧ NR (a :: w) then (1 : ℂ) else 0)
          = Omg L (t + 1) (s + 1) (fun w => if iprodL w = (genO a)⁻¹ * u ∧ NR w then 1 else 0) := by
        apply Omg_congr
        intro w hw
        have hne : w ≠ [] := by rintro rfl; simp at hw
        rw [NR_cons a w hne, iprodL_cons]
        by_cases hh : iprodL w = (genO a)⁻¹ * u
        · have : genO a * iprodL w = u := g_mul_eq_iff.mpr hh
          simp [hh, hv, g_mul_inv_cancel_left]
        · have : ¬ genO a * iprodL w = u := fun h => hh (g_mul_eq_iff.mp h)
          simp [hh, this]
      rw [this]

theorem Gam_entry_le (ρ : ℝ) (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (t s : ℕ) (x y : Fin L.Dm) :
    ‖Gam L t s x y‖ ≤ ρ ^ s := by
  cases s with
  | zero =>
    simp only [Gam, Omg, γ, if_true, pow_zero]
    by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]
  | succ s =>
    have h : Gam L t (s + 1) = (-1 : ℂ) • Omg L t (s + 1) (fun w => if Rc w then 1 else 0) := by
      unfold Gam
      rw [← Omg_smul]
      apply Omg_congr
      intro w _
      by_cases hr : Rc w <;> simp [γ, hr]
    rw [h, Matrix.smul_apply, smul_eq_mul]
    have h2 : Omg L t (s + 1) (fun w => if Rc w then (1 : ℂ) else 0) x y =
        (YQ L t s (ev L y)) x 1 := by
      rw [YQ_entry]
      have : Omg L t (s + 1) (fun w => if Rc w then (1 : ℂ) else 0) =
          Omg L t (s + 1) (fun w => if iprodL w = 1 ∧ NR w then 1 else 0) := by
        apply Omg_congr
        intro w _
        simp only [Rc]
        congr
      rw [this]
    rw [h2, neg_one_mul, norm_neg]
    refine (entry_le L _ x 1).trans ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ev_norm, mul_one]
    exact YQ_norm L ρ hρ s t

end BordenaveCollins.PartP2

end
end

section
/-!
# Part P2, module 4: real convolution kernels, Cauchy–Schwarz pairings, Frobenius norms
-/

open Finset
open scoped Classical

noncomputable section

namespace BordenaveCollins.PartP2

variable {r₀ s₀ : ℕ}

variable (L : Lin r₀ s₀)

/-! ### Real kernels -/

abbrev RK := ℕ → ℕ → ℝ

def RNN (k : RK) : Prop := ∀ t n, 0 ≤ k t n

def RLE (k k' : RK) : Prop := ∀ t n, k t n ≤ k' t n

theorem cv_nonneg {A B : RK} (hA : RNN A) (hB : RNN B) : RNN (cv A B) := fun t n =>
  Finset.sum_nonneg fun a _ => mul_nonneg (hA _ _) (hB _ _)

theorem cv_mono {A A' B B' : RK} (hA : RNN A) (hB : RNN B) (hAA : RLE A A') (hBB : RLE B B') :
    RLE (cv A B) (cv A' B') := fun t n =>
  Finset.sum_le_sum fun a _ =>
    mul_le_mul (hAA _ _) (hBB _ _) (hB _ _) ((hA _ _).trans (hAA _ _))

theorem cv_sum_right {ι : Type*} (S : Finset ι) (A : RK) (X : ι → RK) (t n : ℕ) :
    ∑ i ∈ S, cv A (X i) t n = cv A (fun t n => ∑ i ∈ S, X i t n) t n := by
  simp only [cv, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cv_sum_left {ι : Type*} (S : Finset ι) (A : ι → RK) (X : RK) (t n : ℕ) :
    ∑ i ∈ S, cv (A i) X t n = cv (fun t n => ∑ i ∈ S, A i t n) X t n := by
  simp only [cv, Finset.sum_mul]
  rw [Finset.sum_comm]

def chainL {α : Type*} [NonUnitalNonAssocSemiring α] :
    List (ℕ → ℕ → α) → (ℕ → ℕ → α) → (ℕ → ℕ → α)
  | [], q => q
  | m :: ms, q => cv m (chainL ms q)

theorem chainL_append {α : Type*} [NonUnitalNonAssocSemiring α] (l1 l2 : List (ℕ → ℕ → α))
    (q : ℕ → ℕ → α) : chainL (l1 ++ l2) q = chainL l1 (chainL l2 q) := by
  induction l1 with
  | nil => rfl
  | cons m l1 ih => simp only [List.cons_append, chainL, ih]

theorem chainR_eq_chainL {α : Type*} [NonUnitalNonAssocSemiring α] (ms : List (ℕ → ℕ → α)) :
    ∀ (k q : ℕ → ℕ → α), chainR k (ms ++ [q]) = cv k (chainL ms q) := by
  induction ms with
  | nil => intro k q; rfl
  | cons m ms ih =>
    intro k q
    simp only [List.cons_append, chainR, chainL, ih]

theorem chainL_nonneg : ∀ (ms : List RK) (q : RK), (∀ m ∈ ms, RNN m) → RNN q → RNN (chainL ms q)
  | [], q, _, hq => hq
  | m :: ms, q, hms, hq =>
    cv_nonneg (hms m (by simp)) (chainL_nonneg ms q (fun m' h => hms m' (by simp [h])) hq)

theorem chainL_mono : ∀ (ms ms' : List RK) (q q' : RK), List.Forall₂ (fun a b => RNN a ∧ RLE a b) ms ms' →
    RNN q → RLE q q' → RNN (chainL ms q) ∧ RLE (chainL ms q) (chainL ms' q')
  | [], [], q, q', _, hq, hqq => ⟨hq, hqq⟩
  | [], _ :: _, q, q', h, hq, hqq => by cases h
  | _ :: _, [], q, q', h, hq, hqq => by cases h
  | m :: ms, m' :: ms', q, q', h, hq, hqq => by
    obtain ⟨⟨hm, hmm⟩, h'⟩ := List.forall₂_cons.mp h
    obtain ⟨h1, h2⟩ := chainL_mono ms ms' q q' h' hq hqq
    exact ⟨cv_nonneg hm h1, cv_mono hm h1 hmm h2⟩

def Bd (c : ℝ) (i : ℕ) (ρ : ℝ) : RK := fun _ n => c * ((n : ℝ) + 1) ^ i * ρ ^ n

theorem cv_Bd {ρ : ℝ} (hρ : 0 ≤ ρ) {A B : RK} (hA : RNN A) (hB : RNN B) {a b : ℝ} {i j : ℕ}
    (hAB : RLE A (Bd a i ρ)) (hBB : RLE B (Bd b j ρ)) :
    RLE (cv A B) (Bd (a * b) (i + j + 1) ρ) := by
  intro t n
  have ha : 0 ≤ a := by
    have := (hA t 0).trans (hAB t 0)
    simpa [Bd] using this
  have hb : 0 ≤ b := by
    have := (hB t 0).trans (hBB t 0)
    simpa [Bd] using this
  simp only [cv, Bd]
  calc ∑ a' ∈ Finset.range (n + 1), A t a' * B (t + a') (n - a')
      ≤ ∑ a' ∈ Finset.range (n + 1), (a * ((n : ℝ) + 1) ^ i * (b * ((n : ℝ) + 1) ^ j) * ρ ^ n) := by
        refine Finset.sum_le_sum fun a' ha' => ?_
        have hle : a' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
        have h1 := hAB t a'
        have h2 := hBB (t + a') (n - a')
        simp only [Bd] at h1 h2
        have h3 : A t a' * B (t + a') (n - a') ≤
            (a * ((a' : ℝ) + 1) ^ i * ρ ^ a') * (b * (((n - a' : ℕ) : ℝ) + 1) ^ j * ρ ^ (n - a')) :=
          mul_le_mul h1 h2 (hB _ _) (by positivity)
        refine h3.trans ?_
        have e1 : ((a' : ℝ) + 1) ^ i ≤ ((n : ℝ) + 1) ^ i :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hle) i
        have e2 : (((n - a' : ℕ) : ℝ) + 1) ^ j ≤ ((n : ℝ) + 1) ^ j :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le n a')) j
        have e3 : ρ ^ a' * ρ ^ (n - a') = ρ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hle]
        calc (a * ((a' : ℝ) + 1) ^ i * ρ ^ a') * (b * (((n - a' : ℕ) : ℝ) + 1) ^ j * ρ ^ (n - a'))
            = (a * ((a' : ℝ) + 1) ^ i) * (b * (((n - a' : ℕ) : ℝ) + 1) ^ j) *
                (ρ ^ a' * ρ ^ (n - a')) := by ring
          _ ≤ (a * ((n : ℝ) + 1) ^ i) * (b * ((n : ℝ) + 1) ^ j) * ρ ^ n := by
              rw [e3]
              gcongr
      _ = (a * b) * ((n : ℝ) + 1) ^ (i + j + 1) * ρ ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem chainL_Bd {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℝ} (hc : 0 ≤ c) : ∀ (ms : List RK) (q : RK),
    (∀ m ∈ ms, RNN m ∧ RLE m (Bd c 0 ρ)) → RNN q → RLE q (Bd c 0 ρ) →
    RLE (chainL ms q) (Bd (c ^ (ms.length + 1)) ms.length ρ)
  | [], q, _, _, hq => by
    intro t n
    have := hq t n
    simp only [chainL, List.length_nil, Bd] at this ⊢
    simpa using this
  | m :: ms, q, hms, hq0, hq => by
    have ih := chainL_Bd hρ hc ms q (fun m' h => hms m' (by simp [h])) hq0 hq
    have hnn := chainL_nonneg ms q (fun m' h => (hms m' (by simp [h])).1) hq0
    have := cv_Bd hρ (hms m (by simp)).1 hnn (hms m (by simp)).2 ih
    intro t n
    have h := this t n
    show cv m (chainL ms q) t n ≤ _
    refine h.trans (le_of_eq ?_)
    simp only [Bd, List.length_cons, zero_add]
    rw [pow_succ' c (ms.length + 1)]

theorem cvR_sum {ι : Type*} (S : Finset ι) (A : RK) (X : ι → RK) :
    (fun t n => ∑ i ∈ S, cv A (X i) t n) = cv A (fun t n => ∑ i ∈ S, X i t n) :=
  funext fun t => funext fun n => cv_sum_right S A X t n

theorem cvL_sum {ι : Type*} (S : Finset ι) (A : ι → RK) (X : RK) :
    (fun t n => ∑ i ∈ S, cv (A i) X t n) = cv (fun t n => ∑ i ∈ S, A i t n) X :=
  funext fun t => funext fun n => cv_sum_left S A X t n

theorem collapse_aux {ι : Type*} (S : Finset ι) (p q : ι → RK) (e1 e2 : RK)
    (hpair : ∀ t1 t2 a c, ∑ i ∈ S, p i t1 a * q i t2 c ≤ e1 t1 a * e2 t2 c)
    (hp : ∀ i, RNN (p i)) :
    ∀ (ms : List RK), (∀ m ∈ ms, RNN m) → ∀ tp a t' n',
      ∑ i ∈ S, p i tp a * chainL ms (q i) t' n' ≤ e1 tp a * chainL ms e2 t' n'
  | [], _, tp, a, t', n' => hpair tp t' a n'
  | m :: ms, hms, tp, a, t', n' => by
    have ih := collapse_aux S p q e1 e2 hpair hp ms (fun m' h => hms m' (by simp [h]))
    have hm := hms m (by simp)
    show ∑ i ∈ S, p i tp a * cv m (chainL ms (q i)) t' n' ≤ e1 tp a * cv m (chainL ms e2) t' n'
    simp only [cv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    calc ∑ i ∈ S, p i tp a * (m t' b * chainL ms (q i) (t' + b) (n' - b))
        = m t' b * ∑ i ∈ S, p i tp a * chainL ms (q i) (t' + b) (n' - b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ m t' b * (e1 tp a * chainL ms e2 (t' + b) (n' - b)) :=
          mul_le_mul_of_nonneg_left (ih tp a _ _) (hm _ _)
      _ = e1 tp a * (m t' b * chainL ms e2 (t' + b) (n' - b)) := by ring

theorem collapse {ι : Type*} (S : Finset ι) (p q : ι → RK) (e1 e2 : RK)
    (hpair : ∀ t1 t2 a c, ∑ i ∈ S, p i t1 a * q i t2 c ≤ e1 t1 a * e2 t2 c)
    (hp : ∀ i, RNN (p i)) (ms : List RK) (hms : ∀ m ∈ ms, RNN m) (t n : ℕ) :
    ∑ i ∈ S, cv (p i) (chainL ms (q i)) t n ≤ cv e1 (chainL ms e2) t n := by
  simp only [cv]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ => collapse_aux S p q e1 e2 hpair hp ms hms t a _ _

theorem ctx_sum_le {ι : Type*} (S : Finset ι) (A B R Xe : RK) (X : ι → RK)
    (hA : RNN A) (hB : RNN B) (hR : RNN R) (hX : ∀ i, RNN (X i)) (hXe : RNN Xe)
    (hle : ∀ t n, ∑ i ∈ S, X i t n ≤ Xe t n) (t n : ℕ) :
    ∑ i ∈ S, cv A (cv B (cv (X i) R)) t n ≤ cv A (cv B (cv Xe R)) t n := by
  have hS : RNN (fun t n => ∑ i ∈ S, X i t n) := fun t n => Finset.sum_nonneg fun i _ => hX i t n
  have e : (fun t n => ∑ i ∈ S, cv A (cv B (cv (X i) R)) t n) =
      cv A (cv B (cv (fun t n => ∑ i ∈ S, X i t n) R)) := by
    rw [cvR_sum S A (fun i => cv B (cv (X i) R)), cvR_sum S B (fun i => cv (X i) R),
      cvL_sum S X R]
  have h1 : RLE (cv (fun t n => ∑ i ∈ S, X i t n) R) (cv Xe R) :=
    cv_mono hS hR hle (fun _ _ => le_rfl)
  have h2 : RLE (cv B (cv (fun t n => ∑ i ∈ S, X i t n) R)) (cv B (cv Xe R)) :=
    cv_mono hB (cv_nonneg hS hR) (fun _ _ => le_rfl) h1
  have h3 := cv_mono hA (cv_nonneg hB (cv_nonneg hS hR)) (fun _ _ => le_rfl) h2
  exact le_of_eq_of_le (congrFun (congrFun e t) n) (h3 t n)

theorem Bd_congr {c c' : ℝ} {i i' : ℕ} (ρ : ℝ) (h1 : c = c') (h2 : i = i') : Bd c i ρ = Bd c' i' ρ := by
  subst h1 h2; rfl

theorem two_pair {ι κ : Type*} (Sg : Finset ι) (Sw : Finset κ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (Fg Fg' : ι → RK) (Fw : κ → RK) (Γ e1 e2 e1' e2' : RK) (post : List RK)
    (hFg : ∀ g, RNN (Fg g)) (hFw : ∀ w, RNN (Fw w))
    (hΓ : RNN Γ ∧ RLE Γ (Bd c 0 ρ)) (hpost : ∀ m ∈ post, RNN m ∧ RLE m (Bd c 0 ρ))
    (he1 : RNN e1 ∧ RLE e1 (Bd c 0 ρ)) (he2 : RNN e2 ∧ RLE e2 (Bd c 0 ρ))
    (he1' : RNN e1' ∧ RLE e1' (Bd c 0 ρ)) (he2' : RNN e2' ∧ RLE e2' (Bd c 0 ρ))
    (pg : ∀ t1 t2 a n, ∑ g ∈ Sg, Fg g t1 a * Fg' g t2 n ≤ e1 t1 a * e2 t2 n)
    (pw : ∀ t1 t2 a n, ∑ w ∈ Sw, Fw w t1 a * Fw w t2 n ≤ e1' t1 a * e2' t2 n) (t n : ℕ) :
    ∑ g ∈ Sg, ∑ w ∈ Sw, cv (Fg g) (chainL ([Γ, Fw w, Γ, Fw w] ++ post) (Fg' g)) t n ≤
      Bd (c ^ (post.length + 6)) (post.length + 5) ρ t n := by
  rw [Finset.sum_comm]
  have hms : ∀ w, ∀ m ∈ [Γ, Fw w, Γ, Fw w] ++ post, RNN m := by
    intro w m hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | rfl | rfl | h
    · exact hΓ.1
    · exact hFw w
    · exact hΓ.1
    · exact hFw w
    · exact (hpost m h).1
  set R := chainL post e2 with hR
  have hRnn : RNN R := chainL_nonneg post e2 (fun m h => (hpost m h).1) he2.1
  have s2 : ∀ w ∈ Sw, ∑ g ∈ Sg, cv (Fg g) (chainL ([Γ, Fw w, Γ, Fw w] ++ post) (Fg' g)) t n ≤
      cv e1 (cv Γ (cv (cv (Fw w) (cv Γ (Fw w))) R)) t n := by
    intro w _
    have := collapse Sg Fg Fg' e1 e2 pg hFg ([Γ, Fw w, Γ, Fw w] ++ post) (hms w) t n
    refine this.trans (le_of_eq ?_)
    rw [chainL_append]
    simp only [chainL, cv_assoc]
    all_goals rfl
  refine (Finset.sum_le_sum s2).trans ?_
  have hX : ∀ w, RNN (cv (Fw w) (cv Γ (Fw w))) := fun w =>
    cv_nonneg (hFw w) (cv_nonneg hΓ.1 (hFw w))
  have hXe : RNN (cv e1' (cv Γ e2')) := cv_nonneg he1'.1 (cv_nonneg hΓ.1 he2'.1)
  have hle : ∀ t n, ∑ w ∈ Sw, cv (Fw w) (cv Γ (Fw w)) t n ≤ cv e1' (cv Γ e2') t n := fun t n =>
    collapse Sw Fw Fw e1' e2' pw hFw [Γ] (by simpa using hΓ.1) t n
  refine (ctx_sum_le Sw e1 Γ R (cv e1' (cv Γ e2')) (fun w => cv (Fw w) (cv Γ (Fw w))) he1.1 hΓ.1
    hRnn hX hXe hle t n).trans ?_
  have e : cv e1 (cv Γ (cv (cv e1' (cv Γ e2')) R)) =
      cv e1 (chainL ([Γ, e1', Γ, e2'] ++ post) e2) := by
    rw [chainL_append]
    simp only [chainL, cv_assoc]
    all_goals rfl
  rw [e]
  have h1 : ∀ m ∈ [Γ, e1', Γ, e2'] ++ post, RNN m ∧ RLE m (Bd c 0 ρ) := by
    intro m hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | rfl | rfl | h
    · exact hΓ
    · exact he1'
    · exact hΓ
    · exact he2'
    · exact hpost m h
  have h2 := chainL_Bd hρ hc ([Γ, e1', Γ, e2'] ++ post) e2 h1 he2.1 he2.2
  have h3 := cv_Bd hρ he1.1 (chainL_nonneg _ e2 (fun m hm => (h1 m hm).1) he2.1) he1.2 h2
  have h4 := h3 t n
  rw [Bd_congr ρ (show c * c ^ (([Γ, e1', Γ, e2'] ++ post).length + 1) = c ^ (post.length + 6) by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring)
    (show 0 + ([Γ, e1', Γ, e2'] ++ post).length + 1 = post.length + 5 by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at h4
  exact h4

theorem one_pair {κ : Type*} (Sw : Finset κ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (Fw : κ → RK) (Γ e1' e2' q : RK) (post : List RK)
    (hFw : ∀ w, RNN (Fw w))
    (hΓ : RNN Γ ∧ RLE Γ (Bd c 0 ρ)) (hpost : ∀ m ∈ post, RNN m ∧ RLE m (Bd c 0 ρ))
    (hq : RNN q ∧ RLE q (Bd c 0 ρ))
    (he1' : RNN e1' ∧ RLE e1' (Bd c 0 ρ)) (he2' : RNN e2' ∧ RLE e2' (Bd c 0 ρ))
    (pw : ∀ t1 t2 a n, ∑ w ∈ Sw, Fw w t1 a * Fw w t2 n ≤ e1' t1 a * e2' t2 n) (t n : ℕ) :
    ∑ w ∈ Sw, cv (Fw w) (chainL ([Γ, Fw w] ++ post) q) t n ≤
      Bd (c ^ (post.length + 4)) (post.length + 3) ρ t n := by
  set R := chainL post q with hR
  have hRnn : RNN R := chainL_nonneg post q (fun m h => (hpost m h).1) hq.1
  have hX : ∀ w, RNN (cv (Fw w) (cv Γ (Fw w))) := fun w =>
    cv_nonneg (hFw w) (cv_nonneg hΓ.1 (hFw w))
  have hS : RNN (fun t n => ∑ w ∈ Sw, cv (Fw w) (cv Γ (Fw w)) t n) := fun t n =>
    Finset.sum_nonneg fun w _ => hX w t n
  have hle : ∀ t n, ∑ w ∈ Sw, cv (Fw w) (cv Γ (Fw w)) t n ≤ cv e1' (cv Γ e2') t n := fun t n =>
    collapse Sw Fw Fw e1' e2' pw hFw [Γ] (by simpa using hΓ.1) t n
  have e0 : ∀ w, cv (Fw w) (chainL ([Γ, Fw w] ++ post) q) = cv (cv (Fw w) (cv Γ (Fw w))) R := by
    intro w
    rw [chainL_append]
    simp only [chainL, cv_assoc]
    all_goals rfl
  simp_rw [e0]
  have e1 := congrFun (congrFun (cvL_sum Sw (fun w => cv (Fw w) (cv Γ (Fw w))) R) t) n
  have h1 := cv_mono hS hRnn hle (fun _ _ => le_rfl) t n
  have e : cv (cv e1' (cv Γ e2')) R = cv e1' (chainL ([Γ, e2'] ++ post) q) := by
    rw [chainL_append]
    simp only [chainL, cv_assoc]
    all_goals rfl
  rw [e] at h1
  refine (le_of_eq_of_le e1 h1).trans ?_
  have hh1 : ∀ m ∈ [Γ, e2'] ++ post, RNN m ∧ RLE m (Bd c 0 ρ) := by
    intro m hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | h
    · exact hΓ
    · exact he2'
    · exact hpost m h
  have h2 := chainL_Bd hρ hc ([Γ, e2'] ++ post) q hh1 hq.1 hq.2
  have h3 := cv_Bd hρ he1'.1 (chainL_nonneg _ q (fun m hm => (hh1 m hm).1) hq.1) he1'.2 h2
  have h4 := h3 t n
  rw [Bd_congr ρ (show c * c ^ (([Γ, e2'] ++ post).length + 1) = c ^ (post.length + 4) by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring)
    (show 0 + ([Γ, e2'] ++ post).length + 1 = post.length + 3 by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at h4
  exact h4

theorem one_pair_D {κ : Type*} (Sw : Finset κ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (Fw : κ → RK) (Γ e1' e2' : RK)
    (hFw : ∀ w, RNN (Fw w))
    (hΓ : RNN Γ ∧ RLE Γ (Bd c 0 ρ))
    (he1' : RNN e1' ∧ RLE e1' (Bd c 0 ρ)) (he2' : RNN e2' ∧ RLE e2' (Bd c 0 ρ))
    (pw : ∀ t1 t2 a n, ∑ w ∈ Sw, Fw w t1 a * Fw w t2 n ≤ e1' t1 a * e2' t2 n) (t n : ℕ) :
    ∑ w ∈ Sw, cv (Fw w) (cv Γ (Fw w)) t n ≤ Bd (c ^ 3) 2 ρ t n := by
  have hle := collapse Sw Fw Fw e1' e2' pw hFw [Γ] (by simpa using hΓ.1) t n
  refine hle.trans ?_
  have h1 : ∀ m ∈ [Γ], RNN m ∧ RLE m (Bd c 0 ρ) := by
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm; exact hΓ
  have h2 := chainL_Bd hρ hc [Γ] e2' h1 he2'.1 he2'.2
  have h3 := cv_Bd hρ he1'.1 (chainL_nonneg _ e2' (fun m hm => (h1 m hm).1) he2'.1) he1'.2 h2
  have h4 := h3 t n
  rw [Bd_congr ρ (show c * c ^ (([Γ] : List RK).length + 1) = c ^ 3 by
      simp only [List.length_cons, List.length_nil]; ring)
    (show 0 + ([Γ] : List RK).length + 1 = 2 by simp)] at h4
  exact h4

/-! ### Frobenius norms and the pair bounds -/

section Fro

open scoped Matrix.Norms.Frobenius

lemma fro_sq (A : Mt L) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.rpow_two]
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma fro_entry_le (A : Mt L) (i j : Fin L.Dm) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [fro_sq]
    calc ‖A i j‖ ^ 2 ≤ ∑ j', ‖A i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma fro_le_of_entries (A : Mt L) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ L.Dm * M := by
  have h2 : ‖A‖ ^ 2 ≤ ((L.Dm : ℝ) * M) ^ 2 := by
    rw [fro_sq]
    calc ∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ ∑ _i : Fin L.Dm, ∑ _j : Fin L.Dm, M ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = ((L.Dm : ℝ) * M) ^ 2 := by simp; ring
  exact le_of_sq_le_sq h2 (by positivity)

lemma fro_trace (A : Mt L) : ‖A.trace‖ ≤ L.Dm * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖A.diag i‖ ≤ ∑ _i : Fin L.Dm, ‖A‖ :=
        Finset.sum_le_sum fun i _ => fro_entry_le L A i i
    _ = L.Dm * ‖A‖ := by simp

lemma fro_cv (F G : ℕ → ℕ → Mt L) (t n : ℕ) :
    ‖cv F G t n‖ ≤ cv (fun t n => ‖F t n‖) (fun t n => ‖G t n‖) t n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact norm_mul_le _ _

lemma fro_chainL : ∀ (ms : List (ℕ → ℕ → Mt L)) (q : ℕ → ℕ → Mt L) (t n : ℕ),
    ‖chainL ms q t n‖ ≤ chainL (ms.map fun m => fun t n => ‖m t n‖) (fun t n => ‖q t n‖) t n
  | [], q, t, n => le_rfl
  | m :: ms, q, t, n => by
    refine (fro_cv L _ _ t n).trans ?_
    refine cv_mono (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl) ?_ t n
    intro t n
    exact fro_chainL ms q t n

variable {L}

/-- real kernel of Frobenius norms -/
def NF (L : Lin r₀ s₀) (u : G r₀ s₀) : RK := fun t n => ‖Fr L t n u‖

def NG (L : Lin r₀ s₀) : RK := fun t n => ‖Gam L t n‖

theorem fro_Fr {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (t n : ℕ) (u : G r₀ s₀) :
    ‖Fr L t n u‖ ≤ L.Dm * ρ ^ n :=
  fro_le_of_entries L _ _ (pow_nonneg ((norm_nonneg _).trans (hρ 0)) n)
    (fun x y => Fr_entry_le L ρ hρ t n u x y)

theorem fro_Gam {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (t n : ℕ) :
    ‖Gam L t n‖ ≤ L.Dm * ρ ^ n :=
  fro_le_of_entries L _ _ (pow_nonneg ((norm_nonneg _).trans (hρ 0)) n)
    (fun x y => Gam_entry_le L ρ hρ t n x y)

theorem fro_Fr_bessel {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (t n : ℕ) (S : Finset (G r₀ s₀)) :
    ∑ u ∈ S, ‖Fr L t n u‖ ^ 2 ≤ L.Dm * ρ ^ (2 * n) := by
  have h1 : ∀ u, ‖Fr L t n u‖ ^ 2 = ∑ x, ∑ y, ‖Fr L t n u x y‖ ^ 2 := fun u => fro_sq L _
  simp_rw [h1]
  calc ∑ u ∈ S, ∑ x, ∑ y, ‖Fr L t n u x y‖ ^ 2
      = ∑ x, ∑ u ∈ S, ∑ y, ‖Fr L t n u x y‖ ^ 2 := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ u ∈ S, ‖Fr L t n u x y‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ u ∈ S, ‖Fr L t n u x y‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _y : Fin L.Dm, ρ ^ (2 * n) := Finset.sum_le_sum fun y _ => by
        exact Fr_bessel L ρ hρ t n S y
    _ = L.Dm * ρ ^ (2 * n) := by simp

theorem cs_pair {ι : Type*} (S : Finset ι) (f g : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i ∈ S, f i ^ 2 ≤ A ^ 2) (hg : ∑ i ∈ S, g i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ S, f i * g i ≤ A * B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S f g
  have h2 : (∑ i ∈ S, f i * g i) ^ 2 ≤ (A * B) ^ 2 := by
    refine h.trans ?_
    rw [mul_pow]
    exact mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  exact le_of_sq_le_sq h2 (mul_nonneg hA hB)

theorem pair_Fr {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (S : Finset (G r₀ s₀))
    (t1 t2 a c : ℕ) :
    ∑ u ∈ S, ‖Fr L t1 a u‖ * ‖Fr L t2 c u‖ ≤ (L.Dm * ρ ^ a) * ρ ^ c := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hD : (0 : ℝ) ≤ L.Dm := Nat.cast_nonneg _
  have := cs_pair S (fun u => ‖Fr L t1 a u‖) (fun u => ‖Fr L t2 c u‖)
    (A := Real.sqrt L.Dm * ρ ^ a) (B := Real.sqrt L.Dm * ρ ^ c) (by positivity) (by positivity)
    (by
      refine (fro_Fr_bessel hρ t1 a S).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hD, ← pow_mul, mul_comm a 2])
    (by
      refine (fro_Fr_bessel hρ t2 c S).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hD, ← pow_mul, mul_comm c 2])
  refine this.trans (le_of_eq ?_)
  have : Real.sqrt L.Dm * Real.sqrt L.Dm = L.Dm := Real.mul_self_sqrt hD
  calc Real.sqrt L.Dm * ρ ^ a * (Real.sqrt L.Dm * ρ ^ c)
      = (Real.sqrt L.Dm * Real.sqrt L.Dm) * ρ ^ a * ρ ^ c := by ring
    _ = (L.Dm * ρ ^ a) * ρ ^ c := by rw [this]

theorem pair_Fr_inv {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (S : Finset (G r₀ s₀))
    (t1 t2 a c : ℕ) :
    ∑ u ∈ S, ‖Fr L t1 a u‖ * ‖Fr L t2 c u⁻¹‖ ≤ (L.Dm * ρ ^ a) * ρ ^ c := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hD : (0 : ℝ) ≤ L.Dm := Nat.cast_nonneg _
  have himg : ∑ u ∈ S, ‖Fr L t2 c u⁻¹‖ ^ 2 = ∑ u ∈ S.image (fun u => u⁻¹), ‖Fr L t2 c u‖ ^ 2 := by
    rw [Finset.sum_image]
    intro x _ y _ h
    exact g_inv_inj h
  have := cs_pair S (fun u => ‖Fr L t1 a u‖) (fun u => ‖Fr L t2 c u⁻¹‖)
    (A := Real.sqrt L.Dm * ρ ^ a) (B := Real.sqrt L.Dm * ρ ^ c) (by positivity) (by positivity)
    (by
      refine (fro_Fr_bessel hρ t1 a S).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hD, ← pow_mul, mul_comm a 2])
    (by
      rw [himg]
      refine (fro_Fr_bessel hρ t2 c _).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hD, ← pow_mul, mul_comm c 2])
  refine this.trans (le_of_eq ?_)
  have : Real.sqrt L.Dm * Real.sqrt L.Dm = L.Dm := Real.mul_self_sqrt hD
  calc Real.sqrt L.Dm * ρ ^ a * (Real.sqrt L.Dm * ρ ^ c)
      = (Real.sqrt L.Dm * Real.sqrt L.Dm) * ρ ^ a * ρ ^ c := by ring
    _ = (L.Dm * ρ ^ a) * ρ ^ c := by rw [this]

end Fro

theorem forall2_refl_nn : ∀ (l : List RK), (∀ m ∈ l, RNN m) →
    List.Forall₂ (fun a b => RNN a ∧ RLE a b) l l
  | [], _ => List.Forall₂.nil
  | m :: l, h => List.Forall₂.cons ⟨h m (by simp), fun _ _ => le_rfl⟩
      (forall2_refl_nn l (fun m' hm' => h m' (by simp [hm'])))

theorem two_pair_w {ι κ : Type*} (Sg : Finset ι) (Sw : Finset κ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (Fg Fg' : ι → RK) (Fw : κ → RK) (Γ e1 e2 e1' e2' : RK) (post : κ → List RK) (postb : List RK)
    (hFg : ∀ g, RNN (Fg g)) (hFg' : ∀ g, RNN (Fg' g)) (hFw : ∀ w, RNN (Fw w))
    (hΓ : RNN Γ ∧ RLE Γ (Bd c 0 ρ))
    (hpw : ∀ w ∈ Sw, List.Forall₂ (fun a b => RNN a ∧ RLE a b) (post w) postb)
    (hpostb : ∀ m ∈ postb, RNN m ∧ RLE m (Bd c 0 ρ))
    (he1 : RNN e1 ∧ RLE e1 (Bd c 0 ρ)) (he2 : RNN e2 ∧ RLE e2 (Bd c 0 ρ))
    (he1' : RNN e1' ∧ RLE e1' (Bd c 0 ρ)) (he2' : RNN e2' ∧ RLE e2' (Bd c 0 ρ))
    (pg : ∀ t1 t2 a n, ∑ g ∈ Sg, Fg g t1 a * Fg' g t2 n ≤ e1 t1 a * e2 t2 n)
    (pw : ∀ t1 t2 a n, ∑ w ∈ Sw, Fw w t1 a * Fw w t2 n ≤ e1' t1 a * e2' t2 n) (t n : ℕ) :
    ∑ g ∈ Sg, ∑ w ∈ Sw, cv (Fg g) (chainL ([Γ, Fw w, Γ, Fw w] ++ post w) (Fg' g)) t n ≤
      Bd (c ^ (postb.length + 6)) (postb.length + 5) ρ t n := by
  refine le_trans (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun w hw => ?_)
    (two_pair Sg Sw hρ hc Fg Fg' Fw Γ e1 e2 e1' e2' postb hFg hFw hΓ hpostb he1 he2 he1' he2' pg pw
      t n)
  have hA : List.Forall₂ (fun a b => RNN a ∧ RLE a b) [Γ, Fw w, Γ, Fw w] [Γ, Fw w, Γ, Fw w] :=
    forall2_refl_nn _ (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hΓ.1
      · exact hFw w
      · exact hΓ.1
      · exact hFw w)
  have hF := List.rel_append hA (hpw w hw)
  obtain ⟨h1, h2⟩ := chainL_mono _ _ (Fg' g) (Fg' g) hF (hFg' g) (fun _ _ => le_rfl)
  exact cv_mono (hFg g) h1 (fun _ _ => le_rfl) h2 t n

theorem one_pair_w {κ : Type*} (Sw : Finset κ) {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (Fw : κ → RK) (Γ e1' e2' : RK) (q : κ → RK) (qb : RK) (post : List RK)
    (hFw : ∀ w, RNN (Fw w))
    (hΓ : RNN Γ ∧ RLE Γ (Bd c 0 ρ)) (hpost : ∀ m ∈ post, RNN m ∧ RLE m (Bd c 0 ρ))
    (hq : ∀ w ∈ Sw, RNN (q w) ∧ RLE (q w) qb) (hqb : RNN qb ∧ RLE qb (Bd c 0 ρ))
    (he1' : RNN e1' ∧ RLE e1' (Bd c 0 ρ)) (he2' : RNN e2' ∧ RLE e2' (Bd c 0 ρ))
    (pw : ∀ t1 t2 a n, ∑ w ∈ Sw, Fw w t1 a * Fw w t2 n ≤ e1' t1 a * e2' t2 n) (t n : ℕ) :
    ∑ w ∈ Sw, cv (Fw w) (chainL ([Γ, Fw w] ++ post) (q w)) t n ≤
      Bd (c ^ (post.length + 4)) (post.length + 3) ρ t n := by
  refine le_trans (Finset.sum_le_sum fun w hw => ?_)
    (one_pair Sw hρ hc Fw Γ e1' e2' qb post hFw hΓ hpost hqb he1' he2' pw t n)
  have hA : List.Forall₂ (fun a b => RNN a ∧ RLE a b) ([Γ, Fw w] ++ post) ([Γ, Fw w] ++ post) :=
    forall2_refl_nn _ (by
      intro m hm
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | rfl | h
      · exact hΓ.1
      · exact hFw w
      · exact (hpost m h).1)
  obtain ⟨h1, h2⟩ := chainL_mono _ _ (q w) qb hA (hq w hw).1 (hq w hw).2
  exact cv_mono (hFw w) h1 (fun _ _ => le_rfl) h2 t n

/-! ### Bridge to the sum over words -/

theorem Omg_eq_sum : ∀ (n t : ℕ) (φ : List (Lo r₀ s₀) → ℂ),
    Omg L t n φ = ∑ i : Fin n → Lo r₀ s₀, φ (List.ofFn i) •
      (List.ofFn fun j : Fin n => L.B (t + (j : ℕ)) (i j)).prod
  | 0, t, φ => by simp [Omg]
  | n + 1, t, φ => by
    rw [Omg_succ]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Lo r₀ s₀))
      (fun p => φ (List.ofFn (Fin.consEquiv (fun _ : Fin (n + 1) => Lo r₀ s₀) p)) •
        (List.ofFn fun j : Fin (n + 1) => L.B (t + (j : ℕ))
          ((Fin.consEquiv (fun _ : Fin (n + 1) => Lo r₀ s₀) p) j)).prod) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Omg_eq_sum n (t + 1) (fun w => φ (a :: w)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      Fin.val_succ, add_zero, List.prod_cons]
    rw [mul_smul_comm]
    simp only [show ∀ j : ℕ, t + 1 + j = t + (j + 1) from fun j => by omega]

end BordenaveCollins.PartP2

end
end

section
/-!
# Part P2, module 5: the shapes (conjugated powers, powers, conjugated involutions)
-/

open Finset
open scoped Classical

noncomputable section

namespace BordenaveCollins.PartP2

variable {r₀ s₀ : ℕ}

section Shapes

open scoped Matrix.Norms.Frobenius

variable {L : Lin r₀ s₀}

def postK (L : Lin r₀ s₀) (j : ℕ) (w : G r₀ s₀) : List RK :=
  (if j = 0 then [] else [NG L, NF L (w ^ j)]) ++ [NG L]

def TTA (L : Lin r₀ s₀) (j : ℕ) (g w : G r₀ s₀) : RK :=
  cv (NF L g) (chainL ([NG L, NF L w, NG L, NF L w] ++ postK L j w) (NF L g⁻¹))

theorem A_u (j : ℕ) (u : G r₀ s₀) (c0 cy : List (Lt r₀ s₀)) (h0 : c0 ≠ [])
    (h1 : cy ≠ [])
    (hform : nf u = c0 ++ (List.replicate (j + 2) cy).flatten ++ ibar c0)
    (t n : ℕ) :
    ‖Fr L t n u‖ ≤ TTA L j (wprod c0) (wprod cy) t n := by
  set Kb : List (List (Lt r₀ s₀)) :=
    if j = 0 then [] else [(List.replicate j cy).flatten] with hKb
  set Bs : List (List (Lt r₀ s₀)) := [cy, cy] ++ Kb ++ [ibar c0] with hBs
  have hflat : Bs.flatten = (List.replicate (j + 2) cy).flatten ++ ibar c0 := by
    by_cases hj : j = 0
    · subst hj; simp [hBs, hKb]
    · simp only [hBs, hKb, hj, if_false, List.cons_append, List.nil_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.replicate_succ, List.flatten_cons]
      simp
  have hne : ∀ B ∈ Bs, B ≠ [] := by
    intro B hB
    simp only [hBs, hKb] at hB
    by_cases hj : j = 0
    · simp only [hj, if_true, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl
      · exact h1
      · exact h1
      · intro h
        apply h0
        have := congrArg List.length h
        simpa [ibar_length] using this
    · simp only [hj, if_false, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.append_nil, List.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact h1
      · exact h1
      · intro h
        have := congrArg List.length h
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          List.length_nil] at this
        have hl : 0 < cy.length := List.length_pos_iff.mpr h1
        have : j * cy.length = 0 := this
        rcases Nat.mul_eq_zero.mp this with h | h
        · exact hj h
        · omega
      · intro h
        apply h0
        have := congrArg List.length h
        simpa [ibar_length] using this
  have hred : Red (c0 ++ Bs.flatten) := by
    rw [hflat, ← List.append_assoc, ← hform]; exact nf_red u
  have hu : wprod (c0 ++ Bs.flatten) = u := by
    rw [hflat, ← List.append_assoc, ← hform]; exact wprod_nf u
  have hchain := Fr_chain L c0 Bs hne hred
  rw [hu] at hchain
  have hbl : blockList L Bs =
      ([Gam L, FrK L (wprod cy), Gam L, FrK L (wprod cy)] ++
        ((if j = 0 then [] else [Gam L, FrK L (wprod (List.replicate j cy).flatten)]) ++
          [Gam L])) ++ [FrK L (wprod (ibar c0))] := by
    by_cases hj : j = 0 <;> simp [blockList, hBs, hKb, hj]
  rw [hbl, chainR_eq_chainL] at hchain
  have e1 : FrK L u t n = Fr L t n u := rfl
  rw [← e1, show FrK L u = _ from hchain]
  refine (fro_cv L _ _ t n).trans ?_
  have hmap : (([Gam L, FrK L (wprod cy), Gam L, FrK L (wprod cy)] ++
        ((if j = 0 then [] else [Gam L, FrK L (wprod (List.replicate j cy).flatten)]) ++
          [Gam L])).map fun m => fun t n => ‖m t n‖) =
      [NG L, NF L (wprod cy), NG L, NF L (wprod cy)] ++
        postK L j (wprod cy) := by
    by_cases hj : j = 0
    · simp only [postK, hj, if_true, List.map_append, List.map_cons, List.map_nil, List.append_nil,
        List.nil_append]
      rfl
    · simp only [postK, hj, if_false, List.map_append, List.map_cons, List.map_nil, wprod_replicate]
      rfl
  have hq : (fun t n => ‖FrK L (wprod (ibar c0)) t n‖) =
      NF L (wprod c0)⁻¹ := by
    funext t n
    simp [NF, FrK, wprod_ibar]
  refine cv_mono (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl) ?_ t n
  intro t n
  refine (fro_chainL L _ _ t n).trans (le_of_eq ?_)
  rw [hmap, hq]

lemma NG_bd {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) :
    RNN (NG L) ∧ RLE (NG L) (Bd (L.Dm : ℝ) 0 ρ) :=
  ⟨fun _ _ => norm_nonneg _, fun t n => by simpa [NG, Bd] using fro_Gam hρ t n⟩

lemma e1_bd {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    RNN (fun (_ a : ℕ) => (L.Dm : ℝ) * ρ ^ a) ∧
      RLE (fun (_ a : ℕ) => (L.Dm : ℝ) * ρ ^ a) (Bd (L.Dm : ℝ) 0 ρ) :=
  ⟨fun _ _ => by positivity, fun t n => by simp [Bd]⟩

lemma e2_bd {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hD1 : 1 ≤ L.Dm) :
    RNN (fun (_ c : ℕ) => ρ ^ c) ∧ RLE (fun (_ c : ℕ) => ρ ^ c) (Bd (L.Dm : ℝ) 0 ρ) := by
  refine ⟨fun _ _ => by positivity, fun t n => ?_⟩
  have : (1 : ℝ) ≤ L.Dm := by exact_mod_cast hD1
  simp only [Bd, pow_zero, mul_one]
  nlinarith [pow_nonneg hρ0 n]

lemma bd_final {c ρ : ℝ} (hc : 1 ≤ c) (hρ : 0 ≤ ρ) {r i : ℕ} (hr : r ≤ 9) (hi : i ≤ 8) (t m : ℕ) :
    Bd (c ^ r) i ρ t m ≤ c ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
  simp only [Bd]
  have h1 : c ^ r ≤ c ^ 9 := pow_le_pow_right₀ hc hr
  have h2 : ((m : ℝ) + 1) ^ i ≤ ((m : ℝ) + 1) ^ 8 :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) hi
  have h3 : 0 ≤ ρ ^ m := pow_nonneg hρ m
  have h4 : 0 ≤ c ^ r := by positivity
  have h5 : 0 ≤ ((m : ℝ) + 1) ^ i := by positivity
  calc c ^ r * ((m : ℝ) + 1) ^ i * ρ ^ m ≤ c ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
        gcongr

lemma postK_nn (j : ℕ) (w : G r₀ s₀) : ∀ m ∈ postK L j w, RNN m := by
  intro m hm
  by_cases hj : j = 0
  · simp only [postK, hj, if_true, List.nil_append, List.mem_singleton] at hm
    subst hm; exact fun _ _ => norm_nonneg _
  · simp only [postK, hj, if_false, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact fun _ _ => norm_nonneg _

theorem shapeA {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (j m : ℕ)
    (S : Finset (G r₀ s₀ × G r₀ s₀)) (h0 : ∀ p ∈ S, p.2 ≠ 1) (h1 : ∀ p ∈ S, p.1 ≠ 1)
    (hform : ∀ p ∈ S, nf (p.2 * p.1 ^ (j + 2) * p.2⁻¹) =
      nf p.2 ++ (List.replicate (j + 2) (nf p.1)).flatten ++ ibar (nf p.2)) :
    ∑ p ∈ S, ‖Fr L 1 m (p.2 * p.1 ^ (j + 2) * p.2⁻¹)‖ ≤
      (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hDr : (1 : ℝ) ≤ L.Dm := by exact_mod_cast hD1
  have hTT : ∀ g w, RNN (TTA L j g w) := by
    intro g w
    refine cv_nonneg (fun _ _ => norm_nonneg _) (chainL_nonneg _ _ ?_ (fun _ _ => norm_nonneg _))
    intro m' hm'
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hm'
    rcases hm' with rfl | rfl | rfl | rfl | h
    · exact fun _ _ => norm_nonneg _
    · exact fun _ _ => norm_nonneg _
    · exact fun _ _ => norm_nonneg _
    · exact fun _ _ => norm_nonneg _
    · exact postK_nn j w m' h
  have hstep1 : ∑ p ∈ S, ‖Fr L 1 m (p.2 * p.1 ^ (j + 2) * p.2⁻¹)‖ ≤
      ∑ p ∈ S, TTA L j p.2 p.1 1 m :=
    Finset.sum_le_sum fun p hp => by
      have := A_u (L := L) j _ (nf p.2) (nf p.1) (fun h => h0 p hp (nf_eq_nil.mp h))
        (fun h => h1 p hp (nf_eq_nil.mp h)) (hform p hp) 1 m
      rwa [wprod_nf, wprod_nf] at this
  set Sg := S.image Prod.snd with hSg
  set Sw := S.image Prod.fst with hSw
  have hstep2 : ∑ p ∈ S, TTA L j p.2 p.1 1 m ≤
      ∑ g ∈ Sg, ∑ w ∈ Sw, TTA L j g w 1 m := by
    rw [← Finset.sum_product (f := fun x : G r₀ s₀ × G r₀ s₀ => TTA L j x.1 x.2 1 m)]
    have e : ∑ p ∈ S, TTA L j p.2 p.1 1 m =
        ∑ x ∈ S.image Prod.swap, TTA L j x.1 x.2 1 m := by
      rw [Finset.sum_image (Prod.swap_injective.injOn)]
      rfl
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hTT _ _ _ _)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  set kbK : RK := fun _ n => (L.Dm : ℝ) * ρ ^ n with hkb
  set postb : List RK := (if j = 0 then [] else [NG L, kbK]) ++ [NG L] with hpostb
  have hmain := two_pair_w Sg Sw hρ0 (by linarith : (0 : ℝ) ≤ L.Dm)
    (fun g => NF L g) (fun g => NF L g⁻¹) (fun w => NF L w) (NG L)
    (fun _ a => (L.Dm : ℝ) * ρ ^ a) (fun _ c => ρ ^ c) (fun _ a => (L.Dm : ℝ) * ρ ^ a)
    (fun _ c => ρ ^ c) (postK L j) postb (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _)
    (fun _ _ _ => norm_nonneg _) (NG_bd hρ)
    (by
      intro w _
      by_cases hj : j = 0
      · simp only [postK, hpostb, hj, if_true, List.nil_append]
        exact forall2_refl_nn _ (by
          intro m' hm'; simp only [List.mem_singleton] at hm'; subst hm'; exact fun _ _ => norm_nonneg _)
      · simp only [postK, hpostb, hj, if_false]
        refine List.Forall₂.cons ⟨fun _ _ => norm_nonneg _, fun _ _ => le_rfl⟩
          (List.Forall₂.cons ⟨fun _ _ => norm_nonneg _, fun t n => ?_⟩
            (List.Forall₂.cons ⟨fun _ _ => norm_nonneg _, fun _ _ => le_rfl⟩ List.Forall₂.nil))
        exact fro_Fr hρ t n _)
    (by
      intro m' hm'
      by_cases hj : j = 0
      · simp only [hpostb, hj, if_true, List.nil_append, List.mem_singleton] at hm'
        subst hm'; exact NG_bd hρ
      · simp only [hpostb, hj, if_false, List.cons_append, List.nil_append, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hm'
        rcases hm' with rfl | rfl | rfl
        · exact NG_bd hρ
        · exact e1_bd hρ0
        · exact NG_bd hρ)
    (e1_bd hρ0) (e2_bd hρ0 hD1) (e1_bd hρ0) (e2_bd hρ0 hD1)
    (fun t1 t2 a n => pair_Fr_inv hρ Sg t1 t2 a n) (fun t1 t2 a n => pair_Fr hρ Sw t1 t2 a n) 1 m
  refine hstep1.trans (hstep2.trans (hmain.trans ?_))
  have hlen : postb.length = 1 ∨ postb.length = 3 := by
    by_cases hj : j = 0
    · left; simp [hpostb, hj]
    · right; simp [hpostb, hj]
  rcases hlen with h | h
  · rw [h]; exact bd_final hDr hρ0 (by omega) (by omega) 1 m
  · rw [h]; exact bd_final hDr hρ0 (by omega) (by omega) 1 m

def TTC (L : Lin r₀ s₀) (j : ℕ) (w : G r₀ s₀) : RK :=
  cv (NF L w) (chainL [NG L, NF L w, NG L] (NF L (w ^ j)))

def TTD (L : Lin r₀ s₀) (w : G r₀ s₀) : RK :=
  cv (NF L w) (chainL [NG L] (NF L w))

theorem C_u3 (j : ℕ) (hj : 1 ≤ j) (u : G r₀ s₀) (cy : List (Lt r₀ s₀))
    (h1 : cy ≠ []) (hform : nf u = (List.replicate (j + 2) cy).flatten) (t n : ℕ) :
    ‖Fr L t n u‖ ≤ TTC L j (wprod cy) t n := by
  set K := (List.replicate j cy).flatten with hK
  have hKne : K ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hK, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_nil] at this
    have hl : 0 < cy.length := List.length_pos_iff.mpr h1
    rcases Nat.mul_eq_zero.mp this with h | h <;> omega
  set Bs : List (List (Lt r₀ s₀)) := [cy, K] with hBs
  have hflat : cy ++ Bs.flatten = (List.replicate (j + 2) cy).flatten := by
    simp [hBs, hK, List.replicate_succ]
  have hne : ∀ B ∈ Bs, B ≠ [] := by
    intro B hB
    simp only [hBs, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact h1
    · exact hKne
  have hred : Red (cy ++ Bs.flatten) := by
    rw [hflat, ← hform]; exact nf_red u
  have hu : wprod (cy ++ Bs.flatten) = u := by
    rw [hflat, ← hform]; exact wprod_nf u
  have hchain := Fr_chain L cy Bs hne hred
  rw [hu] at hchain
  have hbl : blockList L Bs = [Gam L, FrK L (wprod cy), Gam L] ++ [FrK L (wprod K)] := by
    simp [blockList, hBs]
  rw [hbl, chainR_eq_chainL] at hchain
  have e1 : FrK L u t n = Fr L t n u := rfl
  rw [← e1, show FrK L u = _ from hchain]
  refine (fro_cv L _ _ t n).trans ?_
  have hq : (fun t n => ‖FrK L (wprod K) t n‖) = NF L ((wprod cy) ^ j) := by
    funext t n
    simp only [NF, FrK, hK, wprod_replicate]
  refine cv_mono (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl) ?_ t n
  intro t n
  refine (fro_chainL L _ _ t n).trans (le_of_eq ?_)
  rw [hq]
  rfl

theorem C_u2 (u : G r₀ s₀) (cy : List (Lt r₀ s₀))
    (h1 : cy ≠ []) (hform : nf u = (List.replicate (0 + 2) cy).flatten) (t n : ℕ) :
    ‖Fr L t n u‖ ≤ TTD L (wprod cy) t n := by
  set Bs : List (List (Lt r₀ s₀)) := [cy] with hBs
  have hflat : cy ++ Bs.flatten = (List.replicate (0 + 2) cy).flatten := by
    simp [hBs, List.replicate_succ]
  have hne : ∀ B ∈ Bs, B ≠ [] := by
    intro B hB
    simp only [hBs, List.mem_singleton] at hB
    subst hB; exact h1
  have hred : Red (cy ++ Bs.flatten) := by
    rw [hflat, ← hform]; exact nf_red u
  have hu : wprod (cy ++ Bs.flatten) = u := by
    rw [hflat, ← hform]; exact wprod_nf u
  have hchain := Fr_chain L cy Bs hne hred
  rw [hu] at hchain
  have hbl : blockList L Bs = [Gam L] ++ [FrK L (wprod cy)] := by
    simp [blockList, hBs]
  rw [hbl, chainR_eq_chainL] at hchain
  have e1 : FrK L u t n = Fr L t n u := rfl
  rw [← e1, show FrK L u = _ from hchain]
  refine (fro_cv L _ _ t n).trans ?_
  refine cv_mono (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl) ?_ t n
  intro t n
  refine (fro_chainL L _ _ t n).trans (le_of_eq ?_)
  rfl

theorem shapeC3 {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (j m : ℕ) (hj : 1 ≤ j)
    (S : Finset (G r₀ s₀)) (h1 : ∀ z ∈ S, z ≠ 1)
    (hform : ∀ z ∈ S, nf (z ^ (j + 2)) = (List.replicate (j + 2) (nf z)).flatten) :
    ∑ z ∈ S, ‖Fr L 1 m (z ^ (j + 2))‖ ≤ (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hDr : (1 : ℝ) ≤ L.Dm := by exact_mod_cast hD1
  have hstep1 : ∑ z ∈ S, ‖Fr L 1 m (z ^ (j + 2))‖ ≤ ∑ z ∈ S, TTC L j z 1 m :=
    Finset.sum_le_sum fun z hz => by
      have := C_u3 (L := L) j hj _ (nf z) (fun h => h1 z hz (nf_eq_nil.mp h)) (hform z hz) 1 m
      rwa [wprod_nf] at this
  set kbK : RK := fun _ n => (L.Dm : ℝ) * ρ ^ n with hkb
  have hmain := one_pair_w S hρ0 (by linarith : (0 : ℝ) ≤ L.Dm) (fun w => NF L w) (NG L)
    (fun _ a => (L.Dm : ℝ) * ρ ^ a) (fun _ c => ρ ^ c) (fun w => NF L (w ^ j)) kbK [NG L]
    (fun _ _ _ => norm_nonneg _) (NG_bd hρ)
    (by
      intro m' hm'
      simp only [List.mem_singleton] at hm'
      subst hm'; exact NG_bd hρ)
    (fun w _ => ⟨fun _ _ => norm_nonneg _, fun t n => fro_Fr hρ t n _⟩) (e1_bd hρ0)
    (e1_bd hρ0) (e2_bd hρ0 hD1) (fun t1 t2 a n => pair_Fr hρ S t1 t2 a n) 1 m
  refine hstep1.trans (le_trans (le_of_eq ?_) (hmain.trans ?_))
  · rfl
  · exact bd_final hDr hρ0 (by simp) (by simp) 1 m

theorem shapeC2 {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (m : ℕ)
    (S : Finset (G r₀ s₀)) (h1 : ∀ z ∈ S, z ≠ 1)
    (hform : ∀ z ∈ S, nf (z ^ (0 + 2)) = (List.replicate (0 + 2) (nf z)).flatten) :
    ∑ z ∈ S, ‖Fr L 1 m (z ^ (0 + 2))‖ ≤ (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hDr : (1 : ℝ) ≤ L.Dm := by exact_mod_cast hD1
  have hstep1 : ∑ z ∈ S, ‖Fr L 1 m (z ^ (0 + 2))‖ ≤ ∑ z ∈ S, TTD L z 1 m :=
    Finset.sum_le_sum fun z hz => by
      have := C_u2 (L := L) _ (nf z) (fun h => h1 z hz (nf_eq_nil.mp h)) (hform z hz) 1 m
      rwa [wprod_nf] at this
  have hmain := one_pair_D S hρ0 (by linarith : (0 : ℝ) ≤ L.Dm) (fun w => NF L w) (NG L)
    (fun _ a => (L.Dm : ℝ) * ρ ^ a) (fun _ c => ρ ^ c)
    (fun _ _ _ => norm_nonneg _) (NG_bd hρ) (e1_bd hρ0) (e2_bd hρ0 hD1)
    (fun t1 t2 a n => pair_Fr hρ S t1 t2 a n) 1 m
  refine hstep1.trans (le_trans (le_of_eq ?_) (hmain.trans ?_))
  · rfl
  · exact bd_final hDr hρ0 (by norm_num) (by norm_num) 1 m

/-! ### Conjugated involutions -/

def TTI (L : Lin r₀ s₀) (x : Lt r₀ s₀) (g : G r₀ s₀) : RK :=
  cv (NF L g) (chainL [NG L, NF L (genL x), NG L] (NF L g⁻¹))

theorem I_u (u : G r₀ s₀) (c0 : List (Lt r₀ s₀)) (x : Lt r₀ s₀) (h0 : c0 ≠ [])
    (hform : nf u = c0 ++ [x] ++ ibar c0) (t n : ℕ) :
    ‖Fr L t n u‖ ≤ TTI L x (wprod c0) t n := by
  set Bs : List (List (Lt r₀ s₀)) := [[x], ibar c0] with hBs
  have hflat : c0 ++ Bs.flatten = c0 ++ [x] ++ ibar c0 := by simp [hBs]
  have hne : ∀ B ∈ Bs, B ≠ [] := by
    intro B hB
    simp only [hBs, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · simp
    · intro h
      apply h0
      have := congrArg List.length h
      simpa [ibar_length] using this
  have hred : Red (c0 ++ Bs.flatten) := by
    rw [hflat, ← hform]; exact nf_red u
  have hu : wprod (c0 ++ Bs.flatten) = u := by
    rw [hflat, ← hform]; exact wprod_nf u
  have hchain := Fr_chain L c0 Bs hne hred
  rw [hu] at hchain
  have hbl : blockList L Bs =
      [Gam L, FrK L (wprod [x]), Gam L] ++ [FrK L (wprod (ibar c0))] := by
    simp [blockList, hBs]
  rw [hbl, chainR_eq_chainL] at hchain
  have e1 : FrK L u t n = Fr L t n u := rfl
  rw [← e1, show FrK L u = _ from hchain]
  refine (fro_cv L _ _ t n).trans ?_
  have hq : (fun t n => ‖FrK L (wprod (ibar c0)) t n‖) = NF L (wprod c0)⁻¹ := by
    funext t n
    simp [NF, FrK, wprod_ibar]
  refine cv_mono (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => le_rfl) ?_ t n
  intro t n
  refine (fro_chainL L _ _ t n).trans (le_of_eq ?_)
  rw [hq, wprod_singleton]
  rfl

theorem shapeI {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (m : ℕ) (x : Lt r₀ s₀)
    (S : Finset (G r₀ s₀)) (h0 : ∀ a ∈ S, a ≠ 1)
    (hform : ∀ a ∈ S, nf (a * genL x * a⁻¹) = nf a ++ [x] ++ ibar (nf a)) :
    ∑ a ∈ S, ‖Fr L 1 m (a * genL x * a⁻¹)‖ ≤ (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hDr : (1 : ℝ) ≤ L.Dm := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) ≤ L.Dm := by linarith
  have hstep1 : ∑ a ∈ S, ‖Fr L 1 m (a * genL x * a⁻¹)‖ ≤ ∑ a ∈ S, TTI L x a 1 m :=
    Finset.sum_le_sum fun a ha => by
      have := I_u (L := L) _ (nf a) x (fun h => h0 a ha (nf_eq_nil.mp h)) (hform a ha) 1 m
      rwa [wprod_nf] at this
  have hms : ∀ m' ∈ [NG L, NF L (genL x), NG L], RNN m' ∧ RLE m' (Bd (L.Dm : ℝ) 0 ρ) := by
    intro m' hm'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl | rfl
    · exact NG_bd hρ
    · exact ⟨fun _ _ => norm_nonneg _, fun t n => by simpa [NF, Bd] using fro_Fr hρ t n (genL x)⟩
    · exact NG_bd hρ
  have hcol := collapse S (fun g => NF L g) (fun g => NF L g⁻¹)
    (fun _ a => (L.Dm : ℝ) * ρ ^ a) (fun _ c => ρ ^ c)
    (fun t1 t2 a n => pair_Fr_inv hρ S t1 t2 a n) (fun _ _ _ => norm_nonneg _)
    [NG L, NF L (genL x), NG L] (fun m' hm' => (hms m' hm').1) 1 m
  have h2 := chainL_Bd hρ0 hD0 [NG L, NF L (genL x), NG L] (fun _ c => ρ ^ c) hms
    (e2_bd hρ0 hD1).1 (e2_bd hρ0 hD1).2
  have h3 := cv_Bd hρ0 (e1_bd (L := L) hρ0).1
    (chainL_nonneg _ _ (fun m' hm' => (hms m' hm').1) (e2_bd hρ0 hD1).1) (e1_bd hρ0).2 h2
  have h4 := h3 1 m
  rw [Bd_congr ρ (show (L.Dm : ℝ) * (L.Dm : ℝ) ^ (([NG L, NF L (genL x), NG L] : List RK).length + 1)
      = (L.Dm : ℝ) ^ 5 by simp only [List.length_cons, List.length_nil]; ring)
    (show 0 + ([NG L, NF L (genL x), NG L] : List RK).length + 1 = 4 by simp)] at h4
  refine hstep1.trans (le_trans (le_of_eq ?_) (hcol.trans (h4.trans ?_)))
  · rfl
  · exact bd_final hDr hρ0 (by norm_num) (by norm_num) 1 m

end Shapes

end BordenaveCollins.PartP2

end
end

section
/-!
# Part P2: `core_bound`

The first-order coefficient `cfun` summed against the traces of the linearized products is bounded
by `poly(m) R^m` (paper Lemmas 9.3–9.6 for `G r s = F_r * Γ_s`).
-/

open Finset
open scoped Classical

noncomputable section

namespace BordenaveCollins.PartP2

variable {r s : ℕ}

/-! ### The counting identities -/

/-- `a z^k a⁻¹` for `p = (z, a)`. -/
def gk (k : ℕ) (p : G r s × G r s) : G r s := p.2 * p.1 ^ k * p.2⁻¹

/-- `p = (z, a)` is a reduced configuration `a z^k a⁻¹`. -/
def Pk (k : ℕ) (p : G r s × G r s) : Prop :=
  p.1 ≠ 1 ∧ len (p.2 * p.1 ^ k * p.2⁻¹) = 2 * len p.2 + k * len p.1

/-- `a m_j a⁻¹`. -/
def hq (j : Fin s) (a : G r s) : G r s := a * genL (Sum.inr j) * a⁻¹

/-- `a m_j a⁻¹` is reduced. -/
def Pq (j : Fin s) (a : G r s) : Prop := len (a * genL (Sum.inr j) * a⁻¹) = 2 * len a + 1

lemma card_subtype_eq {α : Type*} (F : Finset α) (P : α → Prop) (hF : ∀ t, P t → t ∈ F) :
    Nat.card {t : α // P t} = (F.filter P).card :=
  Nat.subtype_card (F.filter P) (fun x => by
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hF x h, h⟩⟩)

lemma power_count (m : ℕ) (g : G r s) (hg : len g ≤ m) :
    (Nat.card {t : ℕ × G r s × G r s // 2 ≤ t.1 ∧ t.2.1 ≠ 1 ∧
      g = t.2.2 * t.2.1 ^ t.1 * t.2.2⁻¹ ∧ len g = 2 * len t.2.2 + t.1 * len t.2.1} : ℂ) =
    ∑ k ∈ Finset.Ico 2 (m + 1), ∑ p ∈ Ball r s m ×ˢ Ball r s m,
      (if Pk k p ∧ g = gk k p then (1 : ℂ) else 0) := by
  set P : ℕ × G r s × G r s → Prop := fun t => 2 ≤ t.1 ∧ t.2.1 ≠ 1 ∧
      g = t.2.2 * t.2.1 ^ t.1 * t.2.2⁻¹ ∧ len g = 2 * len t.2.2 + t.1 * len t.2.1 with hP
  set F : Finset (ℕ × G r s × G r s) :=
    Finset.Ico 2 (m + 1) ×ˢ (Ball r s m ×ˢ Ball r s m) with hF
  have hmem : ∀ t, P t → t ∈ F := by
    rintro ⟨k, z, a⟩ ⟨h2, hz, -, hl⟩
    simp only at h2 hz hl
    have hz1 : 1 ≤ len z := Nat.one_le_iff_ne_zero.mpr (fun h => hz (len_eq_zero.mp h))
    have hk : k ≤ k * len z := Nat.le_mul_of_pos_right k hz1
    have hzk : len z ≤ k * len z := Nat.le_mul_of_pos_left _ (by omega)
    simp only [hF, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨h2, by omega⟩, mem_Ball_of_len z (by omega), mem_Ball_of_len a (by omega)⟩
  rw [card_subtype_eq F P hmem, Finset.card_filter, Nat.cast_sum, hF, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun p _ => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
  have hiff : P (k, p) ↔ (Pk k p ∧ g = gk k p) := by
    simp only [hP, Pk, gk]
    constructor
    · rintro ⟨-, hz, hgeq, hl⟩
      exact ⟨⟨hz, by rw [← hgeq]; exact hl⟩, hgeq⟩
    · rintro ⟨⟨hz, hl⟩, hgeq⟩
      exact ⟨hk2, hz, hgeq, by rw [hgeq]; exact hl⟩
  by_cases h : P (k, p)
  · rw [if_pos h, if_pos (hiff.mp h)]; simp
  · rw [if_neg h, if_neg (mt hiff.mpr h)]; simp

lemma inv_count (m : ℕ) (g : G r s) (hg : len g ≤ m) (hg1 : g ≠ 1) :
    (if g * g = 1 then (1 : ℂ) else 0) =
      ∑ j : Fin s, ∑ a ∈ Ball r s m, (if Pq j a ∧ g = hq j a then (1 : ℂ) else 0) := by
  by_cases h2 : g * g = 1
  · rw [if_pos h2]
    obtain ⟨a, j, hga, hl⟩ := inv_exists g hg1 h2
    have haB : a ∈ Ball r s m := mem_Ball_of_len a (by omega)
    have hl' : len (a * genL (Sum.inr j) * a⁻¹) = 2 * len a + 1 := by rw [← hga]; exact hl
    rw [Finset.sum_eq_single j, Finset.sum_eq_single a]
    · rw [if_pos]; exact ⟨hl', hga⟩
    · intro b _ hb
      rw [if_neg]
      rintro ⟨hPb, hgb⟩
      exact hb (inv_unique b a j j (hgb.symm.trans hga) hPb hl').1
    · intro h; exact absurd haB h
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]
      rintro ⟨hPb, hgb⟩
      exact hj' (inv_unique b a j' j (hgb.symm.trans hga) hPb hl').2
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [if_neg h2]
    symm
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    rintro ⟨-, hgb⟩
    apply h2
    rw [hgb]; exact (inv_of_conj b j).2

lemma cfun_decomp (m : ℕ) (g : G r s) (hg : len g ≤ m) :
    (if g = 1 then (0 : ℂ) else (cfun g : ℂ)) =
      (∑ k ∈ Finset.Ico 2 (m + 1), ∑ p ∈ Ball r s m ×ˢ Ball r s m,
        (if Pk k p ∧ g = gk k p then (1 : ℂ) else 0)) -
      ∑ j : Fin s, ∑ a ∈ Ball r s m, (if Pq j a ∧ g = hq j a then (1 : ℂ) else 0) := by
  by_cases hg1 : g = 1
  · have hA : (∑ k ∈ Finset.Ico 2 (m + 1), ∑ p ∈ Ball r s m ×ˢ Ball r s m,
        (if Pk k p ∧ g = gk k p then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun p _ => if_neg ?_
      rintro ⟨⟨hz, hl⟩, hgeq⟩
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have h0 : len (gk k p) = 0 := by rw [← hgeq, hg1, len_one]
      have hl' : len (gk k p) = 2 * len p.2 + k * len p.1 := hl
      have h3 : k * len p.1 = 0 := by omega
      rcases Nat.mul_eq_zero.mp h3 with h | h
      · omega
      · exact hz (len_eq_zero.mp h)
    have hB : (∑ j : Fin s, ∑ a ∈ Ball r s m,
        (if Pq j a ∧ g = hq j a then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => if_neg ?_
      rintro ⟨-, hgeq⟩
      exact (inv_of_conj a j).1 (hgeq.symm.trans hg1)
    rw [if_pos hg1, hA, hB, sub_zero]
  · rw [if_neg hg1]
    unfold cfun
    rw [Int.cast_sub, Int.cast_natCast, power_count m g hg, ← inv_count m g hg hg1]
    congr 1
    by_cases h2 : g * g = 1 <;> simp [hg1, h2]

/-! ### Traces of the kernels -/

lemma trace_Fr (L : Lin r s) (m : ℕ) (u : G r s) :
    (Fr L 1 m u).trace =
      ∑ i : Fin m → Lo r s, if iprod i = u then (Bprod L m i).trace else 0 := by
  unfold Fr
  rw [Omg_eq_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_smul, ← iprod_eq]
  have : (List.ofFn fun j : Fin m => L.B (1 + (j : ℕ)) (i j)).prod = Bprod L m i := by
    unfold Bprod
    simp only [add_comm]
  rw [this]
  split_ifs <;> simp

lemma nf_pow_of_len (z : G r s) (k : ℕ)
    (h : len ((1 : G r s) * z ^ k * (1 : G r s)⁻¹) = 2 * len (1 : G r s) + k * len z) :
    nf (z ^ k) = (List.replicate k (nf z)).flatten := by
  have := nf_conj_pow 1 z k h
  rw [g_inv_one, one_mul, mul_one, nf_one] at this
  simpa [ibar_nil] using this

/-- The sum of the theorem, rewritten as a sum of traces of the kernels `Fr`. -/
theorem sum_eq (L : Lin r s) (m : ℕ) :
    (∑ i : Fin m → Option (Lt r s),
        if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ) * (Bprod L m i).trace) =
      (∑ k ∈ Finset.Ico 2 (m + 1), ∑ p ∈ (Ball r s m ×ˢ Ball r s m).filter (Pk k),
        (Fr L 1 m (gk k p)).trace) -
      ∑ j : Fin s, ∑ a ∈ (Ball r s m).filter (Pq j), (Fr L 1 m (hq j a)).trace := by
  have key : ∀ i : Fin m → Option (Lt r s),
      (if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ) * (Bprod L m i).trace) =
        (∑ k ∈ Finset.Ico 2 (m + 1), ∑ p ∈ Ball r s m ×ˢ Ball r s m,
          (if Pk k p ∧ iprod i = gk k p then (Bprod L m i).trace else 0)) -
        ∑ j : Fin s, ∑ a ∈ Ball r s m,
          (if Pq j a ∧ iprod i = hq j a then (Bprod L m i).trace else 0) := by
    intro i
    have h := cfun_decomp m (iprod i) (len_iprod_le i)
    have e : (if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ) * (Bprod L m i).trace) =
        (if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ)) * (Bprod L m i).trace := by
      split_ifs <;> simp
    rw [e, h, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ite_mul, one_mul, zero_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : Pk k p
    · rw [if_pos hp, trace_Fr]
      exact Finset.sum_congr rfl fun i _ => if_congr (and_iff_right hp) rfl rfl
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      exact fun h => hp h.1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp : Pq j a
    · rw [if_pos hp, trace_Fr]
      exact Finset.sum_congr rfl fun i _ => if_congr (and_iff_right hp) rfl rfl
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      exact fun h => hp h.1

/-! ### The bounds -/

section Bounds

open scoped Matrix.Norms.Frobenius

variable {L : Lin r s}

/-- The power part for one exponent `k = j + 2`. -/
theorem power_bound {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (j m : ℕ) :
    ∑ p ∈ (Ball r s m ×ˢ Ball r s m).filter (Pk (j + 2)), ‖Fr L 1 m (gk (j + 2) p)‖ ≤
      2 * ((L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m) := by
  set S := (Ball r s m ×ˢ Ball r s m).filter (Pk (j + 2)) with hS
  have hPk : ∀ p ∈ S, Pk (j + 2) p := fun p hp => (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.2 ≠ 1)]
  have hA : ∑ p ∈ S.filter (fun p => p.2 ≠ 1), ‖Fr L 1 m (gk (j + 2) p)‖ ≤
      (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m :=
    shapeA hρ hD1 j m _ (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => (hPk p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => nf_conj_pow p.2 p.1 (j + 2) (hPk p (Finset.mem_filter.mp hp).1).2)
  have hC : ∑ p ∈ S.filter (fun p => ¬ p.2 ≠ 1), ‖Fr L 1 m (gk (j + 2) p)‖ ≤
      (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m := by
    set S1 := S.filter (fun p => ¬ p.2 ≠ 1) with hS1
    have h21 : ∀ p ∈ S1, p.2 = 1 := fun p hp => not_not.mp (Finset.mem_filter.mp hp).2
    have hinj : Set.InjOn (Prod.fst : G r s × G r s → G r s) S1 := by
      intro p hp p' hp' h
      exact Prod.ext h ((h21 p hp).trans (h21 p' hp').symm)
    have e : ∑ p ∈ S1, ‖Fr L 1 m (gk (j + 2) p)‖ =
        ∑ z ∈ S1.image Prod.fst, ‖Fr L 1 m (z ^ (j + 2))‖ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun p hp => ?_
      have : gk (j + 2) p = p.1 ^ (j + 2) := by
        unfold gk
        rw [h21 p hp, g_inv_one, one_mul, mul_one]
      rw [this]
    rw [e]
    have h1 : ∀ z ∈ S1.image Prod.fst, z ≠ 1 := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact (hPk p (Finset.mem_filter.mp hp).1).1
    have hform : ∀ z ∈ S1.image Prod.fst,
        nf (z ^ (j + 2)) = (List.replicate (j + 2) (nf z)).flatten := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      have hl := (hPk p (Finset.mem_filter.mp hp).1).2
      rw [h21 p hp] at hl
      exact nf_pow_of_len p.1 (j + 2) hl
    by_cases hj : j = 0
    · subst hj
      exact shapeC2 hρ hD1 m _ h1 hform
    · exact shapeC3 hρ hD1 j m (Nat.one_le_iff_ne_zero.mpr hj) _ h1 hform
  linarith

/-- The involution part for one letter `m_j`. -/
theorem inv_bound {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (j : Fin s) (m : ℕ) :
    ∑ a ∈ (Ball r s m).filter (Pq j), ‖Fr L 1 m (hq j a)‖ ≤
      (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m + (L.Dm : ℝ) * ρ ^ m := by
  set S := (Ball r s m).filter (Pq j) with hS
  have hPq : ∀ a ∈ S, Pq j a := fun a ha => (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a => a ≠ 1)]
  have hA : ∑ a ∈ S.filter (fun a => a ≠ 1), ‖Fr L 1 m (hq j a)‖ ≤
      (L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m :=
    shapeI hρ hD1 m (Sum.inr j) _ (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a ha => nf_conj_letter a (Sum.inr j) (hPq a (Finset.mem_filter.mp ha).1))
  have hC : ∑ a ∈ S.filter (fun a => ¬ a ≠ 1), ‖Fr L 1 m (hq j a)‖ ≤ (L.Dm : ℝ) * ρ ^ m := by
    have hsub : S.filter (fun a => ¬ a ≠ 1) ⊆ {1} := by
      intro a ha
      exact Finset.mem_singleton.mpr (not_not.mp (Finset.mem_filter.mp ha).2)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
    rw [Finset.sum_singleton]
    exact fro_Fr hρ 1 m _
  linarith

theorem core_main {ρ : ℝ} (hρ : ∀ j, ‖Xop L j‖ ≤ ρ) (hD1 : 1 ≤ L.Dm) (m : ℕ) :
    ‖∑ i : Fin m → Option (Lt r s),
        if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ) * (Bprod L m i).trace‖ ≤
      ((m : ℝ) + 1) * ((L.Dm : ℝ) * (2 * ((L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m))) +
        (s : ℝ) * ((L.Dm : ℝ) *
          ((L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m + (L.Dm : ℝ) * ρ ^ m)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  have hD0 : (0 : ℝ) ≤ L.Dm := Nat.cast_nonneg _
  rw [sum_eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have h1 : ∀ k ∈ Finset.Ico 2 (m + 1),
        ‖∑ p ∈ (Ball r s m ×ˢ Ball r s m).filter (Pk k), (Fr L 1 m (gk k p)).trace‖ ≤
          (L.Dm : ℝ) * (2 * ((L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m)) := by
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := (Finset.mem_Ico.mp hk).1; omega⟩
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun p _ => fro_trace L _).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (power_bound hρ hD1 j m) hD0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (Finset.Ico 2 (m + 1)).card ≤ m + 1 := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  · have h1 : ∀ j ∈ (Finset.univ : Finset (Fin s)),
        ‖∑ a ∈ (Ball r s m).filter (Pq j), (Fr L 1 m (hq j a)).trace‖ ≤
          (L.Dm : ℝ) * ((L.Dm : ℝ) ^ 9 * ((m : ℝ) + 1) ^ 8 * ρ ^ m + (L.Dm : ℝ) * ρ ^ m) := by
      intro j _
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun p _ => fro_trace L _).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (inv_bound hρ hD1 j m) hD0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

end Bounds

/-! ### The theorem -/

theorem core_bound (L : Lin r s) (R : ℝ) (hR : 0 ≤ R) (hX : ∀ j, ‖Xop L j‖ ≤ R) :
    ∃ (C : ℝ) (k : ℕ), ∀ m : ℕ, 1 ≤ m →
      ‖∑ i : Fin m → Option (Lt r s),
          if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ) * (Bprod L m i).trace‖ ≤
        C * (m : ℝ) ^ k * R ^ m := by
  by_cases hD : L.Dm = 0
  · refine ⟨0, 0, fun m _ => ?_⟩
    have : IsEmpty (Fin L.Dm) := by rw [hD]; infer_instance
    have h0 : ∀ i : Fin m → Option (Lt r s), (Bprod L m i).trace = 0 := fun i => by
      simp [Matrix.trace]
    simp [h0]
  · have hD1 : 1 ≤ L.Dm := Nat.one_le_iff_ne_zero.mpr hD
    have hDr : (1 : ℝ) ≤ L.Dm := by exact_mod_cast hD1
    refine ⟨(2 + 2 * (s : ℝ)) * (L.Dm : ℝ) ^ 10 * 2 ^ 9, 9, fun m hm => ?_⟩
    refine (core_main hX hD1 m).trans ?_
    set Dr : ℝ := (L.Dm : ℝ) with hDr_def
    set X : ℝ := R ^ m with hXdef
    set M : ℝ := (m : ℝ) + 1 with hM
    have hX0 : 0 ≤ X := pow_nonneg hR m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hM1 : (1 : ℝ) ≤ M := by linarith
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hM9 : M ^ 9 ≤ 2 ^ 9 * (m : ℝ) ^ 9 := by
      calc M ^ 9 ≤ (2 * (m : ℝ)) ^ 9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
        _ = 2 ^ 9 * (m : ℝ) ^ 9 := by ring
    have hM8 : M ^ 8 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have hM91 : (1 : ℝ) ≤ M ^ 9 := one_le_pow₀ hM1
    have hD9 : Dr ≤ Dr ^ 9 := le_self_pow₀ hDr (by norm_num)
    have hD9' : (0 : ℝ) ≤ Dr ^ 9 := by positivity
    have hD0 : (0 : ℝ) ≤ Dr := by linarith
    have e1 : Dr ^ 9 * M ^ 8 * X ≤ Dr ^ 9 * M ^ 9 * X := by gcongr
    have e2 : Dr * X ≤ Dr ^ 9 * M ^ 9 * X := by
      calc Dr * X ≤ Dr ^ 9 * X := by gcongr
        _ = Dr ^ 9 * 1 * X := by ring
        _ ≤ Dr ^ 9 * M ^ 9 * X := by gcongr
    have e3 : (s : ℝ) * (Dr * (Dr ^ 9 * M ^ 8 * X + Dr * X)) ≤
        (s : ℝ) * (Dr * (Dr ^ 9 * M ^ 9 * X + Dr ^ 9 * M ^ 9 * X)) := by gcongr
    have e4 : M * (Dr * (2 * (Dr ^ 9 * M ^ 8 * X))) = 2 * Dr ^ 10 * M ^ 9 * X := by ring
    have e5 : (2 + 2 * (s : ℝ)) * Dr ^ 10 * M ^ 9 * X ≤
        (2 + 2 * (s : ℝ)) * Dr ^ 10 * (2 ^ 9 * (m : ℝ) ^ 9) * X := by gcongr
    calc M * (Dr * (2 * (Dr ^ 9 * M ^ 8 * X))) + (s : ℝ) * (Dr * (Dr ^ 9 * M ^ 8 * X + Dr * X))
        ≤ 2 * Dr ^ 10 * M ^ 9 * X + (s : ℝ) * (Dr * (Dr ^ 9 * M ^ 9 * X + Dr ^ 9 * M ^ 9 * X)) := by
          rw [e4]; linarith
      _ = (2 + 2 * (s : ℝ)) * Dr ^ 10 * M ^ 9 * X := by ring
      _ ≤ (2 + 2 * (s : ℝ)) * Dr ^ 10 * (2 ^ 9 * (m : ℝ) ^ 9) * X := e5
      _ = (2 + 2 * (s : ℝ)) * Dr ^ 10 * 2 ^ 9 * (m : ℝ) ^ 9 * X := by ring

end BordenaveCollins.PartP2

end
end

section
open scoped Classical
open BordenaveCollins

theorem solution {r s : ℕ} (L : Lin r s) (R : ℝ) (hR : 0 ≤ R)
    (hX : ∀ j, ‖Xop L j‖ ≤ R) :
    ∃ (C : ℝ) (k : ℕ), ∀ m : ℕ, 1 ≤ m →
      ‖∑ i : Fin m → Option (Lt r s),
          if iprod i = 1 then (0 : ℂ) else (cfun (iprod i) : ℂ) * (Bprod L m i).trace‖ ≤
        C * (m : ℝ) ^ k * R ^ m :=
  BordenaveCollins.PartP2.core_bound L R hR hX

end
