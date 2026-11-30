-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.encodeOutput_injective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:06:31.21623+00:00
-- url     : https://prove2.me/submissions/2925839d-512a-4e29-a040-9e6dd2c138a2

import Definitions.hex_b0.hex_b3.Def_WeightedThreeSetPacking_Main_Input

namespace TMCenc

open WeightedThreeSetPacking.Main

/-- A prefix code: the encoding of `a` followed by anything determines `a` and the rest. -/
def PrefixCode {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b s t, enc a ++ s = enc b ++ t → a = b ∧ s = t

theorem rep_false (m n : ℕ) (x y : List Bool)
    (h : List.replicate m true ++ false :: x = List.replicate n true ++ false :: y) :
    m = n ∧ x = y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using h
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih n h
      exact ⟨by omega, this.2⟩

theorem bits_inj {a b : ℕ} (h : a.bits = b.bits) : a = b := by
  have : Nat.digits 2 a = Nat.digits 2 b := by rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h]
  rw [← Nat.ofDigits_digits 2 a, ← Nat.ofDigits_digits 2 b, this]

theorem encodeNatural_prefix : PrefixCode encodeNatural := by
  intro a b s t h
  have h' : List.replicate a.bits.length true ++ false :: (a.bits ++ s) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ t) := by
    simpa [encodeNatural, List.append_assoc] using h
  obtain ⟨hl, h2⟩ := rep_false _ _ _ _ h'
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  exact ⟨bits_inj h3, h4⟩

theorem flatMap_prefix {α : Type} {enc : α → List Bool} (henc : PrefixCode enc) :
    ∀ (xs ys : List α) (s t : List Bool), xs.length = ys.length →
      xs.flatMap enc ++ s = ys.flatMap enc ++ t → xs = ys ∧ s = t := by
  intro xs
  induction xs with
  | nil => intro ys s t hl h; cases ys with
    | nil => simpa using h
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys s t hl h
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := henc _ _ _ _ h
      obtain ⟨rfl, h2⟩ := ih ys s t (by simpa using hl) h1
      exact ⟨rfl, h2⟩

theorem lengthPrefixed_prefix {α : Type} {enc : α → List Bool} (henc : PrefixCode enc) :
    PrefixCode (fun xs : List α => encodeNatural xs.length ++ xs.flatMap enc) := by
  intro xs ys s t h
  simp only [List.append_assoc] at h
  obtain ⟨hl, h1⟩ := encodeNatural_prefix _ _ _ _ h
  exact flatMap_prefix henc xs ys s t hl h1

theorem encodeNaturalList_prefix : PrefixCode encodeNaturalList :=
  lengthPrefixed_prefix encodeNatural_prefix

theorem edge_prefix : PrefixCode (fun e : InputEdge =>
    encodeNaturalList e.ground ++ encodeNatural e.numerator ++ encodeNatural e.denominator) := by
  intro e f s t h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := encodeNaturalList_prefix _ _ _ _ h
  obtain ⟨h3, h4⟩ := encodeNatural_prefix _ _ _ _ h2
  obtain ⟨h5, h6⟩ := encodeNatural_prefix _ _ _ _ h4
  cases e; cases f
  simp only at h1 h3 h5
  subst h1 h3 h5
  exact ⟨rfl, h6⟩

theorem encodeInput_injective : Function.Injective encodeInput := by
  intro I J h
  have h' : encodeInput I ++ [] = encodeInput J ++ [] := by rw [h]
  obtain ⟨he, -⟩ := lengthPrefixed_prefix edge_prefix I.entries J.entries [] [] h'
  cases I; cases J
  simp only at he
  subst he
  rfl

theorem encodeOutput_injective : Function.Injective encodeOutput := by
  intro P Q h
  have h' : encodeOutput P ++ [] = encodeOutput Q ++ [] := by rw [h]
  exact (lengthPrefixed_prefix encodeNaturalList_prefix P Q [] [] h').1

end TMCenc

open WeightedThreeSetPacking.Main in
theorem solution : Function.Injective encodeOutput := TMCenc.encodeOutput_injective
