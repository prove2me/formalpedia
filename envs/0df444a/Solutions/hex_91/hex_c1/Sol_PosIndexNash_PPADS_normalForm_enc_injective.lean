-- Prove2me | solution 1 for PosIndexNash.PPADS.normalForm_enc_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:03:42.406394+00:00
-- url     : https://prove2.me/submissions/77baee32-0e2c-44f2-950c-1569f0f5355c

import Mathlib.Data.Nat.Bits
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Definitions.hex_67.hex_ca.Def_PosIndexNash_PPADS_NormalForm_enc

open QAlgorithms.LocalHamiltonian PosIndexNash.PPADS

private def PrefixInjective {α : Type} (f : α → List Bool) : Prop :=
  ∀ a b r s, f a ++ r = f b ++ s → a = b ∧ r = s

private def packed (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false, false]

private theorem packed_prefix : PrefixInjective packed := by
  intro a
  induction a with
  | nil =>
    intro b r s h
    cases b with
    | nil => exact ⟨rfl, by simpa [packed] using h⟩
    | cons b bs => simp [packed] at h
  | cons a as ih =>
    intro b r s h
    cases b with
    | nil => simp [packed] at h
    | cons b bs =>
      have h' : a = b ∧ packed as ++ r = packed bs ++ s := by
        simpa [packed, List.append_assoc] using h
      rcases h' with ⟨rfl, h'⟩
      obtain ⟨hs, hr⟩ := ih bs r s h'
      exact ⟨congrArg (List.cons a) hs, hr⟩

private theorem fold_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

private theorem encBin_prefix : PrefixInjective encBin := by
  intro a b r s h
  obtain ⟨hab, hrs⟩ := packed_prefix a.bits b.bits r s h
  exact ⟨by simpa [fold_bits] using congrArg (fun l => l.foldr Nat.bit 0) hab, hrs⟩

private theorem encInt_prefix : PrefixInjective encInt := by
  intro a b r s h
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      have hp := encBin_prefix a b r s (by
        simpa [encInt, not_lt_of_ge (Int.natCast_nonneg a),
          not_lt_of_ge (Int.natCast_nonneg b)] using h)
      exact ⟨congrArg Int.ofNat hp.1, hp.2⟩
    | negSucc b => simp [encInt, not_lt_of_ge (Int.natCast_nonneg a)] at h
  | negSucc a =>
    cases b with
    | ofNat b => simp [encInt, not_lt_of_ge (Int.natCast_nonneg b)] at h
    | negSucc b =>
      have hp := encBin_prefix (a + 1) (b + 1) r s (by simpa [encInt] using h)
      exact ⟨congrArg Int.negSucc (Nat.succ.inj hp.1), hp.2⟩

private theorem encRat_prefix : PrefixInjective encRat := by
  intro a b r s h
  obtain ⟨hn, ht⟩ := encInt_prefix a.num b.num (encBin a.den ++ r)
    (encBin b.den ++ s) (by simpa [encRat, List.append_assoc] using h)
  obtain ⟨hd, hrs⟩ := encBin_prefix a.den b.den r s ht
  constructor
  · exact Rat.ext hn hd
  · exact hrs

private theorem flatMap_prefix {α : Type} (f : α → List Bool) (hf : PrefixInjective f)
    (a b : List α) (hlen : a.length = b.length) (r s : List Bool)
    (h : a.flatMap f ++ r = b.flatMap f ++ s) : a = b ∧ r = s := by
  induction a generalizing b with
  | nil =>
    have hb : b = [] := List.length_eq_zero_iff.mp hlen.symm
    subst b
    exact ⟨rfl, by simpa using h⟩
  | cons a as ih =>
    cases b with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨hab, hs⟩ := hf a b (as.flatMap f ++ r) (bs.flatMap f ++ s)
        (by simpa [List.append_assoc] using h)
      obtain ⟨hrest, hrs⟩ := ih bs (by simpa using hlen) hs
      exact ⟨by simp [hab, hrest], hrs⟩


private theorem fin_function_prefix {α : Type} {n : ℕ}
    (f : α → List Bool) (hf : PrefixInjective f)
    (a b : Fin n → α) (r s : List Bool)
    (h : (List.finRange n).flatMap (fun i => f (a i)) ++ r =
      (List.finRange n).flatMap (fun i => f (b i)) ++ s) : a = b ∧ r = s := by
  have hh : (List.ofFn a).flatMap f ++ r = (List.ofFn b).flatMap f ++ s := by
    simpa [List.ofFn_eq_map, List.flatMap_map] using h
  obtain ⟨hab, hrs⟩ := flatMap_prefix f hf (List.ofFn a) (List.ofFn b) (by simp) r s hh
  exact ⟨List.ofFn_inj.mp hab, hrs⟩

private theorem fin_prefix (n : ℕ) : PrefixInjective (fun i : Fin n => encBin i.val) := by
  intro a b r s h
  obtain ⟨hab, hrs⟩ := encBin_prefix a.val b.val r s h
  exact ⟨Fin.ext hab, hrs⟩

private theorem vector_rat_prefix (n : ℕ) :
    PrefixInjective (fun a : Fin n → ℚ =>
      (List.finRange n).flatMap (fun i => encRat (a i))) :=
  fin_function_prefix encRat encRat_prefix

theorem solution : Function.Injective NormalForm.enc := by
  intro a b h
  cases a with
  | mk da ma ba Ua ca oa pa =>
    cases b with
    | mk db mb bb Ub cb ob pb =>
      have hh := h
      dsimp [NormalForm.enc] at hh
      obtain ⟨hd, ht⟩ := encBin_prefix da db _ _ (by simpa [List.append_assoc] using hh)
      cases hd
      obtain ⟨hm, ht⟩ := encBin_prefix ma mb _ _ (by simpa [List.append_assoc] using ht)
      cases hm
      obtain ⟨hb, ht⟩ := fin_function_prefix encRat encRat_prefix ba bb _ _
        (by simpa [List.append_assoc] using ht)
      obtain ⟨hU, ht⟩ := fin_function_prefix _ (vector_rat_prefix da) Ua Ub _ _
        (by simpa [List.append_assoc] using ht)
      obtain ⟨hc, ht⟩ := fin_function_prefix _ (vector_rat_prefix ma) ca cb _ _
        (by simpa [List.append_assoc] using ht)
      obtain ⟨ho, ht⟩ := fin_function_prefix _ (fin_prefix ma) oa ob _ _
        (by simpa [List.append_assoc] using ht)
      obtain ⟨hp, _⟩ := fin_function_prefix _ (fin_prefix ma) pa pb [] []
        (by simpa using ht)
      cases hb
      cases hU
      cases hc
      cases ho
      cases hp
      rfl
