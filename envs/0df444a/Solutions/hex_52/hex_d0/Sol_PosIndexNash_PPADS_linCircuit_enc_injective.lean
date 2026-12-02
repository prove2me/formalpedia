-- Prove2me | solution 1 for PosIndexNash.PPADS.linCircuit_enc_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:01:53.897358+00:00
-- url     : https://prove2.me/submissions/4b0ca162-3eda-4a71-b1c7-0e90a7f63643

import Mathlib.Data.Nat.Bits
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Definitions.hex_90.hex_d5.Def_PosIndexNash_PPADS_LinCircuit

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

private theorem pair_prefix : PrefixInjective (fun t : ℕ × ℚ => encBin t.1 ++ encRat t.2) := by
  intro a b r s h
  obtain ⟨hn, ht⟩ := encBin_prefix a.1 b.1 (encRat a.2 ++ r) (encRat b.2 ++ s)
    (by simpa [List.append_assoc] using h)
  obtain ⟨hq, hrs⟩ := encRat_prefix a.2 b.2 r s ht
  exact ⟨Prod.ext hn hq, hrs⟩

private theorem gate_prefix : PrefixInjective LGate.enc := by
  intro a b r s h
  cases a with
  | affine c ts =>
    cases b with
    | max i j => simp [LGate.enc] at h
    | affine c' ts' =>
      have hh : encRat c ++ encBin ts.length ++ ts.flatMap (fun t => encBin t.1 ++ encRat t.2) ++ r =
          encRat c' ++ encBin ts'.length ++ ts'.flatMap (fun t => encBin t.1 ++ encRat t.2) ++ s := by
        simpa [LGate.enc] using h
      obtain ⟨hc, ht⟩ := encRat_prefix c c' _ _ (by simpa [List.append_assoc] using hh)
      obtain ⟨hlen, ht⟩ := encBin_prefix ts.length ts'.length _ _ (by simpa [List.append_assoc] using ht)
      obtain ⟨hts, hrs⟩ := flatMap_prefix _ pair_prefix ts ts' hlen r s ht
      exact ⟨by simp [hc, hts], hrs⟩
  | max i j =>
    cases b with
    | affine c ts => simp [LGate.enc] at h
    | max i' j' =>
      have hh : encBin i ++ encBin j ++ r = encBin i' ++ encBin j' ++ s := by
        simpa [LGate.enc] using h
      obtain ⟨hi, ht⟩ := encBin_prefix i i' _ _ (by simpa [List.append_assoc] using hh)
      obtain ⟨hj, hrs⟩ := encBin_prefix j j' r s ht
      exact ⟨by simp [hi, hj], hrs⟩

theorem solution : Function.Injective LinCircuit.enc := by
  intro a b h
  cases a with
  | mk da ga oa =>
    cases b with
    | mk db gb ob =>
      have hh := h
      dsimp [LinCircuit.enc] at hh
      obtain ⟨hd, ht⟩ := encBin_prefix da db _ _ (by simpa [List.append_assoc] using hh)
      obtain ⟨hgl, ht⟩ := encBin_prefix ga.length gb.length _ _ (by simpa [List.append_assoc] using ht)
      obtain ⟨hg, ht⟩ := flatMap_prefix LGate.enc gate_prefix ga gb hgl _ _
        (by simpa [List.append_assoc] using ht)
      obtain ⟨hol, ht⟩ := encBin_prefix oa.length ob.length _ _ ht
      obtain ⟨ho, _⟩ := flatMap_prefix encBin encBin_prefix oa ob hol [] []
        (by simpa using ht)
      cases hd
      cases hg
      cases ho
      rfl

