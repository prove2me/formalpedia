-- Prove2me | solution 1 for PvsNP.PureTwoScan.first_scheduled_acceptance_and_total_payload
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T07:37:04.053773+00:00
-- url     : https://prove2.me/submissions/7a63f300-b4e3-4012-8374-ba9f717737ab

import Definitions.hex_17.hex_0a.Def_PvsNP_PureTwoScan

set_option autoImplicit false

open PvsNP.PureTwoScan

namespace PvsNP.PureTwoScan

private theorem pureLength_succ (a : ℕ) : pureLength a + 1 = 2^a := by
  unfold pureLength
  have positive : 0 < 2^a := Nat.two_pow_pos _
  omega

private theorem pureLength_strict : StrictMono pureLength := by
  intro a b earlier
  have power : (2 : ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) earlier
  have sizeA := pureLength_succ a
  have sizeB := pureLength_succ b
  omega

private theorem pureLength_fits (a limit : ℕ) :
    pureLength a ≤ limit ↔ a ≤ (limit+1).log2 := by
  have size := pureLength_succ a
  rw [Nat.le_log2 (by omega : limit+1 ≠ 0)]
  omega

private theorem anchor_has_exponent {probe : ℕ → Option (List Bool)} (valid : ValidProbe probe)
    {n : ℕ} {w : List Bool} (anchor : probe n = some w) : ∃ a, pureLength a = n := by
  obtain ⟨a, power⟩ := (valid n w anchor).2
  exact ⟨a, by have size := pureLength_succ a; omega⟩

private def firstExponent (probe : ℕ → Option (List Bool)) (accept : List Bool → Bool) (limit : ℕ) : Option ℕ :=
  (List.range ((limit+1).log2+1)).find? fun a => (probe (pureLength a)).any accept

private theorem find_cached (query : ℕ → Option (List Bool)) (accept : List Bool → Bool)
    (candidates : List ℕ) :
    (candidates.findSome? fun a => (query a).filter accept) =
      (candidates.find? fun a => (query a).any accept).bind query := by
  induction candidates with
  | nil => rfl
  | cons a later ih =>
    cases result : query a with
    | none => simpa [List.findSome?, List.find?, result] using ih
    | some w =>
      cases verdict : accept w with
      | false => simpa [List.findSome?, List.find?, Option.filter, result, verdict] using ih
      | true => simp [List.findSome?, List.find?, Option.filter, result, verdict]

private theorem firstHit_eq (probe : ℕ → Option (List Bool)) (accept : List Bool → Bool) (limit : ℕ) :
    firstHit probe accept limit = (firstExponent probe accept limit).bind fun a => probe (pureLength a) :=
  find_cached (fun a => probe (pureLength a)) accept _

private theorem exponent_probes {probe : ℕ → Option (List Bool)} {accept : List Bool → Bool} {limit a : ℕ}
    (found : firstExponent probe accept limit = some a) :
    pureLength a ≤ limit ∧ (probe (pureLength a)).any accept = true ∧
      ∀ b < a, (probe (pureLength b)).any accept = false := by
  obtain ⟨hits, inRange, earlier⟩ := List.find?_range_eq_some.mp found
  exact ⟨(pureLength_fits a limit).mpr (Nat.lt_succ_iff.mp (List.mem_range.mp inRange)),
    hits, by simpa using earlier⟩

theorem firstHit_iff (probe : ℕ → Option (List Bool)) (valid : ValidProbe probe) (accept : List Bool → Bool) (limit : ℕ) (v : List Bool) :
    firstHit probe accept limit = some v ↔
      v.length ≤ limit ∧ probe v.length = some v ∧ accept v = true ∧
        ∀ n < v.length, ∀ w, probe n = some w → ¬ accept w = true := by
  constructor
  · intro found
    cases hit : firstExponent probe accept limit with
    | none => simp [firstHit_eq, hit] at found
    | some a =>
      have here : probe (pureLength a) = some v := by simpa [firstHit_eq, hit] using found
      obtain ⟨within, accepted, noEarlier⟩ := exponent_probes hit
      have len := (valid _ _ here).1
      refine ⟨by omega, ⟨len ▸ here, by simpa [here] using accepted, ?_⟩⟩
      intro m before w own yes
      obtain ⟨b, corresponds⟩ := anchor_has_exponent valid own
      have smaller : pureLength b < pureLength a := by omega
      have exponentBefore : b < a := pureLength_strict.lt_iff_lt.mp smaller
      have fail := noEarlier b exponentBefore
      rw [corresponds, own] at fail
      simp [yes] at fail
  · rintro ⟨within, first⟩
    obtain ⟨a, corresponds⟩ := anchor_has_exponent valid first.1
    have chosen : firstExponent probe accept limit = some a := by
      apply List.find?_range_eq_some.mpr
      refine ⟨?_, List.mem_range.mpr (Nat.lt_succ_of_le ((pureLength_fits a limit).mp (by omega))), ?_⟩
      · simp only [corresponds, first.1, Option.any_some, first.2.1]
      · intro b earlier
        cases own : probe (pureLength b) with
        | none => rfl
        | some w =>
          have before := pureLength_strict earlier
          have no := first.2.2 _ (by omega) w own
          cases verdict : accept w with
          | false => simp [verdict]
          | true => exact (no verdict).elim
    simp [firstHit_eq, chosen, corresponds, first.1]

theorem firstHit_none_iff (probe : ℕ → Option (List Bool)) (valid : ValidProbe probe) (accept : List Bool → Bool) (limit : ℕ) :
    firstHit probe accept limit = none ↔
      ∀ n ≤ limit, ∀ v, probe n = some v → accept v = false := by
  constructor
  · intro noHit n within v anchor
    obtain ⟨a, corresponds⟩ := anchor_has_exponent valid anchor
    have allMiss : firstExponent probe accept limit = none := by
      cases chosen : firstExponent probe accept limit with
      | none => rfl
      | some b =>
        have observation := (exponent_probes chosen).2.1
        have noneAt : probe (pureLength b) = none := by simpa [firstHit_eq, chosen] using noHit
        simp [noneAt] at observation
    have noAt := List.find?_range_eq_none.mp allMiss a
      (Nat.lt_succ_of_le ((pureLength_fits a limit).mp (by omega)))
    simpa [corresponds, anchor] using noAt
  · intro missed
    cases result : firstHit probe accept limit with
    | none => rfl
    | some v =>
      obtain ⟨within, first⟩ := (firstHit_iff probe valid accept limit v).mp result
      have impossible := missed v.length within v first.1
      simp [first.2.1] at impossible

private theorem sum_powers (q : ℕ) :
    ((List.range q).map fun a => (2 : ℕ)^a).sum + 1 = 2^q := by
  induction q with
  | zero => rfl
  | succ q hi =>
    simp [List.range_succ, pow_succ]
    omega

/-- Even if every potential anchor is materialized, the combined lengths
are bounded by twice the current raw length plus two. -/
theorem total_candidate_payload (limit : ℕ) :
    ((List.range ((limit+1).log2+1)).map pureLength).sum ≤ 2*(limit+1) := by
  have pointwise (q : ℕ) :
      ((List.range q).map pureLength).sum ≤ ((List.range q).map fun a => (2 : ℕ)^a).sum := by
    induction q with
    | zero => rfl
    | succ q hi =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have small : pureLength q ≤ 2^q := Nat.sub_le _ _
      exact Nat.add_le_add hi small
  have geometric := sum_powers ((limit+1).log2+1)
  have peak : 2^((limit+1).log2) ≤ limit+1 := Nat.log2_self_le (by omega)
  rw [pow_succ] at geometric
  have count := pointwise ((limit+1).log2+1)
  omega

end PvsNP.PureTwoScan

theorem solution (probe : ℕ → Option (List Bool)) (valid : ValidProbe probe)
    (accept : List Bool → Bool) (limit : ℕ) :
    (∀ v, firstHit probe accept limit = some v ↔
      v.length ≤ limit ∧ probe v.length = some v ∧ accept v = true ∧
        ∀ n < v.length, ∀ w, probe n = some w → ¬ accept w = true) ∧
    (firstHit probe accept limit = none ↔
      ∀ n ≤ limit, ∀ v, probe n = some v → accept v = false) ∧
    ((List.range ((limit+1).log2+1)).map pureLength).sum ≤ 2*(limit+1)
  := ⟨PvsNP.PureTwoScan.firstHit_iff probe valid accept limit,
      PvsNP.PureTwoScan.firstHit_none_iff probe valid accept limit,
      PvsNP.PureTwoScan.total_candidate_payload limit⟩

#print axioms solution
