-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a113572
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:37.23249+00:00
-- url     : https://prove2.me/submissions/6eb5ef24-1d52-4c5b-9443-c0ad7be296c8

import Mathlib
import Definitions.hex_3d.hex_c0.Def_Sublemma_Rem_oeis_a113572

set_option autoImplicit false

open Problem

open Finset Problem

/- Base digits: 1 at the lead, 2 at prime positions, 8 elsewhere; each nonleading digit may get +1. -/
private def dAt (n i : ℕ) : ℕ := if i + 1 = n then 1 else if (n - i).Prime then 2 else 8

private lemma digits_ok {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ) (hS : S ⊆ range (n - 1)) :
    GoodDigits n (∑ i ∈ range n, dAt n i * 10 ^ i + ∑ i ∈ S, 10 ^ i) := by
  let f i := dAt n i + if i ∈ S then 1 else 0
  let L := (List.range n).map f
  have hf (i) : 0 < f i ∧ f i < 10 := by simp only [f, dAt]; split_ifs <;> decide
  have hmem {x} (hx : x ∈ L) : 0 < x ∧ x < 10 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hf i
  have hof (m) : Nat.ofDigits 10 ((List.range m).map f) = ∑ i ∈ range m, f i * 10 ^ i := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Nat.ofDigits_append, sum_range_succ, ih, mul_comm]
  have hval : Nat.ofDigits 10 L = ∑ i ∈ range n, dAt n i * 10 ^ i + ∑ i ∈ S, 10 ^ i := by
    rw [hof]
    simp only [f, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, ← sum_filter]
    congr 2
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hi => ⟨by have := mem_range.mp (hS hi); omega, hi⟩⟩
  rw [GoodDigits, ← hval, Nat.digits_ofDigits 10 (by decide) _ (fun _ h => (hmem h).2)
    (fun h => (hmem (List.getLast_mem h)).1.ne')]
  refine ⟨by simp [L], fun r hr hrn => ?_⟩
  have hget : L.reverse.getD (r - 1) 0 = f (n - r) := by
    rw [List.getD_eq_getElem _ _ (by simp [L]; omega), List.getElem_reverse]
    simp [L, show n - 1 - (r - 1) = n - r by omega]
  rw [hget]
  rcases eq_or_lt_of_le hr with rfl | hr₂
  · have : n - 1 ∉ S := fun h => (mem_range.mp (hS h)).false
    simp [f, dAt, show n - 1 + 1 = n by omega, this]
  · simp only [f, dAt, if_neg (show n - r + 1 ≠ n by omega), show n - (n - r) = r by omega]
    by_cases hp : r.Prime <;> by_cases hs : n - r ∈ S <;>
      simp [hp, hs, hr₂.ne', show 2 ≤ r by omega, Nat.prime_two, Nat.prime_three] <;> decide

/- The v lowest positions give divisibility by 2^v, one bit at a time. -/
private lemma two_lift (v B : ℕ) : ∃ S ⊆ range v, 2 ^ v ∣ B + ∑ i ∈ S, 10 ^ i := by
  induction v with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ v ih =>
    obtain ⟨S, hS, t, ht⟩ := ih
    have hS' : S ⊆ range (v + 1) := hS.trans (range_mono (by omega))
    by_cases he : 2 ∣ t
    · exact ⟨S, hS', by rw [ht, pow_succ]; exact Nat.mul_dvd_mul_left _ he⟩
    have h5 : 5 ^ v % 2 = 1 := Nat.pow_mod 5 v 2 ▸ by simp
    refine ⟨insert v S, insert_subset (by simp) hS', ?_⟩
    rw [sum_insert fun h => (mem_range.mp (hS h)).false, Nat.add_left_comm B, ht,
      show (10 : ℕ) ^ v = 2 ^ v * 5 ^ v by rw [← mul_pow]; rfl, ← Nat.mul_add, pow_succ]
    exact Nat.mul_dvd_mul_left _ (by omega)

/- Optional increments at L consecutive positions reach every residue modulo q coprime to ten:
each new position enlarges the set of reachable residues until it is everything. -/
private lemma odd_cover {q v L : ℕ} (hc : q.Coprime 10) (hL : q - 1 ≤ L) (hq : 0 < q)
    (r : ZMod q) : ∃ S ⊆ range L, ∑ i ∈ S, (10 : ZMod q) ^ (v + i) = r := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  let w (i : ℕ) : ZMod q := 10 ^ (v + i)
  let R (l : ℕ) := (range l).powerset.image fun S => ∑ i ∈ S, w i
  have memR {l a} : a ∈ R l ↔ ∃ S ⊆ range l, ∑ i ∈ S, w i = a := by simp [R]
  have stepR (l) {a} (ha : a ∈ R l) : a + w l ∈ R (l + 1) := by
    obtain ⟨S, hS, rfl⟩ := memR.mp ha
    exact memR.mpr ⟨insert l S, insert_subset (by simp) (hS.trans (range_mono (by omega))),
      by rw [sum_insert fun h => (mem_range.mp (hS h)).false, add_comm]⟩
  have lower (l) : min (l + 1) q ≤ (R l).card := by
    induction l with
    | zero => exact (min_le_left _ _).trans (card_pos.mpr ⟨0, memR.mpr ⟨∅, by simp⟩⟩)
    | succ l ih =>
      have mono : R l ⊆ R (l + 1) := fun a ha => by
        obtain ⟨S, hS, hs⟩ := memR.mp ha
        exact memR.mpr ⟨S, hS.trans (range_mono (by omega)), hs⟩
      by_cases he : R (l + 1) = R l
      · -- No new residue: the old residues contain every multiple of the unit w l.
        obtain ⟨u, hu⟩ : IsUnit (w l) := ((ZMod.isUnit_iff_coprime 10 q).mpr hc.symm).pow _
        have hmul (k : ℕ) : (k : ZMod q) * w l ∈ R l := by
          induction k with
          | zero => simpa using memR.mpr ⟨∅, by simp⟩
          | succ k ih => simpa [he, add_mul] using stepR l ih
        have : R l = univ := eq_univ_of_forall fun y => by
          simpa [hu.symm, mul_assoc] using hmul (y * ↑u⁻¹).val
        simp [he, this, ZMod.card]
      · have := card_lt_card (ssubset_of_subset_of_ne mono (Ne.symm he))
        omega
  have hall : R L = univ := eq_of_subset_of_card_le (subset_univ _) <| by
    simpa [ZMod.card, min_eq_right (show q ≤ L + 1 by omega)] using lower L
  exact memR.mp (hall ▸ mem_univ r)

theorem solution :
    ∀ n : ℕ, 1 ≤ n → (¬ ∃ t, 1 < t ∧ n = 5 * t) → ∃ m, n ∣ m ∧ GoodDigits n m := by
  intro n hn h5
  by_cases hd : 5 ∣ n
  · obtain ⟨t, rfl⟩ := hd
    obtain rfl : t = 1 := by by_contra h; exact h5 ⟨t, by omega, rfl⟩
    exact ⟨12285, by decide, by decide, fun r hr hr' => by interval_cases r <;> decide⟩
  -- Split n = 2^v q: low positions fix the 2-part, positions v.. fix the odd part.
  set v := n.factorization 2
  set q := n / 2 ^ v
  have hq : 0 < q := Nat.ordCompl_pos 2 (by omega)
  have hnq : 2 ^ v * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2q : Nat.Coprime 2 q := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hq10 : q.Coprime 10 := h2q.symm.mul_right <| (Nat.prime_five.coprime_iff_not_dvd.mpr
    fun h => hd (h.trans (Nat.ordCompl_dvd n 2))).symm
  have hv : v + (q - 1) ≤ n - 1 := by
    have := Nat.succ_mul v q ▸ Nat.mul_le_mul_right q (Nat.lt_two_pow_self (n := v))
    have := Nat.le_mul_of_pos_right v hq
    omega
  obtain ⟨S, hS, hS2⟩ := two_lift v (∑ i ∈ range n, dAt n i * 10 ^ i)
  set C := ∑ i ∈ range n, dAt n i * 10 ^ i + ∑ i ∈ S, 10 ^ i
  obtain ⟨A, hA, hAq⟩ := odd_cover (v := v) hq10 le_rfl hq (-(C : ZMod q))
  let T := A.map (addLeftEmbedding v)
  have hdis : Disjoint S T := disjoint_left.mpr fun i hi ht => by
    obtain ⟨j, -, rfl⟩ := mem_map.mp ht
    have := mem_range.mp (hS hi); simp at this
  refine ⟨_, ?_, digits_ok hn (S ∪ T) fun i hi => ?_⟩
  · have : 2 ^ v * q ∣ C + ∑ i ∈ T, 10 ^ i := (h2q.pow_left v).mul_dvd_of_dvd_of_dvd
      (dvd_add hS2 (dvd_sum fun i hi => by
        obtain ⟨j, -, rfl⟩ := mem_map.mp hi
        simpa [pow_add] using dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by norm_num : 2 ∣ 10) v) _))
      ((ZMod.natCast_eq_zero_iff _ _).mp (by
        rw [Nat.cast_add, Nat.cast_sum, sum_map]; simp [hAq]))
    rw [hnq] at this
    rwa [sum_union hdis, ← add_assoc]
  · rcases mem_union.mp hi with h | h
    · have := mem_range.mp (hS h); simp; omega
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp h
      have := mem_range.mp (hA hj); simp; omega
