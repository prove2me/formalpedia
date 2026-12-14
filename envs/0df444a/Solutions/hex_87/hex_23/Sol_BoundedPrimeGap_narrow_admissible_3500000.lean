-- Prove2me | solution 1 for BoundedPrimeGap.narrow_admissible_3500000
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:47:40.95872+00:00
-- url     : https://prove2.me/submissions/07bac8f7-b959-465c-9ddc-c4526fca70ca
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Theorems.hex_a9.hex_86.Thm_BoundedPrimeGap_pi_70m_sub_pi_3_5m_gt


open scoped Nat.Prime

set_option maxRecDepth 10000

open BoundedPrimeGap

/-- Zhang (Annals 179, 2014), proof of (1.5): an admissible tuple of size
    k = 3.5 × 10^6 with diameter at most 7 × 10^7.

    Construction (Zhang §4): take the k primes immediately above k. Writing
    pk = π(k), set h(i) = nth Prime (pk + 1 + i) for i : Fin k. The numerical
    input pi_70m_sub_pi_3_5m_gt guarantees π(k) + k < π(7 × 10^7), hence every
    h(i) is one of the primes ≤ 7 × 10^7.

    Admissibility: for p ≤ k every h(i) is a prime > k ≥ p, so p ∤ h(i) and
    0 ∉ image (h mod p); for p > k the domain Fin k is too small to surject
    onto ZMod p.

    Diameter: h is strictly increasing, so every difference h(j) - h(i) is
    at most h(k-1) ≤ 7 × 10^7. -/
theorem solution :
    ∃ h : Fin 3500000 → ℕ, IsAdmissible h ∧ diameter h ≤ 70000000 := by
  let k := 3500000
  let N := 70000000
  let pk := Nat.primeCounting k
  let pN := Nat.primeCounting N
  have hpi : k < pN - pk := by
    simpa [k, N, pk, pN] using pi_70m_sub_pi_3_5m_gt
  have hbound : pk + k + 1 ≤ pN := by omega
  let h : Fin k → ℕ := fun i => Nat.nth Nat.Prime (pk + 1 + i.val)
  refine ⟨h, ?_, ?_⟩
  · have hmono : StrictMono h := by
      intro i j hij
      dsimp [h]
      apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
      omega
    refine ⟨hmono, ?_⟩
    intro p hp pSurj
    by_cases hp_le : p ≤ k
    · have hnotzero : ∀ i : Fin k, (h i : ZMod p) ≠ 0 := by
        intro i hz
        have hdvd : p ∣ h i := (ZMod.natCast_eq_zero_iff (h i) p).mp hz
        have hpr : Nat.Prime (Nat.nth Nat.Prime (pk + 1 + i.val)) :=
          Nat.prime_nth_prime (pk + 1 + i.val)
        have heq : h i = p := (hpr.dvd_iff_eq hp.ne_one).mp hdvd
        have hgt : k < h i := by
          dsimp [h]
          rw [← Nat.succ_le_iff]
          rw [← Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
          change pk ≤ pk + 1 + i.val
          omega
        omega
      obtain ⟨i, hi⟩ := pSurj 0
      exact hnotzero i hi
    · have hkltp : k < p := by omega
      letI : NeZero p := ⟨hp.ne_zero⟩
      have hcard := Fintype.card_le_of_surjective (fun i : Fin k => (h i : ZMod p)) pSurj
      simp [ZMod.card] at hcard
      omega
  · unfold diameter
    have hbddAbove : BddAbove (Set.range h) := (Set.finite_range h).bddAbove
    have hleN : ∀ i : Fin k, h i ≤ N := by
      intro i
      dsimp [h]
      have hidx : pk + 1 + i.val < Nat.primeCounting N := by
        have hi_le : i.val < k := i.isLt
        omega
      have hlt : Nat.nth Nat.Prime (pk + 1 + i.val) < N + 1 := by
        rw [← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime]
        simpa [pN, Nat.primeCounting, Nat.primeCounting'] using hidx
      omega
    have hsSup : sSup (Set.range h) ≤ N := by
      apply csSup_le
      · exact ⟨h 0, ⟨0, rfl⟩⟩
      · intro y hy
        rcases hy with ⟨i, rfl⟩
        exact hleN i
    have hsInf_nonneg : 0 ≤ sInf (Set.range h) := by
      apply le_csInf
      · exact Set.range_nonempty h
      · intro y hy
        exact Nat.zero_le y
    omega

