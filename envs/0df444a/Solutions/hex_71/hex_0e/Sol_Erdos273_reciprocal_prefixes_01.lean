-- Prove2me | solution 1 for Erdos273.reciprocal_prefixes_01
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:14:34.911249+00:00
-- url     : https://prove2.me/submissions/f5fd06c1-636a-4639-8a06-5f5f79a0cc3c

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Erdos273

private theorem takeWhile_sound {xs : List Nat} {x : Nat} {test : Nat → Bool}
    (h : x ∈ xs.takeWhile test) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : test y = true
    · rw [List.takeWhile_cons_of_pos hy] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by simp, hy⟩
      · obtain ⟨hm, ht⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, ht⟩
    · simp [hy] at h

private theorem row_checked {e limit : Nat}
    (h : ¬2^e * 3^limit < bound) (hc : ∀ f : Nat, f < limit → scanAtTwoThree e f = true)
    (f : Nat) : scanAtTwoThree e f = true := by
  by_cases hf : f < limit
  · exact hc f hf
  · have hmon := Nat.mul_le_mul_left (2^e)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_not_gt hf))
    simp [scanAtTwoThree, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem checkedTripleRow {e f limit : Nat}
    (h : ¬2^e * 3^f * 5^limit < certificateBound)
    (hc : ∀ g : Nat, g < limit → tripleCertificate e f g = true)
    (g : Nat) : tripleCertificate e f g = true := by
  by_cases hg : g < limit
  · exact hc g hg
  · have hmon := Nat.mul_le_mul_left (2^e * 3^f)
      (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_of_not_gt hg))
    simp [tripleCertificate, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem joinTriples {e f : Nat} (hc : ∀ g : Nat, tripleCertificate e f g = true) :
    pairCertificate e f = true := by
  change (if 2^e * 3^f < certificateBound then
    checkedScan (trialBases.drop 2) (2^e * 3^f) (sigmaFor 2 e * sigmaFor 3 f)
      (buildDivisors (buildDivisors [1] 2 e) 3 f) else true) = true
  split
  · change (if stopAt 5 (2^e * 3^f) (sigmaFor 2 e * sigmaFor 3 f)
      (buildDivisors (buildDivisors [1] 2 e) 3 f) then true else
      ((List.range 22).takeWhile (fun g => 2^e * 3^f * 5^g < certificateBound)).all
        (fun g => checkedScan (trialBases.drop 3) (2^e * 3^f * 5^g)
          ((sigmaFor 2 e * sigmaFor 3 f) * sigmaFor 5 g)
          (buildDivisors (buildDivisors (buildDivisors [1] 2 e) 3 f) 5 g))) = true
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro g hg
      have ht : 2^e * 3^f * 5^g < certificateBound :=
        of_decide_eq_true (takeWhile_sound hg).2
      simpa [tripleCertificate, ht] using hc g
  · rfl

private theorem widenRowPublic {e limit : Nat}
    (h : ¬2^e * 3^limit < certificateBoundPublic)
    (hc : ∀ f : Nat, f < limit → pairCertificatePublic e f = true)
    (f : Nat) : pairCertificatePublic e f = true := row_checked h hc f

private theorem checked_pair_0_0 : pairCertificatePublic 0 0 = true := by decide +kernel
private theorem checked_pair_0_1 : pairCertificatePublic 0 1 = true := by decide +kernel
private theorem checked_pair_0_2 : pairCertificatePublic 0 2 = true := by decide +kernel
private theorem checked_pair_0_3 : pairCertificatePublic 0 3 = true := by decide +kernel
private theorem checked_pair_0_4 : pairCertificatePublic 0 4 = true := by decide +kernel
private theorem checked_pair_0_5 : pairCertificatePublic 0 5 = true := by decide +kernel
private theorem checked_pair_0_6 : pairCertificatePublic 0 6 = true := by decide +kernel
private theorem checked_pair_0_7 : pairCertificatePublic 0 7 = true := by decide +kernel
private theorem checked_pair_0_8 : pairCertificatePublic 0 8 = true := by decide +kernel
private theorem checked_pair_0_9 : pairCertificatePublic 0 9 = true := by decide +kernel
private theorem checked_pair_0_10 : pairCertificatePublic 0 10 = true := by decide +kernel
private theorem checked_pair_0_11 : pairCertificatePublic 0 11 = true := by decide +kernel
private theorem checked_pair_0_12 : pairCertificatePublic 0 12 = true := by decide +kernel
private theorem checked_pair_0_13 : pairCertificatePublic 0 13 = true := by decide +kernel

private theorem checked_row_0 (f : ℕ) : pairCertificatePublic 0 f = true := by
  refine widenRowPublic (limit := 14) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_0_0
  · exact checked_pair_0_1
  · exact checked_pair_0_2
  · exact checked_pair_0_3
  · exact checked_pair_0_4
  · exact checked_pair_0_5
  · exact checked_pair_0_6
  · exact checked_pair_0_7
  · exact checked_pair_0_8
  · exact checked_pair_0_9
  · exact checked_pair_0_10
  · exact checked_pair_0_11
  · exact checked_pair_0_12
  · exact checked_pair_0_13

private theorem checked_pair_1_0 : pairCertificatePublic 1 0 = true := by decide +kernel
private theorem checked_pair_1_1 : pairCertificatePublic 1 1 = true := by decide +kernel
private theorem checked_pair_1_2 : pairCertificatePublic 1 2 = true := by decide +kernel
private theorem checked_pair_1_3 : pairCertificatePublic 1 3 = true := by decide +kernel
private theorem checked_pair_1_4 : pairCertificatePublic 1 4 = true := by decide +kernel
private theorem checked_pair_1_5 : pairCertificatePublic 1 5 = true := by decide +kernel
private theorem checked_pair_1_6 : pairCertificatePublic 1 6 = true := by decide +kernel
private theorem checked_pair_1_7 : pairCertificatePublic 1 7 = true := by decide +kernel
private theorem checked_pair_1_8 : pairCertificatePublic 1 8 = true := by decide +kernel
private theorem checked_pair_1_9 : pairCertificatePublic 1 9 = true := by decide +kernel
private theorem checked_pair_1_10 : pairCertificatePublic 1 10 = true := by decide +kernel
private theorem checked_pair_1_11 : pairCertificatePublic 1 11 = true := by decide +kernel
private theorem checked_pair_1_12 : pairCertificatePublic 1 12 = true := by decide +kernel
private theorem checked_pair_1_13 : pairCertificatePublic 1 13 = true := by decide +kernel

private theorem checked_row_1 (f : ℕ) : pairCertificatePublic 1 f = true := by
  refine widenRowPublic (limit := 14) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_1_0
  · exact checked_pair_1_1
  · exact checked_pair_1_2
  · exact checked_pair_1_3
  · exact checked_pair_1_4
  · exact checked_pair_1_5
  · exact checked_pair_1_6
  · exact checked_pair_1_7
  · exact checked_pair_1_8
  · exact checked_pair_1_9
  · exact checked_pair_1_10
  · exact checked_pair_1_11
  · exact checked_pair_1_12
  · exact checked_pair_1_13

private theorem checked_pair_2_0 : pairCertificatePublic 2 0 = true := by decide +kernel

private theorem checked_pair_2_1 : pairCertificatePublic 2 1 = true := by decide +kernel

private theorem checked_triple_2_2_0 : tripleCertificate 2 2 0 = true := by decide +kernel

private theorem checked_triple_2_2_1 : tripleCertificate 2 2 1 = true := by decide +kernel

private theorem checked_triple_2_2_2 : tripleCertificate 2 2 2 = true := by decide +kernel

private theorem checked_triple_2_2_3 : tripleCertificate 2 2 3 = true := by decide +kernel

private theorem checked_triple_2_2_4 : tripleCertificate 2 2 4 = true := by decide +kernel

private theorem checked_triple_2_2_5 : tripleCertificate 2 2 5 = true := by decide +kernel

private theorem checked_triple_2_2_6 : tripleCertificate 2 2 6 = true := by decide +kernel

private theorem checked_triple_2_2_7 : tripleCertificate 2 2 7 = true := by decide +kernel

private theorem checked_pair_2_2 : pairCertificatePublic 2 2 = true := by
  apply joinTriples
  intro g
  refine checkedTripleRow (limit := 8) (by decide +kernel) ?_ g
  intro x hx
  interval_cases x
  · exact checked_triple_2_2_0
  · exact checked_triple_2_2_1
  · exact checked_triple_2_2_2
  · exact checked_triple_2_2_3
  · exact checked_triple_2_2_4
  · exact checked_triple_2_2_5
  · exact checked_triple_2_2_6
  · exact checked_triple_2_2_7

end Erdos273

open Erdos273

theorem solution :
    (∀ f : ℕ, pairCertificatePublic 0 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 1 f = true) ∧
    (pairCertificatePublic 2 0 = true) ∧
    (pairCertificatePublic 2 1 = true) ∧
    (pairCertificatePublic 2 2 = true) :=
  ⟨Erdos273.checked_row_0, Erdos273.checked_row_1, Erdos273.checked_pair_2_0, Erdos273.checked_pair_2_1, Erdos273.checked_pair_2_2⟩
