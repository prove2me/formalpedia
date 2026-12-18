-- Prove2me | solution 1 for JwsEmsaPkcs1.encode_injective_digest
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:14:39.131957+00:00
-- url     : https://prove2.me/submissions/0de7c10c-e7f1-4ea2-8977-0dc7fdd30be7

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

theorem replicate_ff_inj (a b : ℕ) (x y : List UInt8)
    (h : List.replicate a (0xff : UInt8) ++ (0x00 :: x) = List.replicate b (0xff : UInt8) ++ (0x00 :: y)) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih b h
      exact ⟨by omega, this.2⟩

theorem encodeDigest_inj (pfx H1 H2 : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h1 : encodeDigest pfx H1 emLen = some EM) (h2 : encodeDigest pfx H2 emLen = some EM) :
    H1 = H2 := by
  unfold encodeDigest at h1 h2
  by_cases c1 : emLen < (pfx ++ H1).length + 11
  · rw [if_pos c1] at h1; cases h1
  by_cases c2 : emLen < (pfx ++ H2).length + 11
  · rw [if_pos c2] at h2; cases h2
  rw [if_neg c1] at h1
  rw [if_neg c2] at h2
  simp only [Option.some.injEq] at h1 h2
  have := h1.trans h2.symm
  have h' := replicate_ff_inj _ _ _ _ (by simpa [List.append_assoc] using this)
  exact List.append_cancel_left h'.2

theorem encode_digest_inj (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M1 M2 : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h1 : encode Hash tooLong pfx M1 emLen = some EM)
    (h2 : encode Hash tooLong pfx M2 emLen = some EM) : Hash M1 = Hash M2 := by
  unfold encode at h1 h2
  by_cases a1 : tooLong M1 = true
  · simp [a1] at h1
  by_cases a2 : tooLong M2 = true
  · simp [a2] at h2
  simp only [a1, a2, if_false, Bool.false_eq_true] at h1 h2
  exact encodeDigest_inj _ _ _ _ _ h1 h2

end JwsEmsaPkcs1

open JwsEmsaPkcs1

theorem solution (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M1 M2 : List UInt8) (emLen : ℕ) (EM1 EM2 : List UInt8)
    (h1 : encode Hash tooLong pfx M1 emLen = some EM1)
    (h2 : encode Hash tooLong pfx M2 emLen = some EM2) (hne : Hash M1 ≠ Hash M2) :
    EM1 ≠ EM2 := by
  intro heq
  subst heq
  exact hne (encode_digest_inj Hash tooLong pfx M1 M2 emLen EM1 h1 h2)
