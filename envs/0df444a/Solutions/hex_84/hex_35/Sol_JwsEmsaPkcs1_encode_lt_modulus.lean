-- Prove2me | solution 1 for JwsEmsaPkcs1.encode_lt_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:12:29.031179+00:00
-- url     : https://prove2.me/submissions/3ce6cb71-3376-4969-85b3-524a1515bc51

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

theorem foldl_os2ip (a : ℕ) (B : List UInt8) :
    B.foldl (fun acc b => acc * 256 + b.toNat) a = a * 256 ^ B.length + os2ip B := by
  induction B generalizing a with
  | nil => simp [os2ip]
  | cons b B ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    have : os2ip (b :: B) = b.toNat * 256 ^ B.length + os2ip B := by
      unfold os2ip
      simp only [List.foldl_cons]
      rw [ih]; simp [os2ip]
    rw [this]; ring

theorem os2ip_append (A B : List UInt8) :
    os2ip (A ++ B) = os2ip A * 256 ^ B.length + os2ip B := by
  unfold os2ip
  rw [List.foldl_append, foldl_os2ip]; rfl

theorem os2ip_lt (X : List UInt8) : os2ip X < 256 ^ X.length := by
  induction X using List.reverseRecOn with
  | nil => simp [os2ip]
  | append_singleton A b ih =>
    rw [os2ip_append]
    have hb : b.toNat < 256 := b.toNat_lt
    have : os2ip [b] = b.toNat := by simp [os2ip]
    rw [this]; simp only [List.length_append, List.length_singleton, pow_succ]
    nlinarith

theorem os2ip_nil_cons_zero (X : List UInt8) : os2ip ((0 : UInt8) :: X) = os2ip X := by
  have := os2ip_append [(0 : UInt8)] X
  simpa [os2ip] using this

theorem encode_head (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) :
    EM.length = emLen ∧ ∃ rest, EM = (0x00 : UInt8) :: rest := by
  unfold encode encodeDigest at h
  by_cases h1 : tooLong M = true
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : emLen < (pfx ++ Hash M).length + 11
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, _, rfl⟩
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      simp only [List.length_append] at h2
      omega

end JwsEmsaPkcs1

open JwsEmsaPkcs1

theorem solution (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) (n : ℕ) (hn : 256 ^ (emLen - 1) ≤ n) :
    os2ip EM < n := by
  obtain ⟨hlen, rest, hrest⟩ := encode_head Hash tooLong pfx M emLen EM h
  have hl : rest.length = emLen - 1 := by
    rw [hrest] at hlen; simp at hlen; omega
  have := os2ip_lt rest
  rw [hrest, os2ip_nil_cons_zero]
  rw [hl] at this
  exact lt_of_lt_of_le this hn
