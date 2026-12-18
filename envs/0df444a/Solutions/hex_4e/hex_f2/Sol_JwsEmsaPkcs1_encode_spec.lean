-- Prove2me | solution 1 for JwsEmsaPkcs1.encode_spec
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:10:18.916484+00:00
-- url     : https://prove2.me/submissions/2da95c9d-165d-4bc0-adbf-5da87af3a839

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

end JwsEmsaPkcs1

open JwsEmsaPkcs1

theorem solution (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (hLen : ℕ) (hH : ∀ M, (Hash M).length = hLen)
    (M : List UInt8) (emLen : ℕ) (EM : List UInt8)
    (h : encode Hash tooLong pfx M emLen = some EM) :
    EM.length = emLen ∧ pfx.length + hLen + 11 ≤ emLen ∧
    8 ≤ emLen - (pfx.length + hLen) - 3 ∧
    EM = [0x00, 0x01] ++ List.replicate (emLen - (pfx.length + hLen) - 3) (0xff : UInt8)
      ++ [0x00] ++ (pfx ++ Hash M) := by
  unfold encode encodeDigest at h
  by_cases h1 : tooLong M = true
  · simp [h1] at h
  · simp only [h1, if_false, Bool.false_eq_true] at h
    by_cases h2 : emLen < (pfx ++ Hash M).length + 11
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      simp only [Option.some.injEq] at h
      have hl : (pfx ++ Hash M).length = pfx.length + hLen := by simp [hH]
      rw [hl] at h h2
      have h3 : pfx.length + hLen + 11 ≤ emLen := by omega
      subst h
      refine ⟨?_, h3, by omega, ?_⟩
      · simp [hl]; omega
      · rfl
