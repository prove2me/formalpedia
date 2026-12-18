-- Prove2me | solution 1 for HmacKeyNorm.hs_normalize_length
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:46:53.988315+00:00
-- url     : https://prove2.me/submissions/9624ff72-1cdf-4bbf-b7b4-335022236186

import Mathlib
import Definitions.hex_cf.hex_50.Def_HmacKeyNorm

open HmacKeyNorm

private theorem len_aux {α : Type} (H : List α → List α) (B L : Nat) (z : α)
    (hH : ∀ m, (H m).length = L) (hLB : L ≤ B) (K : List α) :
    (HmacKeyNorm.normalize H B z K).length = B := by
  unfold HmacKeyNorm.normalize
  by_cases h : B < K.length
  · simp [h, hH]; omega
  · simp [h]; omega

theorem solution (H : List UInt8 → List UInt8) (K : List UInt8) :
    ((∀ m, (H m).length = 32) → (HmacKeyNorm.normalize H 64 0 K).length = 64) ∧
    ((∀ m, (H m).length = 48) → (HmacKeyNorm.normalize H 128 0 K).length = 128) ∧
    ((∀ m, (H m).length = 64) → (HmacKeyNorm.normalize H 128 0 K).length = 128) :=
  ⟨fun h => len_aux H 64 32 0 h (by omega) K,
   fun h => len_aux H 128 48 0 h (by omega) K,
   fun h => len_aux H 128 64 0 h (by omega) K⟩
