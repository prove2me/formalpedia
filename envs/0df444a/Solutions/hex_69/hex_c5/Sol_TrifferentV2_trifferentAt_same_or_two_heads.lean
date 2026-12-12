-- Prove2me | solution 1 for TrifferentV2.trifferentAt_same_or_two_heads
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:32:26.224491+00:00
-- url     : https://prove2.me/submissions/0c81212d-03e6-498a-bae2-6e5a75e71323

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (a b c d e : Sym) (xs ys zs : Word)
    (h1 : c = a ∨ c = b) (h2 : d = a ∨ d = b) (h3 : e = a ∨ e = b)
    (ht : trifferentAt (c :: xs) (d :: ys) (e :: zs) = true) :
    trifferentAt xs ys zs = true := by
  have hhead : isRainbowTriple c d e = false := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      simp [isRainbowTriple]
  simp only [trifferentAt, hhead, Bool.false_or] at ht
  exact ht
