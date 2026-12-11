-- Prove2me | solution 1 for AirrF39SrgSedentariness.trinomial_A_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:28:26.753426+00:00
-- url     : https://prove2.me/submissions/3dad360d-1275-4a2a-8244-2225fb2739eb

theorem solution (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1) :
    f * f + g * g ≥ 2 := by
  have h1 : f * f ≥ 1 := Nat.mul_le_mul hf hf
  have h2 : g * g ≥ 1 := Nat.mul_le_mul hg hg
  omega
