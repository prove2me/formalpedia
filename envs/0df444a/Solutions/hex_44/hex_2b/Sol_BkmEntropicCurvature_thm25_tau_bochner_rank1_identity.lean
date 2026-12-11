-- Prove2me | solution 1 for BkmEntropicCurvature.thm25_tau_bochner_rank1_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:22:42.13278+00:00
-- url     : https://prove2.me/submissions/5e9b494c-eaad-46a9-83f6-d688254fbdc6

import Mathlib

theorem solution (tau w : Int) :
    let den := 1 + tau * tau * w * w
    let re_prod := 1 * 1 - (tau * w) * (-tau * w)
    let im_prod := 1 * (-tau * w) + (tau * w) * 1
    (re_prod = den) /\ (im_prod = 0) := by
  intro den re_prod im_prod
  constructor <;> simp only [den, re_prod, im_prod] <;> ring
