-- Prove2me | solution 2 for BkmEntropicCurvature.thm25_tau_bochner_rank1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:23:19.5652+00:00
-- url     : https://prove2.me/submissions/5b4abf33-82a0-4b63-b144-5ec85225ab18

theorem solution (tau w : Int) :
    let den := 1 + tau * tau * w * w
    let re_prod := 1 * 1 - (tau * w) * (-tau * w)
    let im_prod := 1 * (-tau * w) + (tau * w) * 1
    (re_prod = den) /\ (im_prod = 0) := by
  refine ⟨by grind, by grind⟩
