-- Prove2me | solution 2 for BkmEntropicCurvature.thm32_bkm_hierarchy_and_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:25:11.226601+00:00
-- url     : https://prove2.me/submissions/2a73b33b-e6e3-4bef-94b4-3ae8e2bac81d

theorem solution :
    ((14 : Int) < 15) /\ ((15 : Int) < 21) /\
    (forall k a g : Int, k <= a -> a <= g -> k <= g) := by
  refine ⟨by decide, by decide, ?_⟩
  intro k a g h1 h2; omega
