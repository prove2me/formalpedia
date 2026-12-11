-- Prove2me | solution 1 for SchmidtHolonomyMatching.T18_takagi_fixed_vector_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:36:33.289321+00:00
-- url     : https://prove2.me/submissions/5980a965-08d1-4e03-b78f-55ff704407d0

import Mathlib.Tactic

theorem solution (a v : Int) (ha : a * a = 1) :
    a * (v + a * v) = v + a * v := by
  calc a * (v + a * v) = a * v + (a * a) * v := by ring
    _ = v + a * v := by rw [ha]; ring
