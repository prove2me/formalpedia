-- Prove2me | solution 1 for DenseClusteringDyadicV3.decay_domain_subspace_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:48:09.694022+00:00
-- url     : https://prove2.me/submissions/66a9ddf8-048a-4bec-9464-1e753499ee2d

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution
    (u v w p Cu Cv s : Int)
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hs : 0 ≤ s)
    (htri : w ≤ u + v) (hu : u ≤ Cu * p) (hv : v ≤ Cv * p) :
    (w ≤ (Cu + Cv) * p) ∧ (s * u ≤ (s * Cu) * p) ∧ (0 ≤ Cu + Cv) ∧ (0 ≤ s * Cu) := by
  refine ⟨?_, ?_, by omega, Int.mul_nonneg hs hCu⟩
  · have : (Cu + Cv) * p = Cu * p + Cv * p := by grind
    omega
  · have hmul : s * u ≤ s * (Cu * p) := Int.mul_le_mul_of_nonneg_left hu hs
    have hassoc : s * (Cu * p) = (s * Cu) * p := by grind
    omega
