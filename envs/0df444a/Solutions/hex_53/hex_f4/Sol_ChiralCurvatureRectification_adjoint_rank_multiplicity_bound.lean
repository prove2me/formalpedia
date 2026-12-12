-- Prove2me | solution 1 for ChiralCurvatureRectification.adjoint_rank_multiplicity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:15:45.934577+00:00
-- url     : https://prove2.me/submissions/d17a8f25-11e0-42ad-8c6d-8ffd2ef248dc

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_6c.hex_be.Thm_ChiralCurvatureRectification_natSum_le_natSumSq

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (N : Nat) (ms : List Nat)
    (hpart : natSum ms = N) (hN : N ≥ 2) :
    (N * N - natSumSq ms ≤ N * N - N) ∧
    (N * N - (1 * 1 + (N - 1) * (N - 1)) = 2 * (N - 1)) := by
  constructor
  · have hle := natSum_le_natSumSq ms
    omega
  · cases N with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m =>
        -- N = m + 2, N - 1 = m + 1
        simp only [Nat.add_sub_cancel]
        grind
