-- Prove2me | solution 1 for QMomentMatch.FirstBound.remark_2_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:12.539945+00:00
-- url     : https://prove2.me/submissions/d8762c06-84ae-4a70-859b-3a19d0c60d7f

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_63.hex_0a.Def_QMomentMatch_FirstBound_Basic
import Definitions.hex_4a.hex_da.Def_QMomentMatch_FirstBound_InducedDist

open QAlgorithms QMomentMatch.FirstBound

theorem solution (A N : ℕ) [NeZero N] (hA : 1 ≤ A) (X : Fin (A + 1) → ℝ)
    (hX : IsPosFreqStat X) (W : Type*) [Fintype W] [DecidableEq W] (T : ℕ)
    (alg : QueryAlg (Fin N) (ZMod N) W T) (out : (Fin N × ZMod N) × W → Bool) :
    probAccept (inducedDist X N) alg out =
      prodExp (meanOne X) fun z : Fin (N / 2) → Fin (A + 1) => hAcc alg out z := by
  simp only [hAcc, probAccept, inducedDist, prodExp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
