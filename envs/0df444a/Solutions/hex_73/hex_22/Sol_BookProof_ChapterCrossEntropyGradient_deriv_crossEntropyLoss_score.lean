-- Prove2me | solution 1 for BookProof.ChapterCrossEntropyGradient.deriv_crossEntropyLoss_score
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T23:45:37.189135+00:00
-- url     : https://prove2.me/submissions/5e8222e6-3595-4f5d-abd9-9098616d35a6

-- Generated from ChapterCrossEntropyGradient.lean — solution of BookProof.ChapterCrossEntropyGradient.deriv_crossEntropyLoss_score
import Mathlib
import Definitions.hex_17.hex_e7.Def_ChapterCrossEntropyGradient
import Theorems.hex_b4.hex_4d.Thm_BookProof_ChapterCrossEntropyGradient_hasDerivAt_crossEntropyLoss_score
import Definitions.hex_84.hex_39.Def_ChapterSoftmaxJacobian
open BookProof.ChapterSoftmaxJacobian
open BookProof.ChapterCrossEntropyGradient



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (beta : ℝ) (s : Fin m → ℝ) (y i : Fin m) :
    deriv (fun t : ℝ => crossEntropyLoss beta (scorePerturb s i t) y) 0
      = crossEntropyGradient beta s y i := (hasDerivAt_crossEntropyLoss_score beta s y i).deriv
