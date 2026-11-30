-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.mz_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:22:06.465435+00:00
-- url     : https://prove2.me/submissions/8c13a889-1a95-420f-8a44-7110e714ffef

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution {U V : Matrix ι ι ℤ} (h : U * V = 1) : mz U * mz V = 1 := by
  have h' := congrArg (Int.castRingHom ℝ).mapMatrix h
  rwa [map_mul, map_one] at h'
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
