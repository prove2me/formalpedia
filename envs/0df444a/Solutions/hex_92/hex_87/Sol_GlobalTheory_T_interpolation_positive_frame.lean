-- Prove2me | solution 1 for GlobalTheory.T.interpolation_positive_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:03.664497+00:00
-- url     : https://prove2.me/submissions/1dbee669-858d-49b5-bef7-59bee61b0c38

import Mathlib
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrame
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationPositiveFrameStatement
import Theorems.hex_15.hex_96.Thm_GlobalTheory_InterpPos_interp_isPosFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {U : Set (ι → ℂ)} {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ}, IsPosFrame U H₀ → IsPosFrame U H → ContDiffOn ℝ ∞ s U → (∀ z ∈ U, s z ∈ Icc (0 : ℝ) 1) → IsPosFrame U (interp H₀ H s) := by
  first | exact @GlobalTheory.InterpPos.interp_isPosFrame | exact GlobalTheory.InterpPos.interp_isPosFrame | (intros; apply GlobalTheory.InterpPos.interp_isPosFrame <;> assumption)
end _root_.GlobalTheory.T
