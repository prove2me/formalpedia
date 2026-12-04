-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.phiSeq_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:54.649221+00:00
-- url     : https://prove2.me/submissions/722a7f87-7bce-4f64-af62-ededf2dcb7e6

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_68.hex_3c.Thm_GroundTheory_PAdicHodge_FrobeniusLift_gaussNorm_phiSeq
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_d1.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (h1 : F.r₀ ≤ ρ) (h2 : ρ < 1) {f : ℤ → K}
    (hf : ConvergesAt f (ρ ^ F.q)) (hf0 : f ≠ 0) : F.phiSeq f ≠ 0 := by
  have hρ : 0 < ρ := F.r₀_pos.trans_le h1
  intro h
  have := gaussNorm_phiSeq h1 h2 hf
  rw [h, gaussNorm_zero] at this
  exact (gaussNorm_pos (by positivity) hf hf0).ne' this.symm
end GroundTheory.PAdicHodge.FrobeniusLift
