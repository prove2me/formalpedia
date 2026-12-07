-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerTerm_neg_d705c3f1920d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:24.032614+00:00
-- url     : https://prove2.me/submissions/b3d21e89-a043-428b-a297-070ed2b64620

import Mathlib
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_5d.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology
open scoped Real UpperHalfPlane ModularForm
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (τ : ℍ) (s : ℝ) (m n : ℤ) :
    τ.im ^ s / ‖((-m : ℤ) : ℂ) * τ + ((-n : ℤ) : ℂ)‖ ^ (2 * s) =
      τ.im ^ s / ‖(m : ℂ) * τ + n‖ ^ (2 * s) := by
  rw [show ((-m : ℤ) : ℂ) * τ + ((-n : ℤ) : ℂ) = -((m : ℂ) * τ + n) by push_cast; ring, norm_neg]
end GroundTheory.Heights₂.Heights.ChowlaSelberg
