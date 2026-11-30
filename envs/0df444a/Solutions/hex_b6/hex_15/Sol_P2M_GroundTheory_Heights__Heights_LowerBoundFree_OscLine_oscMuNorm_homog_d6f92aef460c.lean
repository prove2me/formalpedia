-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_homog_d6f92aef460c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:19.208097+00:00
-- url     : https://prove2.me/submissions/aef2aecd-b119-494b-b7d6-257fb9205e54

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
import Theorems.hex_ef.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_smul_e3c7aef60b72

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
theorem _root_.solution : IsHomogOfDeg (ι := PBlk 2) (fun _ => -1) oscMuNorm := by
  intro c z hc
  have hρ := oscRho_smul c hc z
  have hc0 : 0 < ‖c ()‖ := norm_pos_iff.mpr (hc ())
  simp only [oscMuNorm, hρ, Finset.univ_unique, Finset.prod_singleton, zpow_neg, zpow_one]
  simp only [torusSmul, norm_mul]
  have : (‖c ()‖ * ‖z ⟨(), 0⟩‖) ^ 2 + oscRho z * (‖c ()‖ * ‖z ⟨(), 1⟩‖) ^ 2 =
      ‖c ()‖ ^ 2 * (‖z ⟨(), 0⟩‖ ^ 2 + oscRho z * ‖z ⟨(), 1⟩‖ ^ 2) := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hc0.le]
  field_simp
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
