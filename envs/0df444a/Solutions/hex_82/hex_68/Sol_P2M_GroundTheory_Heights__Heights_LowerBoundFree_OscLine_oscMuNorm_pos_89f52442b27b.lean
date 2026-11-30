-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscMuNorm_pos_89f52442b27b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:30.295524+00:00
-- url     : https://prove2.me/submissions/bd26bb5f-512b-4182-8722-8f1c2c98ab16

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
import Theorems.hex_95.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLine_oscRho_pos_854b5ab8933d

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
theorem _root_.solution {z : (Σ _ : Unit, Fin 2) → ℂ} (hz : ∃ i, z ⟨(), i⟩ ≠ 0) : 0 < oscMuNorm z := by
  obtain ⟨i, hi⟩ := hz
  have hρ := oscRho_pos z
  have hs : 0 < ‖z ⟨(), 0⟩‖ ^ 2 + oscRho z * ‖z ⟨(), 1⟩‖ ^ 2 := by
    fin_cases i
    · have : 0 < ‖z ⟨(), 0⟩‖ ^ 2 := by positivity
      positivity
    · have : 0 < ‖z ⟨(), 1⟩‖ ^ 2 := by positivity
      positivity
  exact div_pos (Real.sqrt_pos.mpr hρ) (Real.sqrt_pos.mpr hs)
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLine
