-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_norm_le_sqrt_365833959e3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:08.985691+00:00
-- url     : https://prove2.me/submissions/27358836-1a38-43a6-9b7f-9db51a06cbaf

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {D : ℕ} (u : Fin D → ℂ) : ‖u‖ ≤ Real.sqrt (localShellSq u) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    have h : ‖u i‖ ^ 2 ≤ localShellSq u :=
      Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg _)] using Real.abs_le_sqrt h
end GroundTheory.Heights₂.Heights.EffectiveHS
