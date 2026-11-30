-- Prove2me | solution 1 for O3.controllerNext_wellFounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:36.118809+00:00
-- url     : https://prove2.me/submissions/286d8eef-9b0e-42a0-8063-22b0a8f507f7

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Theorems.hex_e2.hex_79.Thm_O3_controllerNext_rank_lt

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (caps : ControllerCaps cfg L R)
    (hvalid : ∀ state,
      state.scaleEpoch ≤ caps.scaleCap →
      state.radiusLevel ≤ caps.radiusCap →
      TrialValid oracle gradientSize cfg.eps L R
        (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state)) :
    WellFounded (fun state' state : ControllerState d =>
      state.scaleEpoch ≤ caps.scaleCap ∧
      state.radiusLevel ≤ caps.radiusCap ∧
      ControllerNext routine cfg state' state) := by
  apply Subrelation.wf ?_ (measure (controllerRank caps)).wf
  intro state' state h
  exact controllerNext_rank_lt oracle gradientSize routine cfg L R caps
    h.1 h.2.1 (hvalid state h.1 h.2.1) h.2.2
end O3
