-- Prove2me | solution 1 for O3.guardedControllerCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:57:05.023806+00:00
-- url     : https://prove2.me/submissions/dd3d33a9-96e8-4134-a356-0fa1d9b869f1

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
import Theorems.hex_33.hex_91.Thm_O3_exists_controllerCaps
import Theorems.hex_7b.hex_27.Thm_O3_guardedControllerWithCaps

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution
    (oracle : PairOracle d) (gradientSize : Vec d → ℝ)
    (routine : TrialRoutine d) (cfg : ControllerConfig) (L R : ℝ)
    (hM : 0 < cfg.initialScale) (hG : 0 < cfg.gradientSizeAtStart)
    (hR : 0 ≤ R)
    (hvalid : ∀ state,
      TrialValid oracle gradientSize cfg.eps L R
        (state.scale cfg) (state.radius cfg) (currentTrial routine cfg state)) :
    ∃ fuel finish,
      runController routine cfg fuel (initialControllerState cfg) = .success finish ∧
      finish.Accounting cfg ∧
      finish.HistoryAccounting cfg ∧
      ∃ terminalReport ∈ finish.history,
        WasQueried terminalReport.observations finish.point ∧
        gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by
  obtain ⟨caps⟩ := exists_controllerCaps cfg L R hM hG hR
  exact guardedControllerWithCaps oracle gradientSize routine cfg L R caps
    (fun state _ _ ↦ hvalid state)
end O3
