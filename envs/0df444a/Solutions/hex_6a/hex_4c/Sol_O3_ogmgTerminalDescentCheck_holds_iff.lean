-- Prove2me | solution 1 for O3.ogmgTerminalDescentCheck_holds_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:12.851346+00:00
-- url     : https://prove2.me/submissions/6fb9c05b-ec28-4c42-8ec7-c2f428012f64

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_67.hex_e5.Thm_O3_upperModelGuard_holds_iff


set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (cfg : OGMGExecutionConfig d) :
    (ogmgTerminalDescentCheck cfg).Holds ↔
      (ogmgTerminalObservation cfg).value ≤
        (ogmgObservation cfg cfg.horizon).value +
          pairing (ogmgGradient cfg cfg.horizon)
            (ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current) +
          (cfg.M / 2) *
            (lpNorm 2
              (ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current)) ^
              (2 : ℕ) := by
  rw [ogmgTerminalDescentCheck, upperModelGuard_holds_iff]
  rfl
end O3
