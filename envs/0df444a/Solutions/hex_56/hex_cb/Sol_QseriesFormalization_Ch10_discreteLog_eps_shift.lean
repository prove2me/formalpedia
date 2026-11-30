-- Prove2me | solution 1 for QseriesFormalization.Ch10.discreteLog_eps_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:52:08.762689+00:00
-- url     : https://prove2.me/submissions/8a5e6795-75d4-4d32-a5e1-189b24fef78d

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution :
    ∀ p : ZMod 2 × ZMod 2, p ≠ (0, 0) →
      discreteLog (p.1 + p.2, p.1) = discreteLog p + 1 := by
  rintro ⟨a, b⟩ h
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  all_goals decide
end QseriesFormalization.Ch10
