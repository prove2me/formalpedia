-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.bs_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:29:53.107419+00:00
-- url     : https://prove2.me/submissions/edfbafe9-9999-49df-b16c-8cadb23474e8

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution (L : ι → ModuliIntegralCharts.Loc D r j p) (b : Option ℕ) :
    ModuliIntegralCharts.bs (Loc.pi L) b = fun v => ModuliIntegralCharts.bs (L v) b := by
  cases b <;> rfl
end Loc
end GlobalTheory.LocM
