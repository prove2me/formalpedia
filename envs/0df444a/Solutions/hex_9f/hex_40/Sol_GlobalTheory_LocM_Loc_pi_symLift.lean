-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.pi_symLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:27:43.899131+00:00
-- url     : https://prove2.me/submissions/0e520b7e-8135-4704-94ff-4ee0e2f506b2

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
variable (L : ι → ModuliIntegralCharts.Loc D r j p)
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution (v : ι) (y : (L v).Pt (L v).Xm) (La : (Loc.pi L).Unim) (n : ℕ)
    (sg : (L v).At y (La v) n → (L v).Th y (La v) n) :
    (Loc.pi L).SymLift ⟨v, y⟩ La n sg ↔ (L v).SymLift y (La v) n sg := Iff.rfl
end Loc
end GlobalTheory.LocM
