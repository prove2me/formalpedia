-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.pi_secJet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:27:36.315134+00:00
-- url     : https://prove2.me/submissions/eba05732-0514-4f8b-90e4-6f0028701a60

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
theorem _root_.solution (v : ι) (y : (L v).Pt (L v).Xm) (La : (Loc.pi L).Unim) (n DF : ℕ)
    (sg : (L v).At y (La v) n → (L v).Th y (La v) n) :
    (Loc.pi L).secJet ⟨v, y⟩ La n DF sg = (L v).secJet y (La v) n DF sg := rfl
end Loc
end GlobalTheory.LocM
