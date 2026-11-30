-- Prove2me | solution 1 for GlobalTheory.LocM.LocB.pi_secOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:40.760039+00:00
-- url     : https://prove2.me/submissions/3ed35a52-1f2a-4075-ae10-1b5596d279df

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
variable [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (B : ∀ v, BoundaryLocalData.LocB D (L v)) (α : ℕ → 𝓞 D.host.E)
  (hα : ∀ v, (B v).alp = α)
namespace GlobalTheory.LocM
namespace LocB
theorem _root_.solution {F : (Loc.pi L).Sh (Loc.pi L).Xm} (φ : (Loc.pi L).GIso (LocB.pi B α hα).oX F)
    (v : ι) :
    (LocB.pi B α hα).secOf φ v = (B v).secOf (φ v) := rfl
end LocB
end GlobalTheory.LocM
