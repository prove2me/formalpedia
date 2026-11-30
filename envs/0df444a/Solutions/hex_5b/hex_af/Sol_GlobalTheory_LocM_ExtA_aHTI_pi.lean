-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aHTI_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:30:53.750591+00:00
-- url     : https://prove2.me/submissions/17136f99-766c-40e3-88d0-ff4017087ea4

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
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution (H : ∀ v, (G v).aHTI) : (ExtA.pi G).aHTI := fun n hn h hh =>
  ⟨fun v => (H v n hn (h v) fun y => hh ⟨v, y⟩).1,
    fun y e => (H y.1 n hn (h y.1) fun y' => hh ⟨y.1, y'⟩).2 y.2 e⟩
end ExtA
end GlobalTheory.LocM
