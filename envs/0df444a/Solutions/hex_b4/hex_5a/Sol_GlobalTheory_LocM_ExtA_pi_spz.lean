-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pi_spz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:09:43.710473+00:00
-- url     : https://prove2.me/submissions/bd324a85-dde1-4ce9-a887-ba3b4254b26d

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
theorem _root_.solution {Z : (Loc.pi L).Mdl} (v : ι) (x x' : (G v).ZP (Z v)) :
    (ExtA.pi G).spz (Z := Z) ⟨v, x⟩ ⟨v, x'⟩ ↔ (G v).spz x x' := sigmaRel_mk
end ExtA
end GlobalTheory.LocM
