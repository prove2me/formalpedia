-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pHTa_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:18.457717+00:00
-- url     : https://prove2.me/submissions/692fed63-6d71-4b41-becb-18c28efd8e5c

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
theorem _root_.solution : (ExtA.pi G).pHTa ↔ ∀ v, (G v).pHTa := by
  constructor
  · intro H v n hn
    obtain ⟨⟨h, hh⟩, h₂⟩ := H n hn
    exact ⟨⟨h v, fun y => hh ⟨v, y⟩⟩, fun y => h₂ ⟨v, y⟩⟩
  · intro H n hn
    choose h hh using fun v => (H v n hn).1
    exact ⟨⟨h, fun y => hh y.1 y.2⟩, fun y => (H y.1 n hn).2 y.2⟩
end ExtA
end GlobalTheory.LocM
