-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pDR_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:08.969137+00:00
-- url     : https://prove2.me/submissions/d5c05a0d-3653-49b7-b576-1f6605a90ef5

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
theorem _root_.solution : (ExtA.pi G).pDR ↔ ∀ v, (G v).pDR :=
  ⟨fun H v => ⟨fun c => H.1 ⟨v, c⟩, fun μ h₁ h₂ c => H.2 μ h₁ h₂ ⟨v, c⟩⟩,
    fun H => ⟨fun c => (H c.1).1 c.2, fun μ h₁ h₂ c => (H c.1).2 μ h₁ h₂ c.2⟩⟩
end ExtA
end GlobalTheory.LocM
