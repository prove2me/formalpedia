-- Prove2me | solution 1 for GlobalTheory.LocM.LocB.pi_shiftA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:44.770194+00:00
-- url     : https://prove2.me/submissions/e871556c-34a1-4780-8b3c-f1ecb8dc968e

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
theorem _root_.solution {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).Pt (Z v)) :
    (LocB.pi B α hα).shiftA (Z := Z) ⟨v, y⟩ = (B v).shiftA y := rfl
end LocB
end GlobalTheory.LocM
