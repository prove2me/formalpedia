-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.mem_sections_pi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:26:29.493315+00:00
-- url     : https://prove2.me/submissions/e3fb0328-b661-4402-bcf1-937adc810ce3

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
theorem _root_.solution {Z : (Loc.pi L).Mdl} (F : (Loc.pi L).Sh Z) (f : (Loc.pi L).Sec F) :
    f ∈ (Loc.pi L).H0 F ↔ ∀ v, f v ∈ (L v).H0 (F v) :=
  ⟨fun h v => h v (Set.mem_univ _), fun h v _ => h v⟩
end Loc
end GlobalTheory.LocM
