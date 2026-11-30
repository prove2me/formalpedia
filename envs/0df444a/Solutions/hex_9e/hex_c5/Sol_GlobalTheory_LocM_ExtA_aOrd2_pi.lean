-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aOrd2_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:12:04.093062+00:00
-- url     : https://prove2.me/submissions/5c9f25f8-5898-4d59-a486-8115d1f40298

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
theorem _root_.solution (H : ∀ v, (G v).aOrd2) : (ExtA.pi G).aOrd2 := fun Z y e χ hχ F hF et het a h =>
  H y.1 (Z y.1) y.2 e χ hχ (F y.1) (hF y.1) (et y.1) (het y.1 (Set.mem_univ _)) a h
end ExtA
end GlobalTheory.LocM
