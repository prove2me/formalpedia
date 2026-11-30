-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pORD_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:09:34.349696+00:00
-- url     : https://prove2.me/submissions/0f762bcd-9986-47cd-91a5-896684aa2815

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_1f.hex_e9.Thm_GlobalTheory_LocM_ExtA_zz_of_pi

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
theorem _root_.solution (H : ∀ v, (G v).pORD) : (ExtA.pi G).pORD := fun N Z hZ F hF et het i φ h y =>
  H y.1 N (Z y.1) (ExtA.zz_of_pi G hZ y.1) (F y.1) (hF y.1) (et y.1) (het y.1 (Set.mem_univ _)) i (φ y.1) (h y.1) y.2
end ExtA
end GlobalTheory.LocM
