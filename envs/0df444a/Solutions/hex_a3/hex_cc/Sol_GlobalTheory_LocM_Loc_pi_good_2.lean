-- Prove2me | solution 2 for GlobalTheory.LocM.Loc.pi_good
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:07:41.753081+00:00
-- url     : https://prove2.me/submissions/751a8026-0af0-4819-ad1b-88675111ca98

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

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
theorem solution {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).Pt (Z v)) :
    (Loc.pi L).good (Z := Z) ⟨v, y⟩ ↔ (L v).good y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
