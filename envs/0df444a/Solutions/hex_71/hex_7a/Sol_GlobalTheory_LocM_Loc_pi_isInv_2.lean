-- Prove2me | solution 2 for GlobalTheory.LocM.Loc.pi_isInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:48.223514+00:00
-- url     : https://prove2.me/submissions/854372c8-fdd3-4338-a8b6-57546bac2072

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
theorem solution {Z : (Loc.pi L).Mdl} (F : (Loc.pi L).Sh Z) :
    (Loc.pi L).IsInv F ↔ ∀ v, (L v).IsInv (F v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
