-- Prove2me | solution 3 for GlobalTheory.LocM.Loc.pi_isInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:03.043427+00:00
-- url     : https://prove2.me/submissions/148cd7e1-721d-4586-95ef-32e6689504f1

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Loc.pi; try unfold IsInv; first | tauto | simp_all | grind | aesop)
