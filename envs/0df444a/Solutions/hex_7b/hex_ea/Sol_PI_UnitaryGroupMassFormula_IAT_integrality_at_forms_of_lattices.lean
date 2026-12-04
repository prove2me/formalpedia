-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.integrality_at_forms_of_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:56:17.152518+00:00
-- url     : https://prove2.me/submissions/deb99998-41b7-4676-b5cc-89ea767cb0b4

import Definitions.hex_81.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DnIncInt0Of
import Definitions.hex_84.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfLattices
import Theorems.hex_5b.hex_61.Thm_PI_UnitaryGroupMassFormula_IAT_dnIncInt0_of
import Theorems.hex_d3.hex_30.Thm_PI_UnitaryGroupMassFormula_IAT_integrality_at_forms_of_increments
import Theorems.hex_f8.hex_04.Thm_PI_UnitaryGroupMassFormula_IAT_upIncInt0_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution
    (hR : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → HeckeRationalLevelZero D u)
    (hU : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → UpLatLoc0 T)
    (hD : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → DnLatLoc0 T)
    (D : D7) (u : D.what₂.Word) : Formalism.MainNotions.RT.IntegralityLevelZeroUnderForms D u :=
  integrality_at_forms_of_increments hR (fun D u T hC hA hS => upIncInt0_of T hC (hU D u T hC hA hS))
    (fun D u T hC hA hS => dnIncInt0_of T hC (hD D u T hC hA hS)) D u
end PI.UnitaryGroupMassFormula.IAT
