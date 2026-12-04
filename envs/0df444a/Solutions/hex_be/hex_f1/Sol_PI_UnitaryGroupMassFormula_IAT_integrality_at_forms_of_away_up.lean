-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.integrality_at_forms_of_away_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:34.900479+00:00
-- url     : https://prove2.me/submissions/e4ff27b7-4533-4f5e-b9b7-ecee0cf3f6ae

import Definitions.hex_84.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfLattices
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_a2.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfAwayUp
import Theorems.hex_7b.hex_ea.Thm_PI_UnitaryGroupMassFormula_IAT_integrality_at_forms_of_lattices
import Theorems.hex_a5.hex_67.Thm_PI_UnitaryGroupMassFormula_IAT_rationality_of_finite_character
import Theorems.hex_fc.hex_8c.Thm_PI_UnitaryGroupMassFormula_IAT_upLatLoc0_of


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
    (hA : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → AwayLat0 T)
    (hD : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), LocalLatticeBases.ChiFin0 T → admS D u → HidaSetting D u → DnLatLoc0 T)
    (D : D7) (u : D.what₂.Word) : Formalism.MainNotions.RT.IntegralityLevelZeroUnderForms D u :=
  integrality_at_forms_of_lattices (fun D u T hC _ _ => rationality_of_finite_character T hC) (fun D u T hC hA' hS => upLatLoc0_of T (hA D u T hC hA' hS)) hD D u
end PI.UnitaryGroupMassFormula.IAT
