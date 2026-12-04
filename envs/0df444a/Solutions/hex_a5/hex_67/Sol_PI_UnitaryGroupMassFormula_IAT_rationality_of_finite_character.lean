-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.rationality_of_finite_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:54:34.070509+00:00
-- url     : https://prove2.me/submissions/95127f94-0c05-437f-92da-bda65fee21f6

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Theorems.hex_da.hex_15.Thm_PI_UnitaryGroupMassFormula_IAT_up_operator_preserves_rational_form
import Theorems.hex_56.hex_45.Thm_PI_UnitaryGroupMassFormula_IAT_down_operator_preserves_rational_form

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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hC : LocalLatticeBases.ChiFin0 T) : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.HeckeRationalLevelZero D u :=
  fun v x => ⟨up_operator_preserves_rational_form T hC v x, down_operator_preserves_rational_form T hC v x⟩
end PI.UnitaryGroupMassFormula.IAT
