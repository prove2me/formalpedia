-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.dimFormC_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:02.649392+00:00
-- url     : https://prove2.me/submissions/32c79c02-6fb5-470b-a5a0-e316d0b89194

import Mathlib
import Definitions.hex_6d.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfSteps
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Theorems.hex_8f.hex_8b.Thm_PI_UnitaryDimensionFormula_orbitCount
import Theorems.hex_f3.hex_7c.Thm_PI_UnitaryDimensionFormula_kuStab
import Theorems.hex_38.hex_21.Thm_PI_UnitaryDimensionFormula_dimFormC_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (hT : Transport) (hB : StabBound) (hI : IndexGe) : Formalism.L2.SG.KappaOffDiagonal.DimFormC :=
  dimFormC_of_steps orbitCount hT kuStab hB hI
end PI.UnitaryDimensionFormula
