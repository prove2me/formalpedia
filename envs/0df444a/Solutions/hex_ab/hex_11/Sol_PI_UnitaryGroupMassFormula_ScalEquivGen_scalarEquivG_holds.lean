-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.scalarEquivG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:54:05.026686+00:00
-- url     : https://prove2.me/submissions/214abf7c-278e-4e3f-8bb0-1cee24d28e5a

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_5c.hex_0d.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_relReflQ
import Theorems.hex_bc.hex_07.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_relSymmQ
import Theorems.hex_72.hex_d0.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_relTransQ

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution : PI.ScalPairs.ScalarEquivG := by
  intro E _ _ _ S r k g hdim Λ hΛ T T' _ _ F hF
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · exact relReflQ hΛ hdim hF x.2.1 x.2.2
  · exact relSymmQ hΛ hdim hF x.2.1 x.2.2 y.2.1 y.2.2 h
  · exact relTransQ hΛ hdim hF x.2.1 x.2.2 y.2.1 y.2.2 h1 h2
end PI.UnitaryGroupMassFormula.ScalEquivGen
