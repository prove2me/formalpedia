-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.real_EabV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T05:27:09.640911+00:00
-- url     : https://prove2.me/submissions/1c69efb2-04b6-4305-af78-68acd54014a9

import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_4b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiCapelliStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (ε : Fin n → Bool) (a b : Fin n) (f : Matrix (Fin n) (Fin n) ℂ → E) :
    Formalism.REAL.EabV ε a b f = EabV ε a b f := rfl
end ReciprocityTheory.ChartRestriction.DS.S7
