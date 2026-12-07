-- Prove2me | solution 2 for GlobalTheory.FlagMeas.iwasawaFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:09:09.603825+00:00
-- url     : https://prove2.me/submissions/00da6c96-768d-4851-9f4f-47e474f3e538

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaIntegrationFormulaUpToConstantStatement
import Definitions.hex_ab.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaIntegrationFormulaConstantStatement
import Definitions.hex_1b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryIwasawaIntegrationFormulaRealPlace
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_T_iwasawa_integration_formula_constant
import Theorems.hex_f4.hex_6c.Thm_GlobalTheory_T_iwasawa_integration_formula_up_to_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution : IwasawaFormula := by
  intro n ε p q hp hq a j hj W hW c μN μM μK hc hN hM hK0 hK1 hKinv φ hφ
  obtain ⟨κ, -, -, hκ⟩ := GlobalTheory.T.iwasawa_integration_formula_up_to_constant n ε p q hp hq a j hj W hW μN μM μK hN hM hK0 hK1 hKinv
  have hconst := GlobalTheory.T.iwasawa_integration_formula_constant n ε p q hp hq a j hj W hW μN μM μK hN hM hK0 hK1 hKinv c κ hc hκ
  rw [hκ φ hφ, ← mul_assoc, hconst]
end GlobalTheory.FlagMeas
