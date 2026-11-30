-- Prove2me | solution 1 for P2M_GlobalTheory_FlagPoly_pLow_isHomogeneous__a2a6980ccbb6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:14:51.351096+00:00
-- url     : https://prove2.me/submissions/9a10dc89-cf9d-4ae6-b92c-9beed1c9b521

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_c5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassDegreeOneStatement
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {ι : Type} {N : ℕ} (j : ℕ) (τ : ι) (k : ℕ) :
    (pLow j τ k : Pol ι N).IsHomogeneous k := by
  unfold pLow
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X ℝ (τ, i)).pow k
end GlobalTheory.FlagPoly
