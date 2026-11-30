-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_eq_discriminant_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:58.515079+00:00
-- url     : https://prove2.me/submissions/78b1820d-bea6-401b-a455-e7366861b6f4

import Mathlib
import Definitions.hex_f1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultiple
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Theorems.hex_b6.hex_31.Thm_GlobalTheory_FlagPoly_flagDeg_eq_pos_mul_delPol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ lam : ι → Fin N → ℝ, flagDeg ι N lam = c * ev lam (delPol ι N) := by
  first | exact @GlobalTheory.FlagPoly.flagDeg_eq_pos_mul_delPol | exact GlobalTheory.FlagPoly.flagDeg_eq_pos_mul_delPol | (intros; apply GlobalTheory.FlagPoly.flagDeg_eq_pos_mul_delPol <;> assumption)
end _root_.GlobalTheory.T
