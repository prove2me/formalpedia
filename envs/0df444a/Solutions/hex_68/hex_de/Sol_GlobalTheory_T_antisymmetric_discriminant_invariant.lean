-- Prove2me | solution 1 for GlobalTheory.T.antisymmetric_discriminant_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:47.734154+00:00
-- url     : https://prove2.me/submissions/9d8f7b5b-0ad3-41d2-8852-2cc1682867b5

import Mathlib
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_7d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariantStatement
import Theorems.hex_ec.hex_29.Thm_GlobalTheory_FlagPoly_DiscLin_delPol_mul_invForm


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (al be : ι → ℝ), AntiL j (delPol ι N * invForm j al be) ∧ (delPol ι N * invForm (N := N) j al be).IsHomogeneous (dimFl ι N + 1) := by
  first | exact @GlobalTheory.FlagPoly.DiscLin.delPol_mul_invForm | exact GlobalTheory.FlagPoly.DiscLin.delPol_mul_invForm | (intros; apply GlobalTheory.FlagPoly.DiscLin.delPol_mul_invForm <;> assumption)
end _root_.GlobalTheory.T
