-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.invForm_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:13.368007+00:00
-- url     : https://prove2.me/submissions/14a8f5de-1074-48bc-8b66-65895ed45218

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.DiscLin
theorem _root_.solution (j : ℕ) (al be : ι → ℝ) :
    (invForm (N := N) j al be).IsHomogeneous 1 := by
  unfold invForm pLow pHigh
  refine IsHomogeneous.sum _ _ _ fun t _ => IsHomogeneous.add ?_ ?_
  all_goals
    refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun i _ => ?_) _
    rw [pow_one]; exact isHomogeneous_X _ _
end GlobalTheory.FlagPoly.DiscLin
