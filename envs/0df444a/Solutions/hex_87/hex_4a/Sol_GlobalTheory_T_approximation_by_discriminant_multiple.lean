-- Prove2me | solution 1 for GlobalTheory.T.approximation_by_discriminant_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:56:58.67303+00:00
-- url     : https://prove2.me/submissions/6b7e370e-df7f-42ff-b6b9-78abbb4262df

import Mathlib
import Definitions.hex_5d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultiple
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproximationByDiscriminantMultipleStatement
import Theorems.hex_68.hex_e0.Thm_GlobalTheory_FlagPoly_near_flagDeg_mul_invForm_of_wall_bound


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ), 1 ≤ j → j < N → ∃ C : ℝ, 0 < C ∧ ∀ (P h : Pol ι N) (vol e : ℝ), 0 < vol → 0 ≤ e → P.IsHomogeneous (dimFl ι N + 1) → h.IsHomogeneous (dimFl ι N + 1) → AntiL j (P - MvPolynomial.C vol * h) → (∀ τ lam, Dom lam → GapZero j τ lam → ev lam h = 0) → (∀ τ, ∀ lam ∈ wallSet (N := N) j τ (1 / (4 * (N : ℝ))), |ev lam P| ≤ e) → ∃ (al be : ι → ℝ) (E : Pol ι N), E.IsHomogeneous (dimFl ι N + 1) ∧ CoefLe E (C * e) ∧ ∀ lam, ev lam P = vol * (ev lam h + ((dimFl ι N : ℝ) + 1) * flagDeg ι N lam * ev lam (invForm j al be)) + ev lam E := by
  first | exact @GlobalTheory.FlagPoly.near_flagDeg_mul_invForm_of_wall_bound | exact GlobalTheory.FlagPoly.near_flagDeg_mul_invForm_of_wall_bound | (intros; apply GlobalTheory.FlagPoly.near_flagDeg_mul_invForm_of_wall_bound <;> assumption)
end _root_.GlobalTheory.T
