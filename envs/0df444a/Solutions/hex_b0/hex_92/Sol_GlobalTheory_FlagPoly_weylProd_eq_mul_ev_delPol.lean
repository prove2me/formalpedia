-- Prove2me | solution 1 for GlobalTheory.FlagPoly.weylProd_eq_mul_ev_delPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:11.938468+00:00
-- url     : https://prove2.me/submissions/e059a813-5aa6-467b-b3bd-8640e54ed586

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_29.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormulaStatement
import Definitions.hex_f1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultiple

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
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (lam : ι → Fin N → ℝ) :
    Formalism.DegreeFormula.weylProd lam =
      (∏ _τ : ι, ∏ i : Fin N, ∏ k : Fin N, if i < k then ((k : ℝ) - (i : ℝ))⁻¹ else 1) *
        GlobalTheory.FlagPoly.ev lam (delPol ι N) := by
  unfold Formalism.DegreeFormula.weylProd GlobalTheory.FlagPoly.ev delPol
  simp only [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun k _ => ?_
  split_ifs with h
  · simp [div_eq_inv_mul]
  · simp
end GlobalTheory.FlagPoly
