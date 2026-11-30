-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.prod_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:33.89921+00:00
-- url     : https://prove2.me/submissions/0945faaf-5ba6-4cb9-a14b-dfcc34b5057d

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (j : ℕ) :
    ∏ p ∈ Finset.univ.filter (fun p : ι × Fin N × Fin N => p.2.1 < p.2.2), rootP p =
      (∏ p ∈ crossP ι N j, rootP p) * ∏ p ∈ sameP ι N j, rootP p := by
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p : ι × Fin N × Fin N => (p.2.1 : ℕ) < j ∧ j ≤ (p.2.2 : ℕ)),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  ext p
  simp only [crossP, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega
end GlobalTheory.HodgeDegPos
