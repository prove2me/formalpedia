-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.facM_permExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:35.996854+00:00
-- url     : https://prove2.me/submissions/a415530f-8efb-4589-a953-73d5e4b715db

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_4d.hex_2e.Thm_Formalism_DegreeFormula_PPowSum_permExp_apply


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
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (σ : ι → Equiv.Perm (Fin N)) :
    facM (permExp σ) = facM (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))) := by
  unfold facM
  simp only [Fintype.prod_prod_type, PPowSum.permExp_apply]
  refine Finset.prod_congr rfl fun τ _ => ?_
  exact Equiv.prod_comp (σ τ) (fun i : Fin N => ((N - 1 - (i : ℕ)).factorial : ℝ))
end GlobalTheory.HodgeDegPos
