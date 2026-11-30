-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.degFl_lamA_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:17:03.733533+00:00
-- url     : https://prove2.me/submissions/b1d01df5-3ac1-4a71-b979-8c3067d01f28

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_10.hex_47.Thm_GlobalTheory_HodgeDegPos_facM_pos
import Theorems.hex_f9.hex_72.Thm_GlobalTheory_HodgeDegPos_degFl_hodge_pow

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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) [Nonempty ι] (j : ℕ), 1 ≤ j → j < N →
    0 < degFl ι N (lamA ι N j ^ dimGr ι N j * fibPt ι N j) := by
  intro ι _ _ N _ j _ hj
  refine (mul_pos_iff_of_pos_left (facM_pos (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))))).mp ?_
  rw [degFl_hodge_pow j hj.le]
  have := facM_pos (Finsupp.equivFunOnFinite.symm (fibExp ι N j))
  positivity
end GlobalTheory.HodgeDegPos
