-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.degFl_eq_apol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:05.982297+00:00
-- url     : https://prove2.me/submissions/0119ef3f-24b2-4631-b8ef-528625ac8e7f

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_0f.hex_2c.Thm_GlobalTheory_HodgeDegPos_apol_monomial
import Theorems.hex_e6.hex_93.Thm_GlobalTheory_HodgeDegPos_alt_eq
import Theorems.hex_96.hex_c6.Thm_GlobalTheory_HodgeDegPos_facM_permExp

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
theorem _root_.solution (P : Pol ι N) :
    facM (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))) * degFl ι N P = (-1) ^ dimFl ι N *
      apol P (∏ p ∈ Finset.univ.filter (fun p : ι × Fin N × Fin N => p.2.1 < p.2.2), rootP p) := by
  rw [← alt_eq, map_sum, degFl, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [apol_monomial, facM_permExp σ]
  ring
end GlobalTheory.HodgeDegPos
