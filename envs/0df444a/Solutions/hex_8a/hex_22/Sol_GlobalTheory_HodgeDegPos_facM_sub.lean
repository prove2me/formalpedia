-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.facM_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:02:35.176223+00:00
-- url     : https://prove2.me/submissions/36c7a0c2-41b5-4cc2-92b4-6b4228a5868e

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
variable {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (m : S →₀ ℕ) (s : S) (h : m s ≠ 0) :
    facM m = m s * facM (m - Finsupp.single s 1) := by
  unfold facM
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← mul_assoc]
  congr 1
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp [hk, Nat.factorial_succ]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have := Finset.ne_of_mem_erase ht
    simp [Finsupp.single_apply, this.symm]
end GlobalTheory.HodgeDegPos
