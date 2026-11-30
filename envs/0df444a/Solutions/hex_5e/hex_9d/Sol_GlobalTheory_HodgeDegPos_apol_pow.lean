-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.apol_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:18.239967+00:00
-- url     : https://prove2.me/submissions/9ed41600-15fb-4298-b162-34b95b5e1ec7

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_e2.hex_fb.Thm_GlobalTheory_HodgeDegPos_apol_lin
import Theorems.hex_71.hex_1d.Thm_GlobalTheory_HodgeDegPos_dirD_apply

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
theorem _root_.solution (c : S → ℝ) (n : ℕ) (P Q : MvPolynomial S ℝ) :
    apol ((∑ s, C (c s) * X s) ^ n * P) Q = apol P ((dirD c)^[n] Q) := by
  induction n generalizing Q with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, apol_lin, ih, ← dirD_apply, Function.iterate_succ_apply]
end GlobalTheory.HodgeDegPos
