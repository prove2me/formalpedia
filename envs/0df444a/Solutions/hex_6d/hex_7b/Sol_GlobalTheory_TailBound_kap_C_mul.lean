-- Prove2me | solution 1 for GlobalTheory.TailBound.kap_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:11:37.812132+00:00
-- url     : https://prove2.me/submissions/3aa5b175-b8fa-4738-a932-b23a07cf05f8

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.TailBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.TailBound
theorem _root_.solution (u : ι → Fin N → ℝ) (k : ℕ) (c : ℝ) (γ Q : MvPolynomial (ι × Fin N) ℝ) :
    kap u k (C c * γ) Q = c * kap u k γ Q := by
  unfold kap
  rw [mul_assoc, PPowSum.degFl_C_mul]; ring
end GlobalTheory.TailBound
