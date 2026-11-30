-- Prove2me | solution 1 for GlobalTheory.WeightApprox.linRoot_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:46.882507+00:00
-- url     : https://prove2.me/submissions/7a9782ee-6a2c-45f4-ade9-1efae0322e23

import Mathlib
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula Filter Topology
open GlobalTheory GlobalTheory.WeightApprox
namespace GlobalTheory.WeightApprox
theorem _root_.solution {ι : Type} [Fintype ι] {N : ℕ} (t : ℝ) (w : ι → Fin N → ℝ) :
    linRoot (fun τ i => t * w τ i) = C t * linRoot w := by
  unfold linRoot
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [C_mul, mul_assoc]
end GlobalTheory.WeightApprox
