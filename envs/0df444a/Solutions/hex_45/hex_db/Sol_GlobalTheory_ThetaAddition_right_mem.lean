-- Prove2me | solution 1 for GlobalTheory.ThetaAddition.right_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:46:27.026634+00:00
-- url     : https://prove2.me/submissions/d45fcffc-4fc9-4fc6-83ef-085ffd7b182b

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_a0.hex_03.Def_ReciprocityTheory_ThetaQuasiPeriods_Change
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_13.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SpanEvalEqTop
import Definitions.hex_58.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AdditionLevelTwoMul
import Theorems.hex_d3.hex_e7.Thm_ReciprocityTheory_PTheta_eC_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PTheta Complex Matrix Filter Topology
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ThetaAddition
namespace GlobalTheory.ThetaAddition
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (N : ℕ) {f f' : (Fin g → ℂ) → ℂ}
    (hf : f ∈ thetaLevel N τ) (hf' : f' ∈ thetaLevel N τ) (z : Fin g → ℂ) :
    (fun w => f (z + w) * f' (z - w)) ∈ thetaLevel (2 * N) τ := by
  refine ⟨(hf.1.comp (by fun_prop)).mul (hf'.1.comp (by fun_prop)), fun n n' w => ?_⟩
  have e1 : z + (w + τ *ᵥ ofIntVec n + ofIntVec n') = (z + w) + τ *ᵥ ofIntVec n + ofIntVec n' := by
    abel
  have e2 : z - (w + τ *ᵥ ofIntVec n + ofIntVec n')
      = (z - w) + τ *ᵥ ofIntVec (-n) + ofIntVec (-n') := by
    rw [ofIntVec_neg, ofIntVec_neg, mulVec_neg]; abel
  show f _ * f' _ = _ * (f _ * f' _)
  rw [e1, e2, hf.2, hf'.2, mul_mul_mul_comm, ← eC_add]
  congr 2
  rw [ofIntVec_neg, mulVec_neg, neg_dotProduct_neg, neg_dotProduct, dotProduct_add, dotProduct_sub]
  push_cast; ring
end GlobalTheory.ThetaAddition
