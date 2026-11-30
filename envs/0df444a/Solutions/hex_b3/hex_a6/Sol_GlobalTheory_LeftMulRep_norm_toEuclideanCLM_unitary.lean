-- Prove2me | solution 1 for GlobalTheory.LeftMulRep.norm_toEuclideanCLM_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:20.084735+00:00
-- url     : https://prove2.me/submissions/fe8987b9-3d6d-4781-a5ce-e58b9ee4369e

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LeftMulRep
open Matrix
namespace GlobalTheory.LeftMulRep
theorem _root_.solution {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U v‖ = ‖v‖ := by
  have hg : star U * U = 1 := hU.1
  revert v
  rw [ContinuousLinearMap.norm_map_iff_adjoint_comp_self, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, ← ContinuousLinearMap.mul_def, ← map_mul, hg, map_one]
end GlobalTheory.LeftMulRep
