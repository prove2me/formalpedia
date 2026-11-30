-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaRed_tmul_unif_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:37:59.889398+00:00
-- url     : https://prove2.me/submissions/c866c306-3228-4029-b730-ef4f23810eda

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (w : WittOver p ι) {j : ℕ} (hj : j ≠ 0) :
    gammaRed p ι (w ⊗ₜ (ϖ ^ j)) = 0 := by
  rw [gammaRed_tmul, map_pow]
  have : residue (normInteger K) ϖ = 0 :=
    (residue_eq_zero_iff _).2 hϖ.not_isUnit
  rw [this, zero_pow hj, map_zero, mul_zero]
end GroundTheory.PAdicHodge.ExtRobba
