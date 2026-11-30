-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.span_gammaPi_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:49:21.759333+00:00
-- url     : https://prove2.me/submissions/fdb15e16-4c1a-4b79-ba8f-c937395b4836

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_8c.hex_31.Thm_GroundTheory_PAdicHodge_ExtRobba_exists_gammaPi_pow_ramIdx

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
theorem _root_.solution (m : ℕ) :
    span {gammaPi p ι ϖ ^ (ramIdx p hϖ * m)} = span {(p : Gamma p ι) ^ m} := by
  obtain ⟨v, hv⟩ := exists_gammaPi_pow_ramIdx p ι hϖ
  rw [pow_mul, hv, mul_pow, ← Units.val_pow_eq_pow_val]
  exact span_singleton_mul_right_unit (v ^ m).isUnit _
end GroundTheory.PAdicHodge.ExtRobba
