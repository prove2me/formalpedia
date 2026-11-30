-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.exists_mem_gammaInt_gammaRed_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:16:17.694175+00:00
-- url     : https://prove2.me/submissions/31711a94-d27b-402f-8d3e-8954131d1da8

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_ec.hex_40.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittInt_iff
import Theorems.hex_5a.hex_ba.Thm_GroundTheory_PAdicHodge_ExtRobba_teichmuller_mem_wittInt
import Theorems.hex_7a.hex_06.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittOverInt_iff
import Theorems.hex_46.hex_10.Thm_GroundTheory_PAdicHodge_ExtRobba_tmul_mem_gammaInt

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
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {a : L} (ha : ‖a‖ ≤ 1) :
    ∃ x ∈ gammaInt p ι, gammaRed p ι x = a := by
  refine ⟨(WittOver.equiv p ι).symm (teichmuller p a) ⊗ₜ 1, tmul_mem_gammaInt p ι ?_ 1, ?_⟩
  · rw [mem_wittOverInt_iff, RingEquiv.apply_symm_apply]
    exact (mem_wittInt_iff p).1 (teichmuller_mem_wittInt p ha)
  · rw [gammaRed_tmul, map_one, map_one, mul_one, RingEquiv.apply_symm_apply]
    exact teichmuller_coeff_zero p a
end GroundTheory.PAdicHodge.ExtRobba
