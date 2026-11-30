-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.wittOverFrob_mem_wittOverInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:39:41.553166+00:00
-- url     : https://prove2.me/submissions/3d2d203f-b48d-481c-917a-dc34ed3231cd

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_7a.hex_06.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittOverInt_iff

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
theorem _root_.solution (a : ℕ) {w : WittOver p ι} (hw : w ∈ wittOverInt p ι) :
    wittOverFrob p ι a w ∈ wittOverInt p ι := by
  rw [mem_wittOverInt_iff] at hw ⊢
  intro n
  rw [wittOverFrob_coeff, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw n)
end GroundTheory.PAdicHodge.ExtRobba
