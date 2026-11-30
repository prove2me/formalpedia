-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.mem_wittOverInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:53:29.528564+00:00
-- url     : https://prove2.me/submissions/5d2e2067-8ea0-4e49-92c1-a276d35733e3

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_ec.hex_40.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittInt_iff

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
theorem _root_.solution {w : WittOver p ι} :
    w ∈ wittOverInt p ι ↔ ∀ n, ‖(WittOver.equiv p ι w).coeff n‖ ≤ 1 := by
  rw [wittOverInt, Subring.mem_comap]; exact mem_wittInt_iff p
end GroundTheory.PAdicHodge.ExtRobba
