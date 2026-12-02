-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.isUnitOn_single_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:06.957154+00:00
-- url     : https://prove2.me/submissions/dd5b733e-1d91-42a5-ab7d-ea0367a7c0fe

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
import Theorems.hex_db.hex_83.Thm_GroundTheory_PAdicHodge_Laurent_isUnitOn_of_cmul_eq_one
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hrs : r ≤ s) :
    IsUnitOn (Pi.single 0 (1 : K)) r s :=
  (isUnitOn_of_cmul_eq_one hr hrs (fun ρ _ => convergesAt_single 0 1 ρ)
    (fun ρ _ => convergesAt_single 0 1 ρ) (cmul_single_zero_one _)).1
end GroundTheory.PAdicHodge.Laurent
