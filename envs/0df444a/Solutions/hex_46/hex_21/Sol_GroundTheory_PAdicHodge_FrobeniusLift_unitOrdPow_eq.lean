-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.unitOrdPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:57.198706+00:00
-- url     : https://prove2.me/submissions/661ea982-5841-4b33-ab8b-6c7876851abf

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow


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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.FrobeniusLift
variable (F : FrobeniusLift K)
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (d : ℕ) : F.unitOrdPow d = F.unitOrd.pow d := rfl
end GroundTheory.PAdicHodge.FrobeniusLift
