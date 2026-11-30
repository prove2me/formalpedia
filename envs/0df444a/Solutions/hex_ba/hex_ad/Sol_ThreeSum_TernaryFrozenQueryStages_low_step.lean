-- Prove2me | solution 1 for ThreeSum.TernaryFrozenQueryStages.low_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:44:46.835069+00:00
-- url     : https://prove2.me/submissions/70255f74-9ba4-4a0b-9b00-8a6d09c963c3

import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Theorems.hex_f1.hex_a5.Thm_Light_MatAt_congr
import Theorems.hex_6b.hex_b0.Thm_Light_Seg_congr
import Theorems.hex_ec.hex_ec.Thm_ThreeSum_SubsetAddress_IsMask_low


set_option autoImplicit false
open ThreeSum ThreeSum.TernaryFrozenQueryStages
open ThreeSum.TernaryJointType ThreeSum.TernaryQuery ThreeSum.TernaryReconstruction
set_option maxHeartbeats 2000000
namespace ThreeSum.TernaryFrozenQueryStages
theorem _root_.solution {N K : ℕ} (hK : K<N) :
    TernaryCodeSemantics.low (⟨K,hK⟩ : Fin N)=2*(N-(K+1)) := by
  unfold TernaryCodeSemantics.low
  change 2*(N-1-K)=2*(N-(K+1))
  congr 1
  omega
end ThreeSum.TernaryFrozenQueryStages
