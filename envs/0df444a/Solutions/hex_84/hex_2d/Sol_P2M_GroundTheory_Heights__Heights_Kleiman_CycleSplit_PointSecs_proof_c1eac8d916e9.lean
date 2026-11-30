-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_proof_c1eac8d916e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:51.9138+00:00
-- url     : https://prove2.me/submissions/f4a97a12-a8c7-4aa2-8462-ba3db33b3f6a

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_a6.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_length_secs_53855de8a5bd
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace CycleSplit.PointSecs
theorem _root_.solution : CycleSplit.PointSecs.Statement.{u, w} := by
  intro S _ K _ _ N y ⟨j, hj⟩ hdim Q₁ Q₂ c₁ c₂
  have hyj : y j ≠ 0 := fun h =>
    hj ((mem_primeOf_of_isHomogeneous y (isHomogeneous_X S j)).mpr (by rw [aeval_X, h]))
  rw [CycleSplit.PointSecs.length_secs hdim hyj, CycleSplit.PointSecs.length_secs hdim hyj]
end CycleSplit.PointSecs
end GroundTheory.Heights₂.Heights.Kleiman
