-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_PrimesLogSum_full_767323173842
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:37:37.344355+00:00
-- url     : https://prove2.me/submissions/55ecd089-25d9-40c7-8296-450015fa8f59

import Mathlib
import Definitions.hex_b9.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPrimeLogSum
import Definitions.hex_f8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ImportsBis
import Definitions.hex_71.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PPrimesLogSum
import Theorems.hex_f4.hex_88.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_PrimesLogSum_proof_4d26630b9f8b
import Theorems.hex_06.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_PrimeLogSum_full_8c7b028900ff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
namespace GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
theorem _root_.solution : IndefiniteRowSideFullHecke.TheoremB.PrimesLogSum.Statement :=
  proof NineStatements.PrimeLogSum.full
end GroundTheory.Heights₂.Heights.TheoremB.PrimesLogSum
