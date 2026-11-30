-- Prove2me | solution 1 for ThreeSum.LocalMaskHashes.leftCode_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:22:58.364285+00:00
-- url     : https://prove2.me/submissions/07b47e0b-07f3-4d8d-ab1a-8454dbef77b0

import Definitions.hex_40.hex_53.Def_Submission_ThreeSum_LocalMaskGraph
import Definitions.hex_be.hex_63.Def_Submission_ThreeSum_LightHashHistogram
import Definitions.hex_27.hex_02.Def_Submission_ThreeSum_LightResidueHistogram
import Definitions.hex_a9.hex_47.Def_Submission_ThreeSum_LocalMaskHashes
import Theorems.hex_bc.hex_09.Thm_ThreeSum_GlobalEncoding_rawHash_cast
import Theorems.hex_12.hex_72.Thm_ThreeSum_LightResidueHistogram_residue_zmod
import Theorems.hex_e9.hex_b8.Thm_ThreeSum_LocalCoverBounds_localPrime_pos
import Theorems.hex_79.hex_3d.Thm_ThreeSum_LocalMaskGraph_subsetMask_setAt
import Theorems.hex_5f.hex_5a.Thm_ThreeSum_OneHotMask_eval_rawLeft


set_option autoImplicit false
open ThreeSum ThreeSum.LocalMaskHashes
open Finset LocalMaskGraph LocalHashMoments LocalCoverBounds
variable {h L k : ℕ}
namespace ThreeSum.LocalMaskHashes
theorem _root_.solution (w : Weight L (LocalField h)) {i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k) :
    (leftCode w k i : LocalField h) =
      HashFamily.hashValue w (LocalGraph.leftWord (setAt L k i)) := by
  unfold leftCode LightHashHistogram.code coeff
  rw [LightResidueHistogram.residue_zmod (localPrime_pos h),one_mul,
    ← subsetMask_setAt hi,OneHotMask.eval_rawLeft,GlobalEncoding.rawHash_cast]
end ThreeSum.LocalMaskHashes
