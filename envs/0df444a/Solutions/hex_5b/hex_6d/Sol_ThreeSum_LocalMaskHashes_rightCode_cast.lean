-- Prove2me | solution 1 for ThreeSum.LocalMaskHashes.rightCode_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:22:59.532762+00:00
-- url     : https://prove2.me/submissions/328f2b7a-94fb-4dc7-9b54-7632376aaf37

import Definitions.hex_40.hex_53.Def_Submission_ThreeSum_LocalMaskGraph
import Definitions.hex_be.hex_63.Def_Submission_ThreeSum_LightHashHistogram
import Definitions.hex_27.hex_02.Def_Submission_ThreeSum_LightResidueHistogram
import Definitions.hex_a9.hex_47.Def_Submission_ThreeSum_LocalMaskHashes
import Theorems.hex_bc.hex_09.Thm_ThreeSum_GlobalEncoding_rawHash_cast
import Theorems.hex_12.hex_72.Thm_ThreeSum_LightResidueHistogram_residue_zmod
import Theorems.hex_e9.hex_b8.Thm_ThreeSum_LocalCoverBounds_localPrime_pos
import Theorems.hex_79.hex_3d.Thm_ThreeSum_LocalMaskGraph_subsetMask_setAt
import Theorems.hex_9a.hex_1e.Thm_ThreeSum_OneHotMask_eval_rawRight


set_option autoImplicit false
open ThreeSum ThreeSum.LocalMaskHashes
open Finset LocalMaskGraph LocalHashMoments LocalCoverBounds
variable {h L k : ℕ}
namespace ThreeSum.LocalMaskHashes
theorem _root_.solution (w : Weight L (LocalField h)) {i : ℕ}
    (hi : i < LocalMaskGraph.vertexCount L k) :
    (rightCode w k i : LocalField h) =
      HashFamily.hashValue w (LocalGraph.rightWord (setAt L k i)) := by
  unfold rightCode LightHashHistogram.code coeff
  rw [LightResidueHistogram.residue_zmod (localPrime_pos h),one_mul,
    ← subsetMask_setAt hi,OneHotMask.eval_rawRight,GlobalEncoding.rawHash_cast]
end ThreeSum.LocalMaskHashes
