-- Prove2me | solution 1 for ThreeSum.BlockMaskLayout.prefixMask_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:37:05.529388+00:00
-- url     : https://prove2.me/submissions/9839de3a-0916-4839-886f-ad14741de8ac

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_78.hex_c5.Def_Submission_ThreeSum_MaskDifference
import Definitions.hex_ee.hex_87.Def_Submission_ThreeSum_BlockMaskLayout
import Theorems.hex_7a.hex_3e.Thm_ThreeSum_SubsetAddress_subsetMask_isMask


set_option autoImplicit false
open ThreeSum ThreeSum.BlockMaskLayout
open Finset BlockRows BlockIndex ThreeSum.SubsetAddress
open scoped BigOperators
namespace ThreeSum.BlockMaskLayout
theorem _root_.solution {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) :
    prefixMask rows k < 2^(J*L) := (subsetMask_isMask _).1
end ThreeSum.BlockMaskLayout
