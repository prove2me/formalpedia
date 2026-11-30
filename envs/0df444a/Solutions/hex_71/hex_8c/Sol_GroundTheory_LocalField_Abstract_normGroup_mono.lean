-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.normGroup_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:11.019838+00:00
-- url     : https://prove2.me/submissions/40229b70-0050-4a49-b3bd-d5946a22f4ce

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Theorems.hex_2e.hex_6e.Thm_GroundTheory_LocalField_Abstract_range_norm_le_range_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Type*) [CommGroup A] [MulDistribMulAction G A]
variable {A}
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution {K L H : OpenSubgroup G} (hLH : L ≤ H) (hHK : H ≤ K) :
    normGroup A K L ≤ normGroup A K H :=
  range_norm_le_range_norm hLH hHK
end GroundTheory.LocalField.Abstract
