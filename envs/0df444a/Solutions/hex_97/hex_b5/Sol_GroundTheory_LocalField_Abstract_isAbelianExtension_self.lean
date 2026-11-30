-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.isAbelianExtension_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:36.893408+00:00
-- url     : https://prove2.me/submissions/4a4ba8bf-5636-4f5f-8254-c6422b0e4674

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups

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
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution (K : OpenSubgroup G) : IsAbelianExtension K K :=
  ⟨le_rfl, fun x _ => x.2⟩
end GroundTheory.LocalField.Abstract
