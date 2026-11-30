-- Prove2me | solution 1 for LateralTheory.E.TateTwistZeroAugmentationSheaf.Tw0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:13:44.711842+00:00
-- url     : https://prove2.me/submissions/548b0a62-ee6b-4fa7-8458-a0ff08a8a3c9

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_5b.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_AugHolds
import Theorems.hex_e9.hex_41.Thm_LateralTheory_E_TateTwistZeroAugmentationSheaf_Aug_holds
import Theorems.hex_81.hex_8c.Thm_LateralTheory_E_TateTwistZeroAugmentationBijective_Tw0_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.TateTwistZeroAugmentationSheaf
variable (q : ℕ)
namespace LateralTheory.E.TateTwistZeroAugmentationSheaf
theorem _root_.solution (hB : LateralTheory.E.TateTwistZeroAugmentationBijective.AugBij) : LateralTheory.E.LCIsoPf.Tw0 := LateralTheory.E.TateTwistZeroAugmentationBijective.Tw0_of Aug_holds hB
end LateralTheory.E.TateTwistZeroAugmentationSheaf
