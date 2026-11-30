-- Prove2me | solution 1 for LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:19:13.837499+00:00
-- url     : https://prove2.me/submissions/36c65a80-3749-41a7-a00b-9c631d2fd0fe

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
import Theorems.hex_f2.hex_cd.Thm_LateralTheory_E_LeafTwTensExistsPf_tens_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum
namespace LateralTheory.E.LeafTwPairHtpyPf
theorem _root_.solution : LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensExists := by
  intro q _ i j
  exact LateralTheory.E.LeafTwTensExistsPf.tens_exists _ _
end LateralTheory.E.LeafTwPairHtpyPf
