-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_presheaf_tensor_data_sheafification_is_tensor_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:35:19.99975+00:00
-- url     : https://prove2.me/submissions/f34a3d91-14f8-4c20-8886-f4094467a56f

import Definitions.hex_67.hex_fe.Def_Development_EtaleCohomology_TateTwists_TtTensExPfLoc
import Definitions.hex_c7.hex_73.Def_Development_EtaleCohomology_TateTwists_TtTensExPfSh
import Theorems.hex_c1.hex_59.Thm_LateralTheory_EtaleFoundations_shPair_isTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]
noncomputable section
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : tt_tens_sheafify := fun _ _ _ _ T => ⟨_, shPair T, shPair_isTensor T⟩
end LateralTheory.EtaleFoundations
