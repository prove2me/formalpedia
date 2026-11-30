-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.QFFlat.ulift_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:38.585024+00:00
-- url     : https://prove2.me/submissions/6776a9a2-3e69-4e8c-bc46-2ccaad45f01c

import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_c1.hex_5b.Def_Development_EtaleCohomology_TateTwists_ZmodInjectiveModuleFlatHolds
import Theorems.hex_f4.hex_ca.Thm_LateralTheory_EtaleFoundations_QFFlat_zmod_P

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.QFFlat
universe u v
open TensorProduct
namespace LateralTheory.EtaleFoundations.QFFlat
theorem _root_.solution (q : ℕ) [NeZero q] (a : ULift.{1} (ZMod q)) :
    ∃ b : ULift.{1} (ZMod q), b * a = 0 ∧ ∀ r : ULift.{1} (ZMod q), r * b = 0 → ∃ c, c * a = r := by
  obtain ⟨b, hb, h⟩ := zmod_P q a.down
  refine ⟨ULift.up b, ULift.ext _ _ hb, fun r hr => ?_⟩
  obtain ⟨c, hc⟩ := h r.down (congrArg ULift.down hr)
  exact ⟨ULift.up c, ULift.ext _ _ hc⟩
end LateralTheory.EtaleFoundations.QFFlat
