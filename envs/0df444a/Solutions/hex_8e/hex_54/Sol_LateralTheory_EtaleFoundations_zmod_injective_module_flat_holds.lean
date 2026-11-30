-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.zmod_injective_module_flat_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:24.430357+00:00
-- url     : https://prove2.me/submissions/a4b3f0db-4ef5-4fff-803a-fd238adbd928

import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_c1.hex_5b.Def_Development_EtaleCohomology_TateTwists_ZmodInjectiveModuleFlatHolds
import Theorems.hex_5c.hex_e7.Thm_LateralTheory_EtaleFoundations_QFFlat_ulift_P
import Theorems.hex_17.hex_32.Thm_LateralTheory_EtaleFoundations_QFFlat_flat_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.ZModInjectiveModuleFlat := by
  intro q _ N _ _ hN
  have : IsPrincipalIdealRing (ZMod q) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective
  have : IsPrincipalIdealRing (ULift.{1} (ZMod q)) :=
    IsPrincipalIdealRing.of_surjective (ULift.ringEquiv (R := ZMod q)).symm
      (ULift.ringEquiv (R := ZMod q)).symm.surjective
  exact LateralTheory.EtaleFoundations.QFFlat.flat_of hN (LateralTheory.EtaleFoundations.QFFlat.ulift_P q)
end LateralTheory.EtaleFoundations
