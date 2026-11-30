-- Prove2me | solution 1 for LateralTheory.KummerTheory.ValAIC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:22.233133+00:00
-- url     : https://prove2.me/submissions/142eda1f-615c-4359-9da1-4967e91dc448

import Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
import Theorems.hex_30.hex_a0.Thm_LateralTheory_KummerTheory_ValAICPf_aic
import Theorems.hex_88.hex_df.Thm_LateralTheory_KummerTheory_ValAICPf_hens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC Polynomial
namespace LateralTheory.KummerTheory
theorem _root_.solution : LateralTheory.KummerTheory.ValAIC := fun K _ _ T => ⟨LateralTheory.KummerTheory.ValAICPf.aic T, LateralTheory.KummerTheory.ValAICPf.hens T⟩
end LateralTheory.KummerTheory
