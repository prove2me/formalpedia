-- Prove2me | solution 1 for LateralTheory.KummerTheory.LimAssemble_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:27.112138+00:00
-- url     : https://prove2.me/submissions/964b316a-8153-49ce-9382-4bc25da026a7

import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_c5.hex_64.Def_Development_EtaleCohomology_KummerTheory_LimAssemblePf
import Theorems.hex_a6.hex_ef.Thm_LateralTheory_KummerTheory_limAssembleCut
import Theorems.hex_12.hex_0f.Thm_LateralTheory_KummerTheory_limRatBij
import Theorems.hex_e1.hex_98.Thm_LateralTheory_KummerTheory_limRatAssemble

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : LimAssemble := limAssembleCut limRatBij limRatAssemble
end LateralTheory.KummerTheory
