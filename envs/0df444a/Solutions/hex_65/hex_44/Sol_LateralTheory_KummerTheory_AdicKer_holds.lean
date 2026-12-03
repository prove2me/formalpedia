-- Prove2me | solution 1 for LateralTheory.KummerTheory.AdicKer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:04:51.563161+00:00
-- url     : https://prove2.me/submissions/813cfbf9-5fab-4a7f-b1cc-bfb378386763

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_82.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTail
import Definitions.hex_0b.hex_7f.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfKer
import Theorems.hex_7d.hex_59.Thm_LateralTheory_KummerTheory_KerPf_ker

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
universe u
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution : AdicKer := fun hA l _ E i hB hFin n k x hx => KerPf.ker l hA E i hB hFin n k x hx
end LateralTheory.KummerTheory
