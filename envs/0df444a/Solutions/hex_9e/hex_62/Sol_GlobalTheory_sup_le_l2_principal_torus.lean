-- Prove2me | solution 1 for GlobalTheory.sup_le_l2_principal_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:18:19.523186+00:00
-- url     : https://prove2.me/submissions/9eb4c282-cfeb-41e3-839e-be4f8b6e296d

import Mathlib
import Definitions.hex_1f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteInterClosedBallOfSeparated
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Theorems.hex_20.hex_db.Thm_GlobalTheory_packingCount
import Theorems.hex_93.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_I2_gSup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution : _root_.ReciprocityTheory.ChartRestriction.G.I2.GSupStatement := _root_.ReciprocityTheory.ChartRestriction.G.I2.gSup _root_.GlobalTheory.packingCount
end _root_.GlobalTheory
end GlobalTheory
