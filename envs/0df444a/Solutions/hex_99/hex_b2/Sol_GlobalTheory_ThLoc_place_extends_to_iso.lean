-- Prove2me | solution 1 for GlobalTheory.ThLoc.place_extends_to_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:50.645219+00:00
-- url     : https://prove2.me/submissions/3935f7bd-fbbe-4d56-93ca-42846396c233

import Mathlib
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceExtendsToIso
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_PadicComplexIso_exists_ringEquiv_extending


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThLoc
namespace GlobalTheory.ThLoc
theorem _root_.solution : Formalism.L2.KerInert.LamExt :=
  fun p _ lam => GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p lam
end GlobalTheory.ThLoc
