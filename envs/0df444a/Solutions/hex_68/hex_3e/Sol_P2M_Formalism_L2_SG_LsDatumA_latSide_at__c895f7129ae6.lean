-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LsDatumA_latSide_at__c895f7129ae6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:31.682511+00:00
-- url     : https://prove2.me/submissions/4acb8999-6eec-45b4-a30e-da075eea70f3

import Mathlib
import Definitions.hex_43.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAFG
import Definitions.hex_e8.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalCountOfGlue
import Theorems.hex_62.hex_c4.Thm_Formalism_L2_SG_LsDatumA_gramMM_holds
import Theorems.hex_fa.hex_40.Thm_Formalism_L2_SG_LsDatumA_latSide_at
import Theorems.hex_b2.hex_e1.Thm_Formalism_L2_SG_LsDatumA_thFG_at
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_SG_LsDatumA_thSpan_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (M : Model F E) (r n : ℕ) (hM : M.OK) (hE : GlueEta M r) (hV : GlueConv M r)
    (hP : GenOfPrim M r n) (hR : ClaimR M r n) : LatSide M r n :=
  latSide_at M r n hM hE hV hP (gramMM_holds M r n) (thFG_at M r hM) (thSpan_at M r hM) hR
end Formalism.L2.SG.LsDatumA
