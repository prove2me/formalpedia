-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.xq_inW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:08.093346+00:00
-- url     : https://prove2.me/submissions/f5b0397d-8a54-458f-9269-436762ba20cd

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Theorems.hex_32.hex_c8.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_inW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
variable {D : D7} (X : HidaSetting D)
variable {X} {u : D.what₂.Word} {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
theorem _root_.solution (d : Fin D.R.rS) : InW X (xq X n d) := pW_inW X _
end Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
