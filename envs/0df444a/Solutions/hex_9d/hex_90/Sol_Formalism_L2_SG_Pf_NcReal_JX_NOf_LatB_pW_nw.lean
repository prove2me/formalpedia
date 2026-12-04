-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.LatB.pW_nw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:46.479666+00:00
-- url     : https://prove2.me/submissions/785a212f-04e5-4251-8e63-05257e6eb162

import Mathlib
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Definitions.hex_bb.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatCut
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a4.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatB
import Theorems.hex_0a.hex_a2.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_nw
import Theorems.hex_7e.hex_3c.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_add
import Theorems.hex_de.hex_c5.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_of_inW
import Theorems.hex_d5.hex_16.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_sum_e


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
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatB
open Alg LatA
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word} {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.LatB
theorem _root_.solution (hn : NFl X u n) {w : (VS D).V} (hw : InW X w) : pW X (n w) = w := by
  conv_lhs => rw [nw hn hw]
  rw [pW_add, pW_sum_e, add_zero, pW_of_inW X hw]
end Formalism.L2.SG.Pf.NcReal.JX.NOf.LatB
