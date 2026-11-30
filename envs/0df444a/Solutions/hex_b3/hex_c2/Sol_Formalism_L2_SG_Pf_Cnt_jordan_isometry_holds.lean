-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.jordan_isometry_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:25:04.273369+00:00
-- url     : https://prove2.me/submissions/1f7117da-5e92-4177-9116-b10edd38f89b

import Definitions.hex_c0.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemSpanSSelf
import Definitions.hex_cb.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSpanHolds
import Definitions.hex_ae.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsNearOfSmul
import Definitions.hex_73.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_UniformizerValuationHolds
import Definitions.hex_62.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RebasingHolds
import Definitions.hex_33.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanIsometryHolds
import Theorems.hex_f0.hex_4e.Thm_Formalism_L2_SG_Pf_G3_jordanIsom_of
import Theorems.hex_2b.hex_34.Thm_Formalism_L2_SG_Pf_G3_jordan_span_holds
import Theorems.hex_30.hex_6d.Thm_Formalism_L2_SG_Pf_G3_local_span_holds
import Theorems.hex_5f.hex_3c.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_exact_vector_holds
import Theorems.hex_21.hex_4b.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_rebasing_holds
import Theorems.hex_7b.hex_66.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_uniformizer_valuation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : JordanIsom :=
  Formalism.L2.SG.Pf.G3.jordanIsom_of Formalism.L2.SG.Pf.TemperedBoundGL3.exact_vector_holds Formalism.L2.SG.Pf.TemperedBoundGL3.rebasing_holds
    Formalism.L2.SG.Pf.G3.local_span_holds Formalism.L2.SG.Pf.TemperedBoundGL3.uniformizer_valuation_holds Formalism.L2.SG.Pf.G3.jordan_span_holds
end Formalism.L2.SG.Pf.Cnt
