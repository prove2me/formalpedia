-- Prove2me | solution 1 for Formalism.MainNotions.IntegralModelsLocalData.closed_absolute_share_of_uniform_export
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:18.408578+00:00
-- url     : https://prove2.me/submissions/e91977a0-0592-4426-9d5c-adcbf4f58692

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_IntegralModelsLocalData_familyPacket_of_uniformPacket
import Theorems.hex_24.hex_9b.Thm_Formalism_MainNotions_ModuliIntegralCharts_familyPacket_of_uniformPacket


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralModelsLocalData
open Formalism.BasicNotions Formalism.MainNotions.ModuliIntegralCharts
variable (D : D7) (XD : DivX D) (X : Prov D XD)
namespace Formalism.MainNotions.IntegralModelsLocalData
theorem _root_.solution {𝒪 : ObjClass} (h : UniformExportStatement 𝒪) (𝒞 : Formalism.MainNotions.FamClass) : ClosedAbsoluteShare 𝒞 𝒪 :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
    fun Fm _ _ _ XF hO => familyPacket_of_uniformPacket Fm XF h hO⟩⟩
end Formalism.MainNotions.IntegralModelsLocalData
