-- Prove2me | solution 1 for Formalism.MainNotions.IntegralModelsLocalData.familyPacket_of_uniformPacket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:57:12.415499+00:00
-- url     : https://prove2.me/submissions/50508069-39b3-4f76-9139-e7d87652fb36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (XF : ProvF Fm)
namespace Formalism.MainNotions.IntegralModelsLocalData
theorem _root_.solution {𝒪 : ObjClass} (h : UniformExportStatement 𝒪) (hO : InClass Fm XF 𝒪) : FamilyPacketImplication Fm XF :=
  fun a x hx i => h _ _ _ (hO x hx i) (a x hx i)
end Formalism.MainNotions.IntegralModelsLocalData
