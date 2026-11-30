-- Prove2me | solution 1 for Formalism.MainNotions.BoundaryLocalData.uniformPacket_clauseClass_of_essential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:41.673712+00:00
-- url     : https://prove2.me/submissions/168ba5b3-08ea-421e-8cc5-a8833674a2b7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Theorems.hex_c7.hex_ab.Thm_Formalism_MainNotions_BoundaryLocalData_packet_of_essential_of_clauses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BoundaryLocalData
open Formalism.BasicNotions NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
attribute [instance] LocB.xAdd LocB.xMod LocB.iRr LocB.iRd LocB.iRl LocB.iRn LocB.iRi LocB.iYa LocB.iYm
  LocB.iXa LocB.iXm LocB.iSg LocB.iSk LocB.iSm LocB.iSt LocB.fbAdd LocB.fbMod
variable (D : Formalism.BasicNotions.D7) (X : ModuliIntegralCharts.Prov D)
namespace Formalism.MainNotions.BoundaryLocalData
theorem _root_.solution {ka : ℝ} (h : UniformKeyFormulaOfAdmissible ka) : UniformExportStatement (TieClass ka) ka :=
  fun D X Y t => packet_of_essential_of_clauses (h D X Y) t
end Formalism.MainNotions.BoundaryLocalData
