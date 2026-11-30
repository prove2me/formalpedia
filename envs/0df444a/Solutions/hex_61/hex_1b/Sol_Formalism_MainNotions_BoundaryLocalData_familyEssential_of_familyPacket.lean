-- Prove2me | solution 1 for Formalism.MainNotions.BoundaryLocalData.familyEssential_of_familyPacket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:29.33924+00:00
-- url     : https://prove2.me/submissions/1d76b97d-5cc4-442d-929f-0bec68e97097

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (XF : BaseObjectsAlongFamily Fm) (YF : ProvF Fm XF)
namespace Formalism.MainNotions.BoundaryLocalData
theorem _root_.solution {ka : ℝ} (h : FamilyPacketImplication Fm XF YF ka) : FamilyKeyFormulaOfAdmissible Fm XF YF ka :=
  fun a x hx i => ⟨(h a x hx i).1.2, (h a x hx i).2.1, (h a x hx i).2.2.1.2, (h a x hx i).2.2.2.1, (h a x hx i).2.2.2.2.1⟩
end Formalism.MainNotions.BoundaryLocalData
