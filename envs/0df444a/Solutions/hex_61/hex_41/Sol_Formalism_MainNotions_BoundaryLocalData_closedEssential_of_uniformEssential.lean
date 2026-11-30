-- Prove2me | solution 1 for Formalism.MainNotions.BoundaryLocalData.closedEssential_of_uniformEssential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:13.597194+00:00
-- url     : https://prove2.me/submissions/0682b66e-7d05-4fd5-b71c-0ed78a0fdf11

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Theorems.hex_7a.hex_4b.Thm_Formalism_MainNotions_BoundaryLocalData_familyEssential_of_uniformEssential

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
theorem _root_.solution {ka : ℝ} (h : UniformKeyFormulaOfAdmissible ka) (𝒞 : Formalism.MainNotions.FamClass) : ClosedFamilyKeyFormula 𝒞 ka :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
    fun Fm _ _ _ XF YF => familyEssential_of_uniformEssential Fm XF YF h⟩⟩
end Formalism.MainNotions.BoundaryLocalData
