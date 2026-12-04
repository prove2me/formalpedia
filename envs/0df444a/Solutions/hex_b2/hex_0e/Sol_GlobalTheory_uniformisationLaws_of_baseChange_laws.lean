-- Prove2me | solution 1 for GlobalTheory.uniformisationLaws_of_baseChange_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:03.440139+00:00
-- url     : https://prove2.me/submissions/1562c959-0a89-4871-a1aa-abd6be065f49

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationBaseChangeStatement
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniformisationLawsOfBaseChangeLaws
import Theorems.hex_9a.hex_2c.Thm_GlobalTheory_T_uniformisation_baseChange
import Theorems.hex_23.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_tLin_of
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    PolBaseChangeSt → GlobalFnsSt → SecBaseChangeSt → DVR.TwistBaseChangeStatement → Laws4 :=
  fun h₁ h₂ h₃ h₄ => ⟨GlobalTheory.T.uniformisation_baseChange h₁ h₂ h₃ h₄, WeightPf.weightIndep, TLinPf.tLin_of h₂⟩
end GlobalTheory
