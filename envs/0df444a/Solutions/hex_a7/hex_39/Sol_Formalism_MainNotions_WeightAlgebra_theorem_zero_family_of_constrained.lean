-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.theorem_zero_family_of_constrained
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:30:02.596511+00:00
-- url     : https://prove2.me/submissions/3179471e-57c4-4144-8065-4501b10ebabb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Theorems.hex_58.hex_99.Thm_Formalism_MainNotions_WeightAlgebra_theorem_zero_family_of_page_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.WeightAlgebra
theorem _root_.solution {𝒪 : ObjClass} {K : KAdm} {H : KHyp} {Ch Ah Cq Aq C2 A2 CR : ℝ} {eps : ℝ}
    {Fm : Formalism.MainNotions.FamP eps} {CH : ℝ} (ht : TieC K H Ch Ah Cq Aq C2 A2 CR) (hC : Fm.CP = C2) (hA : Fm.eP = A2)
    (h : RankScaledBoundConstrainedFamily 𝒪 K H Ch Ah Cq Aq C2 A2 CR Fm CH) : PeriodFamilyStatement 𝒪 K H Ch Ah Cq Aq C2 A2 CR Fm CH := by
  intro BF PF XF hO hAd
  exact theorem_zero_family_of_page_form Fm BF PF XF H CR hC hA (h ht BF PF XF hO hAd)
end Formalism.MainNotions.WeightAlgebra
