-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.page_form_of_theorem_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:04.998662+00:00
-- url     : https://prove2.me/submissions/f86c73f7-7a65-4c3c-9af4-a5b4af534db6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra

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
theorem _root_.solution {large₂ : SizeData₂ D} {X : Prov D B P} {H : KHyp} {C2 A2 CR CT : ℝ}
    (h : Conclusion1 large₂ X H C2 A2 CR CT) : RankScaledBoundOfParametersCondition large₂ X H C2 A2 CR CT := by
  intro j h1 h2 S ka wL wF T nP nW h0 nus hH _
  exact h j h1 h2 S ka wL wF T nP nW h0 nus hH
end Formalism.MainNotions.WeightAlgebra
