-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.theorem_zero_family_of_page_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:00.20693+00:00
-- url     : https://prove2.me/submissions/fa594b58-5e04-4835-9813-c853f22af82f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Theorems.hex_f4.hex_93.Thm_Formalism_MainNotions_WeightAlgebra_pageAt_fam
import Theorems.hex_6f.hex_43.Thm_Formalism_MainNotions_WeightAlgebra_theorem_zero_of_page_form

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (BF : WeightFamilies.ProvF Fm)
  (PF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), ModuliIntegralCharts.Prov (Fm.D x i))
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Prov (Fm.D x i) (BF x hx i) (PF x hx i))
namespace Formalism.MainNotions.WeightAlgebra
theorem _root_.solution (H : KHyp) {C2 A2 : ℝ} (CR : ℝ) (hC : Fm.CP = C2) (hA : Fm.eP = A2)
    (h : RankScaledBoundFamily Fm BF PF XF H C2 A2 CR) : ConclusionF1 Fm BF PF XF H C2 A2 CR := by
  obtain ⟨x0, hx0⟩ := h
  exact ⟨x0, fun x hx hxx i => theorem_zero_of_page_form (pageAt_fam Fm hC hA x hx i) (hx0 x hx hxx i)⟩
end Formalism.MainNotions.WeightAlgebra
