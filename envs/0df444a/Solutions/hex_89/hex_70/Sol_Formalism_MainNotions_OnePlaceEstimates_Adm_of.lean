-- Prove2me | solution 1 for Formalism.MainNotions.OnePlaceEstimates.Adm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:25.064081+00:00
-- url     : https://prove2.me/submissions/59c974f7-a7f1-4843-96c8-90e54f744515

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_6e.hex_4b.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_gauge_of
import Theorems.hex_4f.hex_03.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_rtt_of
import Theorems.hex_09.hex_74.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_det_of
import Theorems.hex_6a.hex_6d.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_dual_of
import Theorems.hex_c9.hex_5e.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_wave_of
import Theorems.hex_89.hex_d1.Thm_Formalism_MainNotions_RadialRules_crystalline_lift_of_theorem_c
import Theorems.hex_75.hex_a3.Thm_Formalism_MainNotions_RadialChainStatements_restriction_dimension_of_division
import Theorems.hex_72.hex_3c.Thm_Formalism_MainNotions_BlockEstimateTheorem_restriction_dimension_of_division
import Theorems.hex_1c.hex_42.Thm_Formalism_MainNotions_HereditaryPositivity_restriction_dimension_of_division
import Theorems.hex_9f.hex_ed.Thm_Formalism_MainNotions_RadialRuleConsequences_restriction_dimension_of_division
import Theorems.hex_a4.hex_6d.Thm_Formalism_MainNotions_OnePlaceEstimates_integrality_of_commutation
import Theorems.hex_41.hex_95.Thm_Formalism_MainNotions_OnePlaceEstimates_restriction_dimension_of_division
import Theorems.hex_8d.hex_67.Thm_Formalism_MainNotions_OnePlaceEstimates_crystalline_lift_of_theorem_c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
namespace Formalism.MainNotions
namespace OnePlaceEstimates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (CB Co Cd C0 CA Cg₁ Cg₂ c C₁ : ℝ) (Ks : ℕ)
    (E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq : ℝ) (h : ChoiceOfModulusAndDiscriminant.aux₃ D CB) (hE : RadialRuleConsequences.Conclusion2 D C0 CA)
    (hb : HereditaryPositivity.aux₃ D Gm Ks E₀ Eg E₁ E₂ E₃) (hR : OnePlaceEstimates.Rest D Gm CB Co Cd Cg₁ Cg₂ c C₁ Cs C₃)
    (h22 : OnePlaceEstimates.adm22 D Ch Cg Cq) :
    OnePlaceEstimates.admitted D Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq := by
  obtain ⟨r1, r4a, r7b, r8a, r11, r12, r13s, r15s, r17s, r17u, r18, r18d, r19, r20, r21, r2d⟩ := hR
  exact ⟨r1, ChoiceOfModulusAndDiscriminant.gauge_of h, OnePlaceEstimates.integrality_of_commutation D CB h, ⟨r4a, ChoiceOfModulusAndDiscriminant.rtt_of h⟩, ChoiceOfModulusAndDiscriminant.det_of h, OnePlaceEstimates.restriction_dimension_of_division D CB h,
    ⟨ChoiceOfModulusAndDiscriminant.dual_of h, r7b⟩, ⟨r8a, ChoiceOfModulusAndDiscriminant.wave_of h⟩, OnePlaceEstimates.crystalline_lift_of_theorem_c D CB h, hE, r11, r12, hb.2.1, hb.2.2.1, hb.2.2.2, r13s, r15s,
    r17s, r17u, r18, r18d, r19, r20, r21, h22, r2d⟩
end OnePlaceEstimates
end Formalism.MainNotions
