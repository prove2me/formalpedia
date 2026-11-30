-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartFracSeparable_hypotheses_inhabited_full_653807377711
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:43.901226+00:00
-- url     : https://prove2.me/submissions/22235e95-47ce-4999-aeff-6bf36f08f2f3

import Mathlib
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_00.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PIncIdealBelow
import Definitions.hex_1a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartLocDomain
import Definitions.hex_ad.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartKernel
import Definitions.hex_80.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartIncDomain
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Definitions.hex_a2.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
import Theorems.hex_79.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isChowForm_line_d0d771512121
import Theorems.hex_3f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isProjPrime_line_6c88d2fbf567
import Theorems.hex_2d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_SectionLine_linearFormX1_ne_zero_7f7180d46aac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial LineChowForm SectionLine
noncomputable section
open ChartFracSeparableInhabited
namespace GroundTheory.Heights₂.Heights
namespace ChartFracSeparable
theorem _root_.solution (F : Type) [Field F] [PerfectField F]
    (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    IsProjPrime (⊥ : Ideal (MvPolynomial (Fin 2) F)) ∧
      IsChowForm (⊥ : Ideal (MvPolynomial (Fin 2) F)) (1 + 1) (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) F) ∧
      linForm (coeffX1 F) ∉ (⊥ : Ideal (MvPolynomial (Fin 2) F)) ∧
      IsDomain (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p) ∧
      Function.Injective (algebraMap (Localization.AtPrime p)
        (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) :=
  ⟨isProjPrime_line, isChowForm_line, linearFormX1_ne_zero F, line_domain F p⟩
end ChartFracSeparable
end GroundTheory.Heights₂.Heights
