-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartFinite_hypotheses_inhabited_7cbc13f55384
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T09:54:54.919258+00:00
-- url     : https://prove2.me/submissions/0e4c50eb-0665-470d-aff1-1d1ccf619947

import Mathlib
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_51.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LineInhabitant
import Definitions.hex_65.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_StatementsSectionOrder
import Theorems.hex_d6.hex_53.Thm_P2M_GroundTheory_Heights__Heights_isPrime_span_qLine_075a81a8981f
import Theorems.hex_d8.hex_33.Thm_P2M_GroundTheory_Heights__Heights_specFirst_tLine_not_mem_ccadebe4d4f7
import Theorems.hex_79.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isChowForm_line_d0d771512121
import Theorems.hex_3f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isProjPrime_line_6c88d2fbf567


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
open MvPolynomial
noncomputable section
open LineChowForm
namespace GroundTheory.Heights₂.Heights
namespace ChartFinite
theorem _root_.solution :
    IsProjPrime (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) ∧
      IsChowForm (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) (1 + 1) (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) ℚ) ∧
      (Ideal.span {qLine}).IsPrime ∧
      specFirst (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) ℚ) tLine ∉ Ideal.span {qLine} :=
  ⟨isProjPrime_line, isChowForm_line, isPrime_span_qLine, specFirst_tLine_not_mem⟩
end ChartFinite
end GroundTheory.Heights₂.Heights
