-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IncIdealBelow_hypotheses_inhabited_3c2608617fee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T10:01:11.530794+00:00
-- url     : https://prove2.me/submissions/a5d980a8-df44-4965-83c4-b9164196ba49

import Mathlib
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_51.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LineInhabitant
import Definitions.hex_65.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_StatementsSectionOrder
import Theorems.hex_e4.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_line_chow_415cb9fc03c2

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
namespace IncIdealBelow
theorem _root_.solution :
    IsProjPrime (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) ∧
      IsChowForm (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) (1 + 1) (D2 : MvPolynomial (Fin (1 + 1) × Fin 2) ℚ) :=
  line_chow
end IncIdealBelow
end GroundTheory.Heights₂.Heights
