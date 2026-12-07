-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_proof_3c11658a40d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:22:43.008024+00:00
-- url     : https://prove2.me/submissions/449de75c-a260-4f33-9ff2-f724a7f5720b

import Mathlib
import Definitions.hex_01.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfDiscr
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
import Definitions.hex_61.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_PSqfDiscr
import Theorems.hex_d7.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_discr_eq_c154bed14844
import Theorems.hex_1e.hex_51.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_discr_eq_34f7353273f2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Rows
namespace GroundTheory.Heights₂.Heights.Rows
namespace SqfDiscr
theorem _root_.solution : SqfDiscr.Statement := by
  intro d hsq hd4 K _ _ hK x hx
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  exact SqfDiscr.discr_eq hsq hd4 hx
end SqfDiscr
end GroundTheory.Heights₂.Heights.Rows
