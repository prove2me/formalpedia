-- Prove2me | solution 1 for GlobalTheory.T.howeDualityUnitarySubstitutionSpan_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:46.269383+00:00
-- url     : https://prove2.me/submissions/8f4a8c31-c40f-4f6c-a0bf-0cdac9e7f0ec

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweDualityUnitarySubstitutionSpanUnit
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_00.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweDualityUnitarySubstitutionSpanUnitStatement
import Theorems.hex_d1.hex_39.Thm_GlobalTheory_HoweOne_howeSpan_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HoweSpan Unit := by
  first | exact @GlobalTheory.HoweOne.howeSpan_unit | exact GlobalTheory.HoweOne.howeSpan_unit | (intros; apply GlobalTheory.HoweOne.howeSpan_unit <;> assumption)
end _root_.GlobalTheory.T
