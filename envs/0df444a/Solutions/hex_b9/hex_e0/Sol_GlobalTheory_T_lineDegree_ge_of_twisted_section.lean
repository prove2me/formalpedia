-- Prove2me | solution 1 for GlobalTheory.T.lineDegree_ge_of_twisted_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:15.838152+00:00
-- url     : https://prove2.me/submissions/b3b84ae7-480f-4644-b686-fd0f5bcd71f6

import Mathlib
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSection
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_a8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAtOfNe
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_28.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeGeOfTwistedSectionStatement
import Theorems.hex_a5.hex_91.Thm_GlobalTheory_Nef_degLine_ge_of_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F → ∀ (n : ℕ) (h : Place k F → Matrix (Fin n) (Fin n) F), admitted h → ∀ (v₀ : Place k F) (π : F), π ≠ 0 → ord v₀ π = 1 → ∀ (e : ℤ) (p : Fin n → F), p ≠ 0 → (∀ (v : Place k F) (i : Fin n), v.1 ((twistAt v₀ (π ^ (-e)) h v).mulVec p i) ≤ 1) → e ≤ degLine h p := by
  first | exact @GlobalTheory.Nef.degLine_ge_of_twist | exact GlobalTheory.Nef.degLine_ge_of_twist | (intros; apply GlobalTheory.Nef.degLine_ge_of_twist <;> assumption)
end _root_.GlobalTheory.T
