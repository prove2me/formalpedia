-- Prove2me | solution 1 for GlobalTheory.T.fourier_coefficient_holomorphic_in_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:31.6603+00:00
-- url     : https://prove2.me/submissions/b9291184-7cf5-4463-bcbd-af6d765b2492

import Mathlib
import Definitions.hex_45.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBase
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_64.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBaseStatement
import Theorems.hex_b5.hex_e5.Thm_GlobalTheory_differentiableOn_coef_of_holomorphic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (h : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ h (cov U g) → ∀ n : Fin g → ℤ, DifferentiableOn ℂ (coef h n) U := by
  first | exact @GlobalTheory.differentiableOn_coef_of_holomorphic | exact GlobalTheory.differentiableOn_coef_of_holomorphic | (intros; apply GlobalTheory.differentiableOn_coef_of_holomorphic <;> assumption)
end _root_.GlobalTheory.T
