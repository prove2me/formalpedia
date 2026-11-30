-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.thetaExp_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:40:40.307798+00:00
-- url     : https://prove2.me/submissions/4f46af80-6010-44c0-9696-85f5b059ebb3

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.ThetaTranslateLocal
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (l : Fl g) (z : Fin g → ℂ) :
    thetaExp τ ((-1 : ℤ) • l) ((-1 : ℤ) • z) = thetaExp τ l z := by
  have h1 : (fun i => (((-l) (Sum.inl i) : ℝ) : ℂ)) = -fun i => ((l (Sum.inl i) : ℝ) : ℂ) := by
    ext i; simp
  rw [neg_one_smul, neg_one_smul]
  simp only [thetaExp, h1, Matrix.neg_vecMul, neg_dotProduct, dotProduct_neg, neg_neg]
end GlobalTheory.ThetaTranslateLocal
