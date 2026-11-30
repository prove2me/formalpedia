-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.per_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:44.16294+00:00
-- url     : https://prove2.me/submissions/647c38bf-da07-474a-9ce8-9c5473d32c91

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
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (l : Fl g) : per τ (-l) = -per τ l := by
  ext i
  simp only [per, Pi.neg_apply, Pi.add_apply, Matrix.vecMul, dotProduct, Complex.ofReal_neg,
    neg_mul, Finset.sum_neg_distrib]
  ring
end GlobalTheory.ThetaTranslateLocal
