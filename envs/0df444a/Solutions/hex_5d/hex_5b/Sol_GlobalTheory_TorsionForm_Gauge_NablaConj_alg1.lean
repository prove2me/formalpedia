-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.alg1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:00.729587+00:00
-- url     : https://prove2.me/submissions/0b02f624-ced3-452c-ad13-3c20f3b3617c

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution {k : ℕ} (φ' Y Di φ mY mY2 Gr : Matrix (Fin k) (Fin k) ℂ) :
    (1 / 2 : ℂ) • (((φ' * Y + φ * mY) * Di + φ * Y * Gr) +
      Complex.I • ((((-Complex.I) • φ') * Y + φ * mY2) * Di + φ * Y * (Complex.I • Gr))) =
      φ' * Y * Di + φ * ((1 / 2 : ℂ) • (mY + Complex.I • mY2)) * Di := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul, mul_neg,
    neg_mul, Complex.I_mul_I, neg_neg, neg_smul, Matrix.mul_assoc]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
end GlobalTheory.TorsionForm.Gauge.NablaConj
