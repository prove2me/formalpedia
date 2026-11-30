-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.AdjConj.d10_comp_continuousLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:55.116131+00:00
-- url     : https://prove2.me/submissions/3c9d4477-b2ab-43b0-859d-2acdc53338d1

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat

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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.AdjConj
theorem _root_.solution {m : ℕ} (f : Pt E g → Ext m) (R : Pt E g → Pt E g) (P v : Pt E g)
    (hR : DifferentiableAt ℂ R P) (hf : DifferentiableAt ℝ f (R P)) :
    d10 (fun Q => f (R Q)) P v = d10 f (R P) (fderiv ℝ R P v) := by
  have hc : fderiv ℝ (fun Q => f (R Q)) P = (fderiv ℝ f (R P)).comp (fderiv ℝ R P) :=
    fderiv_comp P hf (hR.restrictScalars ℝ)
  have hRr : fderiv ℝ R P = (fderiv ℂ R P).restrictScalars ℝ := hR.fderiv_restrictScalars ℝ
  simp only [d10, hc, ContinuousLinearMap.comp_apply, hRr, ContinuousLinearMap.coe_restrictScalars',
    map_smul]
end GlobalTheory.TorsionForm.Gauge.AdjConj
