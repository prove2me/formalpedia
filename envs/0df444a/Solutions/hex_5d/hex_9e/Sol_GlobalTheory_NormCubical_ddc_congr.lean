-- Prove2me | solution 1 for GlobalTheory.NormCubical.ddc_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:26.996888+00:00
-- url     : https://prove2.me/submissions/292b4f40-0335-44bc-97a5-d5f7460278ea

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric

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
open GlobalTheory GlobalTheory.NormCubical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.NormCubical
theorem _root_.solution {u u' : Pt E g → ℝ} {P : Pt E g} (h : u =ᶠ[nhds P] u') (v w : Pt E g) :
    ddc u P v w = ddc u' P v w := by
  have key : ∀ a : Pt E g, (fun Q => fderiv ℝ u Q a) =ᶠ[nhds P] (fun Q => fderiv ℝ u' Q a) := by
    intro a
    filter_upwards [h.eventuallyEq_nhds] with Q hQ
    rw [hQ.fderiv_eq]
  simp only [ddc, (key _).fderiv_eq]
end GlobalTheory.NormCubical
