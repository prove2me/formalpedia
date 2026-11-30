-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.AdjConj.sum_sum_sum_sum_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:27.913431+00:00
-- url     : https://prove2.me/submissions/084841d9-3d12-4b8a-b3ae-f723d649660f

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
theorem _root_.solution {X : Type} [AddCommMonoid X] (F : Fin g → Fin g → Fin g → Fin g → X) :
    ∑ a, ∑ c, ∑ e, ∑ d, F a c e d = ∑ e, ∑ d, ∑ a, ∑ c, F a c e d := by
  calc ∑ a, ∑ c, ∑ e, ∑ d, F a c e d = ∑ a, ∑ e, ∑ c, ∑ d, F a c e d := by
        congr 1; funext a; exact Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ c, ∑ d, F a c e d := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ d, ∑ c, F a c e d := by
        congr 1; funext e; congr 1; funext a; exact Finset.sum_comm
    _ = ∑ e, ∑ d, ∑ a, ∑ c, F a c e d := by
        congr 1; funext e; exact Finset.sum_comm
end GlobalTheory.TorsionForm.Gauge.AdjConj
