-- Prove2me | solution 1 for P2M_GlobalTheory_TorsionForm_Gauge_AdjConj_d10_smul__47eef06625bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:01:14.694345+00:00
-- url     : https://prove2.me/submissions/f07d7274-0d62-4093-9271-a2f7f44d2492

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
import Theorems.hex_82.hex_85.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_smul_decomp
import Theorems.hex_c1.hex_6a.Thm_GlobalTheory_TorsionForm_Pullback_dz_add_vector_scalar
import Theorems.hex_67.hex_f9.Thm_GlobalTheory_TorsionForm_Pullback_dz_real_smul_scalar
import Theorems.hex_28.hex_c7.Thm_GlobalTheory_TorsionForm_Pullback_dz_smul_I_scalar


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
theorem _root_.solution (f : Pt E g → ℂ) (P v : Pt E g) (z : ℂ) :
    d10 f P (z • v) = z • d10 f P v := by
  rw [smul_decomp z v, Pullback.dz_add_vector_scalar, Pullback.dz_real_smul_scalar, Pullback.dz_real_smul_scalar, Pullback.dz_smul_I_scalar,
    smul_decomp z (d10 f P v)]
end GlobalTheory.TorsionForm.Gauge.AdjConj
