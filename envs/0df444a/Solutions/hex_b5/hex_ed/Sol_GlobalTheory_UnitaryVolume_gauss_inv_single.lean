-- Prove2me | solution 1 for GlobalTheory.UnitaryVolume.gauss_inv_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:53.566687+00:00
-- url     : https://prove2.me/submissions/8fe341e9-10cd-4e74-9e3f-1f45395107a1

import Mathlib
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussDensSphere
import Definitions.hex_af.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsClosedEmbeddingOrthogonalUnitaryRealPlace
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureQuotientUnitaryJVectorStabiliserStatement
import Definitions.hex_7e.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEq
import Theorems.hex_d1.hex_44.Thm_GlobalTheory_UnitaryVolume_mul_conjTranspose_self
import Theorems.hex_93.hex_d1.Thm_GlobalTheory_UnitaryVolume_row_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
open GlobalTheory GlobalTheory.UnitaryVolume
theorem solution {n : ℕ} (g : Formalism.REAL.UJ (allPos (n + 1))) :
    gauss ((uMat g)⁻¹ *ᵥ (Pi.single 0 1 : Fin (n + 1) → ℂ)) = Real.exp (-1) := by
  rw [Matrix.inv_eq_right_inv (mul_conjTranspose_self g), gauss]
  congr 2
  rw [← row_norm g 0]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.mulVec_single_one, Matrix.conjTranspose_apply]
