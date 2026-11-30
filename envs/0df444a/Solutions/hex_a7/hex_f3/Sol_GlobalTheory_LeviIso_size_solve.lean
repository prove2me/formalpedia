-- Prove2me | solution 1 for GlobalTheory.LeviIso.size_solve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:23:02.057233+00:00
-- url     : https://prove2.me/submissions/65422e05-e023-4a6f-973b-26c0a05141a4

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplementaryBlockUnitaryFormsStatement
import Definitions.hex_8e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteGLHaarMeasureEqPiLocalStatement
import Definitions.hex_e8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingRearrangePiProdMeasuresStatement
import Definitions.hex_a6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlacesMatchIsomorphicCMInstancesStatement
import Definitions.hex_de.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFlagBlockFixingLatticeStatement
import Definitions.hex_52.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnBlocksSpanFlagFlagAdaptedLatticeBasisStatement
import Definitions.hex_71.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeQSaturatedIsotropicFlagPosStatement
import Definitions.hex_39.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNullStatement
import Definitions.hex_ba.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSaturatedIsotropicFlagOfAdaptedBasisStatement
import Definitions.hex_5e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTotallyIsotropicFlagComplexifiedSaturatedFlagStatement
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMoveStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_f1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasure
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open Formalism.REAL (Jm UJ muG)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso
namespace GlobalTheory.LeviIso
theorem _root_.solution {f k : ℕ} (hf : 1 ≤ f) (hk : 1 ≤ k) {s t D : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : 0 < D)
    (h : t ^ f = s ^ f * D ^ (-(1 : ℝ) / (2 * k))) :
    t = (D / s ^ (2 * f * k)) ^ (-(1 / (2 * (f : ℝ) * k))) := by
  have hf' : (f : ℝ) ≠ 0 := by positivity
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h1 := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_rpow hD] at h1
  apply Real.log_injOn_pos ht (Real.rpow_pos_of_pos (by positivity) _)
  rw [Real.log_rpow (by positivity), Real.log_div hD.ne' (by positivity), Real.log_pow]
  push_cast
  field_simp
  field_simp at h1
  linarith
end GlobalTheory.LeviIso
