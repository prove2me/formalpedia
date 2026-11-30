-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:02.439142+00:00
-- url     : https://prove2.me/submissions/58ee8a73-67c6-42f4-b501-4f919fbf63dc

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSet
namespace GroundTheory.Heights₂.Heights.SliceLevelSet
theorem _root_.solution {n d : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (F : (Fin n → ℂ) → ((Fin d → ℂ) → Fin n → ℂ) → ℝ) (y : Fin d → ℂ) :
    0 ≤ sheetSum I A (fun x s => |F x s|) y := by
  unfold sheetSum
  refine finsum_nonneg fun x => finsum_nonneg fun _ => ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl
end GroundTheory.Heights₂.Heights.SliceLevelSet
