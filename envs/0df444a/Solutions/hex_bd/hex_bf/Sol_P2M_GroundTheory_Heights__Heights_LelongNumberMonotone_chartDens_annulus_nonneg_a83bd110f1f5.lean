-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_chartDens_annulus_nonneg_a83bd110f1f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:29.399951+00:00
-- url     : https://prove2.me/submissions/d7e87b96-2fc5-4e43-993a-a4a2855d6a9c

import Mathlib
import Definitions.hex_b8.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarLelongAnnulus
import Definitions.hex_41.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegLogDensNonneg
import Definitions.hex_19.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarLelongMono
import Theorems.hex_6e.hex_00.Thm_P2M_GroundTheory_Heights__Heights_LelongNumberMonotone_maDens_logDistSq_nonneg_ddc4a8f49714
import Theorems.hex_bc.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_ne_of_mem_euclBall_diff_cbab76297a4b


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
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.LelongNumberMonotone
variable {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (d + 1)) (Fin n) ℂ}
namespace GroundTheory.Heights₂.Heights.LelongNumberMonotone
theorem _root_.solution (x : Fin n → ℂ) {r s : ℝ} (hr : 0 < r) (y : Fin (d + 1) → ℂ) :
    0 ≤ chartDens J A ((euclBall x s \ euclBall x r).indicator fun _ => 1) (fun _ => logDistSq x) y := by
  unfold chartDens sheetSum
  refine finsum_nonneg fun z => finsum_nonneg fun hz => ?_
  split_ifs with h
  · beta_reduce
    by_cases hza : z ∈ euclBall x s \ euclBall x r
    · rw [Set.indicator_of_mem hza, one_mul]
      have := maDens_logDistSq_nonneg x z h.choose (ne_of_mem_euclBall_diff hr hza) h.choose_spec
      rwa [hz.2] at this
    · rw [Set.indicator_of_notMem hza, zero_mul]
  · exact le_rfl
end GroundTheory.Heights₂.Heights.LelongNumberMonotone
