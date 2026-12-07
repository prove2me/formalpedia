-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_shiftedSum_20a8a284245a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:52.559838+00:00
-- url     : https://prove2.me/submissions/34b6a258-09fe-437d-a638-799b517ff636

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit
import Theorems.hex_c5.hex_83.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_rpow_neg_le_d94f18399022
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open Filter Topology Set
open scoped Real UpperHalfPlane ModularForm
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (hT : ShiftedSumIntegral.Statement) {a : ℝ} (ha : 0 < a)
    (u : ℝ) :
    Tendsto (fun s : ℝ ↦ ∑' n : ℤ, (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-s)) (𝓝[>] 1)
      (𝓝 (∑' n : ℤ, (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-1 : ℝ))) := by
  have hX : ∀ n : ℤ, 0 < ((n : ℝ) + u) ^ 2 + a ^ 2 := fun n ↦ by positivity
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℤ ↦ (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-1 : ℝ) +
      (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-2 : ℝ))
    ((hT a u 1 ha (by norm_num)).1.add (hT a u 2 ha (by norm_num)).1) (fun n ↦ ?_) ?_
  · have : ContinuousAt (fun s : ℝ ↦ (((n : ℝ) + u) ^ 2 + a ^ 2) ^ (-s)) 1 :=
      continuousAt_const.rpow continuousAt_neg (Or.inl (hX n).ne')
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs n
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX n).le _)]
    exact kroneckerLimit_rpow_neg_le (hX n) hs.1.le hs.2.le
end GroundTheory.Heights₂.Heights.ChowlaSelberg
