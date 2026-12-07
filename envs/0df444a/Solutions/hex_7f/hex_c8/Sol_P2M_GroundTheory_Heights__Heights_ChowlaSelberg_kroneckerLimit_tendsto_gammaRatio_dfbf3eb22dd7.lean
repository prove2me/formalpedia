-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_kroneckerLimit_tendsto_gammaRatio_dfbf3eb22dd7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:43.033489+00:00
-- url     : https://prove2.me/submissions/830d0d56-64dd-4cd4-80f4-2b0164012606

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_51.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_KroneckerSplitStatement
import Definitions.hex_20.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PowerIntegralStatement
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_ShiftedSumIntegralStatement
import Definitions.hex_02.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_CotangentSumStatement
import Definitions.hex_fb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LogEtaStatement
import Definitions.hex_fa.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_GammaZetaLimitStatement
import Definitions.hex_06.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PKroneckerLimit
import Theorems.hex_01.hex_f9.Thm_GroundTheory_Global_Elliptic_IsPeriodic_sub
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
theorem _root_.solution :
    Tendsto (fun s : ℝ ↦ √π * Real.Gamma (s - 1 / 2) / Real.Gamma s) (𝓝[>] 1) (𝓝 π) := by
  have hG12 : ContinuousAt Real.Gamma (1 - 1 / 2) :=
    (Real.differentiableAt_Gamma fun m h ↦ by
      have := (m.cast_nonneg : (0 : ℝ) ≤ m); linarith).continuousAt
  have hG1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h ↦ by
      have := (m.cast_nonneg : (0 : ℝ) ≤ m); linarith).continuousAt
  have hnum : ContinuousAt (fun s : ℝ ↦ √π * Real.Gamma (s - 1 / 2)) 1 :=
    continuousAt_const.mul (hG12.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl)
  have hcont : ContinuousAt (fun s : ℝ ↦ √π * Real.Gamma (s - 1 / 2) / Real.Gamma s) 1 :=
    hnum.div hG1 (by rw [Real.Gamma_one]; norm_num)
  have hval : √π * Real.Gamma (1 - 1 / 2) / Real.Gamma 1 = π := by
    rw [Real.Gamma_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  beta_reduce at h
  rwa [hval] at h
end GroundTheory.Heights₂.Heights.ChowlaSelberg
