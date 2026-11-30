-- Prove2me | solution 1 for MeasureTheory.stoppedProcess_indicator_sub
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:05:18.732138+00:00
-- url     : https://prove2.me/submissions/7d992959-bcb8-472c-836f-0f8ef8e3e1b6

import Theorems.hex_92.hex_7c.Thm_Filter_EventuallyEq_indist
import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_0f.hex_22.Thm_MeasureTheory_stoppedProcess_indicator_add
import Theorems.hex_a9.hex_cb.Thm_ProbabilityTheory_Indistinguishable_ae_eq
import Theorems.hex_99.hex_f3.Thm_ProbabilityTheory_Indistinguishable_ae_eq_eval
import Theorems.hex_f9.hex_c0.Thm_ProbabilityTheory_Indistinguishable_fun_comp
import Theorems.hex_98.hex_38.Thm_ProbabilityTheory_Indistinguishable_fun_comp_u2082__p2m_74d3b7823b12
import Theorems.hex_05.hex_12.Thm_ProbabilityTheory_Indistinguishable_prodMk
import Theorems.hex_54.hex_fe.Thm_ProbabilityTheory_Indistinguishable_refl
import Theorems.hex_28.hex_60.Thm_ProbabilityTheory_Indistinguishable_rfl
import Theorems.hex_fe.hex_08.Thm_ProbabilityTheory_Indistinguishable_symm
import Theorems.hex_12.hex_84.Thm_ProbabilityTheory_Indistinguishable_trans
import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping



open MeasureTheory Filter
open scoped ENNReal Topology

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}



variable [LinearOrder ι]

theorem solution [AddGroup E] {s : Set Ω} :
    stoppedProcess (fun i ↦ s.indicator ((X - Y) i)) τ
      = stoppedProcess (fun i ↦ s.indicator (X i)) τ
        - stoppedProcess (fun i ↦ s.indicator (Y i)) τ := by
  ext t ω
  by_cases hω : ω ∈ s <;> simp [stoppedProcess, hω]
