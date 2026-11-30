-- Prove2me | solution 1 for ProbabilityTheory.singleton_indepSets_comap_iff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:06:35.023639+00:00
-- url     : https://prove2.me/submissions/69db2246-7a1a-40f9-b554-4ef04586beb9

import Theorems.hex_fb.hex_32.Thm_ENNReal_div_le_one_of_le
import Theorems.hex_a6.hex_aa.Thm_ENNReal_div_pow
import Theorems.hex_3a.hex_70.Thm_ENNReal_le_one_div_iff
import Theorems.hex_8c.hex_cb.Thm_ENNReal_ofReal_one_div
import Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
import Theorems.hex_6e.hex_37.Thm_ENNReal_rpow_iSup
import Theorems.hex_c2.hex_bb.Thm_ENNReal_sum_geometric_two_le
import Theorems.hex_a1.hex_9f.Thm_ENNReal_toReal_pos_of_one_le
import Theorems.hex_06.hex_90.Thm_MeasurableSpace_generateFrom_singleton_eq_comap_indicator_one
import Theorems.hex_e1.hex_bc.Thm_Metric_IsSeparated_pairwiseDisjoint_closedEBall
import Theorems.hex_c2.hex_4d.Thm_Metric_IsSeparated_pairwiseDisjoint_eball
import Theorems.hex_dc.hex_a4.Thm_Metric_nonempty_closedEBall
import Theorems.hex_4c.hex_c9.Thm_Module_finrank_ne_zero
import Theorems.hex_ea.hex_c8.Thm_Monotone_const_smul_of_nonneg
import Theorems.hex_65.hex_d9.Thm_Monotone_finset_sum
import Theorems.hex_52.hex_07.Thm_closedEBall_add_closedEBall
import Theorems.hex_dd.hex_75.Thm_div_left_injective_u2080__p2m_b04a3545c62b
import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.MetricSpace.MetricSeparated


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

attribute [fun_prop] aemeasurable_id'

namespace ProbabilityTheory

section covariance

end covariance

end ProbabilityTheory

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric



namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {𝓧 : Type*}
    {m𝓧 : MeasurableSpace 𝓧} {A : Set Ω} {X : Ω → 𝓧} (hX : Measurable X) (hA : MeasurableSet A) :
    IndepSets {A} {s | MeasurableSet[m𝓧.comap X] s} P ↔
      (A.indicator (1 : Ω → ℝ)) ⟂ᵢ[P] X := by
  rw [IndepFun_iff_Indep, ← generateFrom_singleton_eq_comap_indicator_one]
  constructor
  · exact IndepSets.indep (generateFrom_le (by simpa)) hX.comap_le (by simp [IsPiSystem])
      (@MeasurableSpace.isPiSystem_measurableSet _ (m𝓧.comap X)) rfl (by simp)
  · refine fun h ↦ Indep.indepSets ?_
    convert h
    simp
