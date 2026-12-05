-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveDriftZeroPhiFromUpperPassageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:18.592066+00:00
-- url     : https://prove2.me/submissions/8b766f8c-8173-4cb8-b8be-bad54bbc13bf

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hDrift : DriftsToPositiveInfinity P D.X) :
    Phi ψ 0 = 0 := by
  have hOne : (fun w => discountedAt 0 (tauPlus D.X 1 w)) =ᵐ[P] fun _ => (1 : ℝ) := by
    filter_upwards [hDrift] with w hw
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_atTop.1 hw) 2)
    let t := max T 1
    have htp : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
    have hx : 1 < D.X t w := one_lt_two.trans_le (hT t (le_max_left _ _))
    have hMem : (t : WithTop ℝ≥0) ∈
        {v : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = v ∧ 1 < D.X u w} :=
      ⟨t,htp,rfl,hx⟩
    have hFin : tauPlus D.X 1 w ≠ ⊤ := ne_of_lt ((sInf_le hMem).trans_lt (WithTop.coe_lt_top t))
    cases ht : tauPlus D.X 1 w with
    | top => exact (hFin ht).elim
    | coe u => simp [discountedAt]
  have hL := (sourceUpperPassageTransformV1 Ω P D ψ hψ).2 0 le_rfl 1 zero_le_one
  rw [integral_congr_ae hOne] at hL
  have he : Real.exp 0 = Real.exp (-Phi ψ 0) := by simpa using hL
  exact (neg_eq_zero.mp (Real.exp_injective he).symm)
