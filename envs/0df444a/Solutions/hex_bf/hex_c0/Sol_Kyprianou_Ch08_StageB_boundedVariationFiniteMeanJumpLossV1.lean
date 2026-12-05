-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.boundedVariationFiniteMeanJumpLossV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:55.770648+00:00
-- url     : https://prove2.me/submissions/3005528e-542b-4b32-a551-7c24045f943a

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_68.hex_fa.Thm_Kyprianou_Ch08_StageB_boundedVariationTripletLaplaceJumpLossV1
import Theorems.hex_a5.hex_3f.Thm_Kyprianou_Ch08_StageB_rightLogMGFSlopeOfFiniteMeanV1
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
    (X : Ω → ℝ) (hX : Integrable X P)
    (a : ℝ) (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Ici (0 : ℝ)) = 0) (hBV : HasBoundedVariationTriplet 0 ν)
    (hMGF : ∀ b : ℝ, 0 ≤ b →
      Integrable (fun w => Real.exp (b*X w)) P ∧
      (∫ w, Real.exp (b*X w) ∂P) = Real.exp (tripletLaplace a 0 ν b)) :
    (∫⁻ z, ENNReal.ofReal (-z) ∂ν) =
      ENNReal.ofReal (bvDrift a ν - ∫ w, X w ∂P) ∧
    0 ≤ bvDrift a ν - ∫ w, X w ∂P := by
  let L := 𝓝[>] (0 : ℝ)
  let m := ∫ w, X w ∂P
  let d := bvDrift a ν
  let G := fun (b z : ℝ) => (1-Real.exp (b*z))/b
  have hExp : Integrable (fun w => Real.exp (X w)) P := by
    simpa only [one_mul] using (hMGF 1 zero_le_one).1
  have hSlope : Tendsto (fun b => tripletLaplace a 0 ν b / b) L (𝓝 m) := by
    apply (rightLogMGFSlopeOfFiniteMeanV1 P X hX hExp).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hb' : 0 < b := hb
    rw [(hMGF b hb'.le).2, Real.log_exp]
  have hLoss : Tendsto (fun b => ∫ z, G b z ∂ν) L (𝓝 (d-m)) := by
    apply (tendsto_const_nhds.sub hSlope).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hb' : 0 < b := hb
    have hh := (boundedVariationTripletLaplaceJumpLossV1 a ν hν hneg hBV b hb').2.2
    change tripletLaplace a 0 ν b / b = d - (∫ z, G b z ∂ν) at hh
    change d - tripletLaplace a 0 ν b / b = _
    linarith
  have hn : 0 ≤ d-m := by
    apply ge_of_tendsto hLoss
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hb' : 0 < b := hb
    exact integral_nonneg_of_ae (boundedVariationTripletLaplaceJumpLossV1 a ν hν hneg hBV b hb').2.1
  have hEN : Tendsto (fun b => ∫⁻ z, ENNReal.ofReal (G b z) ∂ν)
      L (𝓝 (ENNReal.ofReal (d-m))) := by
    apply ((ENNReal.continuous_ofReal.tendsto (d-m)).comp hLoss).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
    have hb' : 0 < b := hb
    obtain ⟨hi,hn,_⟩ := boundedVariationTripletLaplaceJumpLossV1 a ν hν hneg hBV b hb'
    exact ofReal_integral_eq_lintegral_ofReal hi hn
  have hPoint (z : ℝ) : Tendsto (fun b => ENNReal.ofReal (G b z)) L (𝓝 (ENNReal.ofReal (-z))) := by
    apply (ENNReal.continuous_ofReal.tendsto (-z)).comp
    have hd : HasDerivAt (fun b : ℝ => 1 - Real.exp (b*z)) (-z) 0 := by
      have hmul : HasDerivAt (fun b : ℝ => b*z) z 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const z
      simpa only [zero_mul, Real.exp_zero, one_mul, mul_one] using hmul.exp.const_sub (1 : ℝ)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hd.hasDerivWithinAt (s := Ioi 0))
    simpa only [G, slope_fun_def_field, sub_zero, zero_mul, Real.exp_zero, sub_self] using hs
  have hUpper : (∫⁻ z, ENNReal.ofReal (-z) ∂ν) ≤ ENNReal.ofReal (d-m) := by
    have hf := lintegral_liminf_le (μ := ν) (u := L)
      (f := fun b z => ENNReal.ofReal (G b z)) (fun b => by dsimp [G]; fun_prop)
    simp_rw [(hPoint _).liminf_eq, hEN.liminf_eq] at hf
    exact hf
  refine ⟨le_antisymm hUpper ?_, hn⟩
  apply le_of_tendsto hEN
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with b hb
  have hb' : 0 < b := hb
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  change (1-Real.exp (b*z))/b ≤ -z
  apply (div_le_iff₀ hb').mpr
  linarith [Real.add_one_le_exp (b*z)]
