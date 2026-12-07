-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.immigration_flow_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:17:03.487413+00:00
-- url     : https://prove2.me/submissions/9cb0d940-3bd0-45ba-86c5-403c3cd3eb57

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (I : Immigration.Parameters)
    (ρ : ℝ) (D : ℝ → ℝ) (hDc : ContinuousOn D (Ioi 0))
    (hDg : ∀ r : ℝ, 0 < r → ρ ≤ D r)
    (hPhi : ∀ r : Time, 0 < r → Immigration.phi I r = ENNReal.ofReal (D (r : ℝ) - ρ))
    (t θ : Time) (hU : ∀ s : ℝ, 0 ≤ s → 0 < u s θ) :
    (∫⁻ s in Icc (0 : ℝ) (t : ℝ), Immigration.phi I
      (Real.toNNReal (u ((t - Real.toNNReal s : Time) : ℝ) θ)) ∂volume) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), D (u s θ) - ρ) ∧
      0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D (u s θ) - ρ := by
  let J := Icc (0 : ℝ) (t : ℝ)
  let g := fun s : ℝ => D (u s θ) - ρ
  let R := fun s : ℝ => (t : ℝ) - s
  let f := g ∘ R
  have hG (s : ℝ) (hs : s ∈ J) : 0 ≤ g s := sub_nonneg.mpr (hDg _ (hU s hs.1))
  have hRg : MapsTo R J J := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hF (s : ℝ) (hs : s ∈ J) : 0 ≤ f s := hG _ (hRg hs)
  have hMeas : ContinuousOn g J := by
    have huC : ContinuousOn (fun s => u s θ) J := fun s hs =>
      ((hu.2 s hs.1 θ).2.continuousWithinAt).mono (fun _ h => h.1)
    exact (hDc.comp huC (fun s hs => hU s hs.1)).sub continuousOn_const
  have hf : ContinuousOn f J :=
    hMeas.comp ((continuous_const.sub continuous_id : Continuous R).continuousOn) hRg
  have hfI : IntegrableOn f J (volume : Measure ℝ) :=
    hf.integrableOn_compact isCompact_Icc
  have hEq : (∫ s in (0 : ℝ)..(t : ℝ), f s) = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
    change (∫ s in (0 : ℝ)..(t : ℝ), g ((t : ℝ)-s)) = _
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  constructor
  · calc
      _ = ∫⁻ s in J, ENNReal.ofReal (f s) ∂volume := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro s hs
        have hNs : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1
        have hLE : s.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe,hNs]
          exact hs.2
        have hSub : ((t - s.toNNReal : Time) : ℝ) = R s := by
          rw [NNReal.coe_sub hLE,hNs]
        have hp : 0 < u (R s) θ := hU _ (hRg hs).1
        change Immigration.phi I (Real.toNNReal (u ((t - Real.toNNReal s : Time) : ℝ) θ)) = ENNReal.ofReal (f s)
        rw [hSub,hPhi _ (Real.toNNReal_pos.mpr hp),Real.coe_toNNReal _ hp.le]
        rfl
      _ = ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), g s) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hfI
          ((ae_restrict_mem measurableSet_Icc).mono hF)]
        change ENNReal.ofReal (∫ s in Icc (0 : ℝ) (t : ℝ), f s) = _
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le t.coe_nonneg,hEq]
  · rw [intervalIntegral.integral_of_le t.coe_nonneg,← integral_Icc_eq_integral_Ioc]
    exact setIntegral_nonneg measurableSet_Icc hG
