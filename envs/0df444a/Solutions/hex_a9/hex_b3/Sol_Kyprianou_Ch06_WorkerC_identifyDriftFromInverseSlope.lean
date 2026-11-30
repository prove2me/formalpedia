-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.identifyDriftFromInverseSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:10:32.695129+00:00
-- url     : https://prove2.me/submissions/1192cd0c-ce96-412e-96b7-f14944e338ba

import Theorems.hex_7e.hex_d4.Thm_Kyprianou_Ch06_WorkerC_nnrealKilledExponentSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : NNReal → Ω → WithTop NNReal)
    (a k d : NNReal) (ν : Measure NNReal)
    (hMeas : ∀ t, Measurable (T t))
    (hInt : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : ℝ)) ∂ν) < ⊤)
    (hExp : ∀ s q : NNReal,
      (∫ w, if T s w = ⊤ then (0 : ℝ) else
        Real.exp (-(q : ℝ) * (T s w).untopD 0) ∂P) =
      Real.exp (-(s : ℝ) * ((k : ℝ) + (d : ℝ) * (q : ℝ) +
        (∫⁻ y : NNReal, ENNReal.ofReal
          (1 - Real.exp (-(q : ℝ) * (y : ℝ))) ∂ν).toReal)))
    (hSlope : ∀ᵐ w ∂P, (∃ δ : NNReal, 0 < δ ∧
      ∀ s : NNReal, s < δ → T s w ≠ ⊤) ∧
      Tendsto (fun t => (T t w).untopD 0 / t)
        (𝓝[Set.Ioi 0] 0) (𝓝 a)) :
    d = a := by
  let G (q : NNReal) (w : Ω) : ℝ :=
    if T q⁻¹ w = ⊤ then 0 else Real.exp (-(q : ℝ) * (T q⁻¹ w).untopD 0)
  have hInv : Tendsto (fun q : NNReal => q⁻¹) atTop (𝓝[Set.Ioi 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : NNReal)] with q hq
    exact inv_pos.mpr hq
  have hGmeas (q : NNReal) : Measurable (G q) := by
    apply Measurable.ite
    · exact measurableSet_eq_fun (hMeas _) measurable_const
    · exact measurable_const
    · exact Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp
          ((WithTop.measurable_untopD 0).comp (hMeas _))))
  have hBound (q : NNReal) (w : Ω) : ‖G q w‖ ≤ 1 := by
    unfold G
    split
    · simp
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg _))
        (NNReal.coe_nonneg _)
  have hLim : ∀ᵐ w ∂P, Tendsto (fun q => G q w) atTop
      (𝓝 (Real.exp (-(a : ℝ)))) := by
    filter_upwards [hSlope] with w hw
    obtain ⟨⟨δ, hδ, hfinite⟩, hsl⟩ := hw
    have hs := NNReal.tendsto_coe.mpr (hsl.comp hInv)
    have ht := Real.continuous_exp.continuousAt.tendsto.comp hs.neg
    apply ht.congr'
    filter_upwards [(tendsto_inv_atTop_zero : Tendsto
      (fun q : NNReal => q⁻¹) atTop (𝓝 0)).eventually (gt_mem_nhds hδ),
      eventually_gt_atTop (0 : NNReal)] with q hq hpos
    simp only [Function.comp_apply, G, if_neg (hfinite _ hq)]
    congr 1
    push_cast
    rw [div_eq_mul_inv, inv_inv]
    ring
  have hLeft := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω => (1 : ℝ))
    (Eventually.of_forall fun q => (hGmeas q).aestronglyMeasurable)
    (Eventually.of_forall fun q => ae_of_all P (hBound q))
    (integrable_const 1) hLim
  simp [integral_const] at hLeft
  have hRight := (Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope k d ν hInt).comp
    (NNReal.tendsto_coe_atTop.mpr (tendsto_id : Tendsto id atTop (atTop : Filter NNReal)))
  have hRightExp := Real.continuous_exp.continuousAt.tendsto.comp hRight.neg
  have hRight' : Tendsto (fun q => ∫ w, G q w ∂P) atTop
      (𝓝 (Real.exp (-(d : ℝ)))) := by
    apply hRightExp.congr'
    filter_upwards [eventually_gt_atTop (0 : NNReal)] with q hq
    rw [show (∫ w, G q w ∂P) = _ from hExp q⁻¹ q]
    simp only [Function.comp_apply, id_eq, NNReal.coe_inv]
    congr 1
    ring
  exact_mod_cast neg_injective (Real.exp_injective (tendsto_nhds_unique hRight' hLeft))
