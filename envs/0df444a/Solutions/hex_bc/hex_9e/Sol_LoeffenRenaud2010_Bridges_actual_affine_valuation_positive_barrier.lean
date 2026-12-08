-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_affine_valuation_positive_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:27:34.811718+00:00
-- url     : https://prove2.me/submissions/df4eed75-689d-4184-b798-81d38be2d79e

import Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
import Theorems.hex_25.hex_38.Thm_LoeffenRenaud2010_lemma31
import Theorems.hex_67.hex_e0.Thm_LoeffenRenaud2010_Bridges_actual_avram_barrier_esscher_transform
import Theorems.hex_e7.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_barrier_terminal_moments_from_transform
import Theorems.hex_69.hex_ec.Thm_LoeffenRenaud2010_Bridges_scale_esscher_base_at_zero
import Theorems.hex_75.hex_bf.Thm_LoeffenRenaud2010_Bridges_actual_avram_right_continuous_terminal_geometry
import Theorems.hex_52.hex_3e.Thm_LoeffenRenaud2010_Bridges_affine_terminal_integral_split
import Theorems.hex_b3.hex_fb.Thm_LoeffenRenaud2010_Bridges_strategy_value_realize_finite_rewards
import Theorems.hex_dd.hex_b6.Thm_LoeffenRenaud2010_Bridges_barrier_affine_valuation_algebra
import Theorems.hex_81.hex_31.Thm_LoeffenRenaud2010_Bridges_finite_mean_avram_psi_right_derivative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K b x : ℝ)
    (hb : 0 < b) (hx : 0 ≤ x) (hxb : x ≤ b) (hdb : 0 < deriv W b) :
    LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by
  let D := barrierStrategy X x b
  let T (w : Ω) := ruinTime X x D w
  let m := LoeffenRenaud2010.meanRate X
  let I := LoeffenRenaud2010.integratedScale W
  let d := deriv W b
  let C (r y : ℝ) := Real.exp (r*y) * Kyprianou.Ch08.Zscale (q-X.ψ r)
        (Kyprianou.Ch08.tiltedScale r W) y
  let Z (y : ℝ) := y - m*I y + q*(∫ z in (0 : ℝ)..y, I z)
  have hWC := hW.2.2.1
  have hWm := hW.2.2.2.1
  have hWn := hW.2.1
  obtain ⟨hD,hcash⟩ := Loeffen2008.Full.proposition_one X hX hcomplete q hq W hW hreg b x hb.le hx
  have hR (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => D s w) (Ici t) t :=
    AvramDividend.Classical.barrierStrategy_right_continuous_of_le X x b hxb w t
  obtain ⟨had,_,hneg,_⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry X x q hx D hD hR
  have hI := (LoeffenRenaud2010.lemma31 X hX hcomplete q hq W hW hreg hmean).2 b x hx hxb
  have hT : Measurable T := AvramDividend.Classical.ruinTime_measurable X x D hD.1
  have hY : Measurable (LoeffenRenaud2010.terminalSurplus X x D) := by
    have hL (w : Ω) (t : ℝ≥0) : rightLimit D t w = D t w :=
      AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous D w t (hD.1.2.1 w) (hR w t)
    have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
      (riskProcess X x D)
      (fun t => (measurable_const.add ((X.adapted t).mono (𝓕.le t) le_rfl)).sub
        ((hD.1.2.2.2 t).mono (𝓕.le t) le_rfl))
      (fun w t => (continuousWithinAt_const.add (X.rightCont w t)).sub (hR w t))
    have H (w : Ω) : LoeffenRenaud2010.terminalSurplus X x D w =
        riskProcess X x D (T w).toNNReal w := by
      change x + X.X (T w).toNNReal w - rightLimit D (T w).toNNReal w = _
      rw [hL]
      rfl
    rw [show LoeffenRenaud2010.terminalSurplus X x D = _ from funext H]
    exact hJ.comp ((ENNReal.measurable_toNNReal.comp hT).prodMk measurable_id)
  have hψ0 : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hψ := LoeffenRenaud2010.Bridges.finite_mean_avram_psi_right_derivative X hmean
  have hc := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hDW : HasDerivAt W d b :=
    ((hreg.differentiableOn (by norm_num) b hb).differentiableAt (Ioi_mem_nhds hb)).hasDerivAt
  have hBase (y : ℝ) (hy : 0 ≤ y) : C 0 y = 1+q*I y ∧
       HasDerivWithinAt (fun r => C r y) (Z y) (Ici 0) 0 :=
    LoeffenRenaud2010.Bridges.scale_esscher_base_at_zero W X.ψ y q m hy hψ0 hψ hWC hWn hWm
  obtain ⟨hs,hd⟩ := LoeffenRenaud2010.Bridges.actual_barrier_terminal_moments_from_transform
    X q x hq.le D hT hY hneg hI (fun r => C r x) (fun r => C r b) X.ψ
    (W x) (W b) d (Z x) (Z b) m hψ0 hψ (hBase x hx).2 (hBase b hb.le).2
    (fun r hr0 => LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_transform
      X q φ hq hφ hr hc hψ0 W hW x b r hx hxb hb hr0 hDW hdb.ne')
  obtain ⟨hAff,hSplit⟩ := LoeffenRenaud2010.Bridges.affine_terminal_integral_split X q x S K hq.le D hT hI
  refine ⟨had,?_⟩
  have hCast : (dividendValue X q x D).toReal = W x / d := by
    rw [hcash]
    simp [AvramDividend.Classical.barrierValue,hxb,not_lt_of_ge hx,divE,scaleDeriv,hb.ne',d,
      ENNReal.toReal_ofReal (div_nonneg (hWn x hx) hdb.le)]
  have hCashFinite : dividendValue X q x D ≠ ⊤ := by rw [hcash]; exact ENNReal.ofReal_ne_top
  rw [LoeffenRenaud2010.Bridges.strategy_value_realize_finite_rewards X q x S K hx D hCashFinite hAff,
    hCast,hSplit,hs,hd,(hBase x hx).1,(hBase b hb.le).1]
  have hWint : ∀ y ≥ (0 : ℝ), IntervalIntegrable W volume 0 y :=
    fun y hy => (hWC.mono (show Icc 0 y ⊆ Ici 0 from fun _ hh => hh.1)).intervalIntegrable_of_Icc hy
  have hIc : ContinuousOn I (Icc 0 x) := by
    have H := intervalIntegral.continuousOn_primitive_interval' (hWint x hx)
      (left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) x)
    change ContinuousOn (fun y => ∫ z in (0 : ℝ)..y, W z) (Icc 0 x)
    simpa only [Set.uIcc_of_le hx] using H
  have hIint : IntervalIntegrable I volume 0 x := hIc.intervalIntegrable_of_Icc hx
  rw [LoeffenRenaud2010.Bridges.barrier_affine_valuation_algebra W q m S K b x hx hxb (hWint x hx) hIint]
  simp only [scaleDeriv, hb.ne', if_false, divE, EReal.coe_ne_top, EReal.toReal_coe]
  congr 1
  dsimp [Z,I,d]
  ring
