-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.finiteActivityVolterraNoStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:20.280884+00:00
-- url     : https://prove2.me/submissions/b9d5809e-0981-467c-b981-939feeffe336

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b7.hex_e4.Thm_Noba2018_Periodic_Bridges_finiteActivityVolterraLaplaceNoStanding
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_c5.hex_cc.Thm_AvramDividend_Classical_scaleFunction_jump_convolution_weighted_integrable_finite_activity
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic intervalIntegral
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hFinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    (∀ x > 0, IntervalIntegrable (fun z => ∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν)
      volume 0 x) ∧
    ∀ x : ℝ, 0 < x →
      L.drift * W x = 1 + (q + (L.ν (Iio (0 : ℝ))).toReal) *
        (∫ z in (0 : ℝ)..x, W z) -
          ∫ z in (0 : ℝ)..x, (∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν) := by
  let J := fun z : ℝ => ∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν
  have hd : 0 < L.drift := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  obtain ⟨θ,hθ,hθx⟩ := p2m81_bv_driftpos_eventual_psi_above_no_standing_public L q hq hd hBV
  have hJw := scaleFunction_jump_convolution_weighted_integrable_finite_activity L q W hW θ hθ
    (hθx θ le_rfl) hFinite
  have hJloc (x : ℝ) (hx : 0 < x) : IntervalIntegrable J volume 0 x := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
    have H := hJw.mono_set (show Ioc (0 : ℝ) x ⊆ Ioi 0 from Ioc_subset_Ioi_self)
    have hMeas : AEStronglyMeasurable J (volume.restrict (Ioc (0 : ℝ) x)) := by
      have he : J = fun y => Real.exp (θ*y) * (Real.exp (-(θ*y)) * J y) := by
        funext y
        rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
      rw [he]
      exact (by fun_prop : Continuous (fun y : ℝ => Real.exp (θ*y))).aestronglyMeasurable.mul H.aestronglyMeasurable
    refine (H.const_mul (Real.exp (θ*x))).mono' hMeas ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=x))] with y hy
    rw [Real.norm_eq_abs]
    change |J y| ≤ Real.exp (θ*x)*(Real.exp (-(θ*y))*J y)
    have hJ0 : 0 ≤ J y := by
      apply MeasureTheory.integral_nonneg_of_ae
      exact ae_of_all _ fun z => by
        change 0 ≤ W (y+z)
        by_cases H : 0 ≤ y+z
        · exact hW.2.1 _ H
        · rw [hW.1 _ (lt_of_not_ge H)]
    rw [abs_of_nonneg hJ0]
    calc
      J y = Real.exp (θ*y)*(Real.exp (-(θ*y))*J y) := by
        rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hθ))
        (mul_nonneg (Real.exp_nonneg _) hJ0)
  have hPrim (F : ℝ → ℝ) (H : ∀ x > 0, IntervalIntegrable F volume 0 x) :
      ContinuousOn (fun x : ℝ => ∫ z in (0 : ℝ)..x, F z) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    have hxp : 0 ≤ x+1 := by linarith
    have hp := continuousOn_primitive_interval' (H (x+1) (by linarith))
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (x+1))
    rw [uIcc_of_le hxp] at hp
    have hmem : x ∈ Icc (0 : ℝ) (x+1) := ⟨hx'.le,by linarith⟩
    exact ((hp x hmem).continuousAt (Icc_mem_nhds hx' (by linarith))).continuousWithinAt
  have hWloc (x : ℝ) (hx : 0 < x) : IntervalIntegrable W volume 0 x :=
    (hW.2.2.1.mono (fun y hy => (show y ∈ Icc (0 : ℝ) x from hy).1)).intervalIntegrable_of_Icc hx.le
  have hCW := (hW.2.2.1.mono Ioi_subset_Ici_self)
  obtain ⟨b,hLap⟩ := Noba2018.Periodic.Bridges.finiteActivityVolterraLaplaceNoStanding L hL q hq W hW hBV hFinite
  refine ⟨hJloc,?_⟩
  exact continuousOn_Ioi_eq_of_laplace_eq_signed (fun x => L.drift * W x)
    (fun x => 1 + (q + (L.ν (Iio (0 : ℝ))).toReal) * (∫ z in (0 : ℝ)..x, W z) -
      (∫ z in (0 : ℝ)..x, J z)) b (continuousOn_const.mul hCW)
    ((continuousOn_const.add (continuousOn_const.mul (hPrim W hWloc))).sub (hPrim J hJloc))
    (fun θ hθ => by simpa only [J,neg_mul,mul_assoc] using hLap θ hθ)
