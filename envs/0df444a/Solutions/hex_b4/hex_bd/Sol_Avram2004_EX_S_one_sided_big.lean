-- Prove2me | solution 1 for Avram2004.EX.S_one_sided_big
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:07.670137+00:00
-- url     : https://prove2.me/submissions/b1649ea6-3dd4-49e7-bdc7-ceb487371077

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs
import Theorems.hex_cf.hex_a2.Thm_Avram2004_EX_S_Tminus_le
import Theorems.hex_90.hex_1c.Thm_Avram2004_EX_S_one_sided

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.CBIG

open Avram2004.Markov92562e40 Avram2004.EX

lemma analytic_weighted {α : Type*} [MeasurableSpace α] (μ : Measure α) (g Y : α → ℝ)
    (hg : Integrable g μ) (hg0 : ∀ a, 0 ≤ g a) (hY : AEMeasurable Y μ) (hYb : ∀ a, Y a ≤ 0) :
    AnalyticOnNhd ℝ (fun v => ∫ a, g a * Real.exp (v * Y a) ∂μ) (Ioi 0) := by
  set ν := μ.withDensity (fun a => ENNReal.ofReal (g a)) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hg.2
  have hYν : AEMeasurable Y ν := hY.mono_ac (withDensity_absolutelyContinuous _ _)
  have heq : (fun v => ∫ a, g a * Real.exp (v * Y a) ∂μ) = mgf Y ν := by
    funext v
    rw [mgf, hν, integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp [ENNReal.toReal_ofReal (hg0 a)]
  have hsub : Ioi (0 : ℝ) ⊆ interior (integrableExpSet Y ν) := by
    refine interior_maximal (fun t ht => ?_) isOpen_Ioi
    show Integrable (fun a => Real.exp (t * Y a)) ν
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun a => ?_)
    · exact (Real.measurable_exp.comp_aemeasurable (hYν.const_mul t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (hYb a)
  rw [heq]
  exact (analyticOnNhd_mgf).mono hsub

lemma analytic_I {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    AnalyticOnNhd ℝ (fun v => ∫ y in (0 : ℝ)..x, Real.exp (-(v * y)) * WW P X q y) (Ioi 0) := by
  have hW : WW P X q = Wq P X q := W_eq_Wq 𝓕 P X hX hq
  have hint : IntegrableOn (Wq P X q) (Ioc 0 x) :=
    W_integrableOn_Ioc_of_scale (isScaleFun_Wq' 𝓕 P X hX hq) x
  have h := analytic_weighted (volume.restrict (Ioc 0 x)) (Wq P X q) (fun y => -|y|) hint
    (Wq_nonneg 𝓕 P X hX hq) (by fun_prop) (fun a => neg_nonpos.mpr (abs_nonneg a))
  refine h.congr isOpen_Ioi (fun v _ => ?_)
  rw [intervalIntegral.integral_of_le hx.le, hW]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  show Wq P X q y * Real.exp (v * -|y|) = Real.exp (-(v * y)) * Wq P X q y
  rw [abs_of_pos hy.1, mul_comm, mul_neg]

lemma analytic_dslope {f : ℝ → ℝ} {U : Set ℝ} (_hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U) {κ : ℝ}
    (hκ : κ ∈ U) : AnalyticOnNhd ℝ (dslope f κ) U := by
  intro v hv
  by_cases hvk : v = κ
  · subst hvk
    obtain ⟨p, hp⟩ := hf v hv
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h1 : AnalyticAt ℝ (fun w => (f w - f κ) / (w - κ)) v :=
      ((hf v hv).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hvk)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hvk] with w hw
    rw [dslope_of_ne _ hw, slope_def_field]

theorem S_one_sided_big_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hvk : kap P X q < v) (hx : 0 < x) :
    ∫ ω, wexp X q v x (Exit.Tminus x X 0 ω) ω ∂P =
      ZZ P X q v x - (Shared.psi P X v - q) / (v - kap P X q) * WW P X q x := by
  set κ := kap P X q with hκdef
  have hκ : 0 < κ := kap_pos 𝓕 P X hX hq
  set T := Exit.Tminus x X 0 with hT
  set v0 := κ / 2 with hv0
  have hv0pos : 0 < v0 := by positivity
  have hv0κ : v0 < κ := by linarith
  have hS0 := S_one_sided 𝓕 P X hX hq le_rfl hκ hx
  have hS1 := S_one_sided 𝓕 P X hX hq hv0pos.le hv0κ hx

  set g : Ω → ℝ := fun ω => wexp X q 0 x (T ω) ω with hg
  set Y : Ω → ℝ := fun ω => Real.log (wexp X q v0 x (T ω) ω / wexp X q 0 x (T ω) ω) / v0 with hY
  have hrep : ∀ (w : ℝ) (ω : Ω), wexp X q w x (T ω) ω = g ω * Real.exp (w * Y ω) := by
    intro w ω
    simp only [hg, hY]
    cases hTω : T ω with
    | top => simp [wexp]
    | coe t =>
      simp only [wexp]
      have : Real.exp (-q * (t : ℝ) + v0 * (x + X t ω)) / Real.exp (-q * (t : ℝ) + 0 * (x + X t ω))
          = Real.exp (v0 * (x + X t ω)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [this, Real.log_exp, mul_div_cancel_left₀ _ hv0pos.ne', ← Real.exp_add]
      congr 1; ring
  have hYle : ∀ ω, Y ω ≤ 0 := by
    intro ω
    simp only [hY]
    cases hTω : T ω with
    | top => simp [wexp]
    | coe t =>
      simp only [wexp]
      have hle : x + X t ω ≤ 0 := S_Tminus_le hX.isSNLevy x 0 ω t hTω
      have : Real.exp (-q * (t : ℝ) + v0 * (x + X t ω)) / Real.exp (-q * (t : ℝ) + 0 * (x + X t ω))
          = Real.exp (v0 * (x + X t ω)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [this, Real.log_exp, mul_div_cancel_left₀ _ hv0pos.ne']
      exact hle
  have hg0 : ∀ ω, 0 ≤ g ω := by
    intro ω; simp only [hg]
    cases T ω with
    | top => simp [wexp]
    | coe t => simp only [wexp]; exact (Real.exp_pos _).le
  have hgi : Integrable g P := hS0.1
  have hYm : AEMeasurable Y P := by
    have h1 := hS1.1.aemeasurable
    have h0 := hS0.1.aemeasurable
    exact ((h1.div h0).log).div_const v0

  set L : ℝ → ℝ := fun w => ∫ ω, wexp X q w x (T ω) ω ∂P with hL
  have hLan : AnalyticOnNhd ℝ L (Ioi 0) := by
    have := analytic_weighted P g Y hgi hg0 hYm hYle
    refine this.congr isOpen_Ioi (fun w _ => ?_)
    simp only [hL, hrep]
  set R : ℝ → ℝ := fun w => ZZ P X q w x - dslope (Shared.psi P X) κ w * WW P X q x with hR
  have hψ := psi_analytic 𝓕 P X hX
  have hRan : AnalyticOnNhd ℝ R (Ioi 0) := by
    intro w hw
    have hI := analytic_I 𝓕 P X hX hq hx w hw
    have hds := analytic_dslope isOpen_Ioi hψ (show κ ∈ Ioi (0:ℝ) from hκ) w hw
    have hexp : AnalyticAt ℝ (fun w : ℝ => Real.exp (w * x)) w :=
      analyticAt_rexp.comp (analyticAt_id.mul analyticAt_const)
    have hZZ : AnalyticAt ℝ (fun w => ZZ P X q w x) w := by
      simp only [ZZ]
      exact hexp.mul (analyticAt_const.add ((analyticAt_const.sub (hψ w hw)).mul hI))
    exact hZZ.sub (hds.mul analyticAt_const)

  have hψκ : Shared.psi P X κ = q := psi_kap 𝓕 P X hX hq
  have hdsl : ∀ w, w ≠ κ → dslope (Shared.psi P X) κ w = (Shared.psi P X w - q) / (w - κ) := by
    intro w hw
    rw [dslope_of_ne _ hw, slope_def_field, hψκ]
  have hsmall : ∀ w ∈ Ioo 0 κ, L w = R w := by
    intro w hw
    have h := (S_one_sided 𝓕 P X hX hq hw.1.le hw.2 hx).2
    rw [← hκdef] at h
    simp only [hL, hR]
    rw [h, hdsl w hw.2.ne]
    have h1 : κ - w ≠ 0 := sub_ne_zero.mpr hw.2.ne'
    have h2 : w - κ ≠ 0 := sub_ne_zero.mpr hw.2.ne
    congr 1
    congr 1
    field_simp
    ring
  have hev : L =ᶠ[𝓝 v0] R := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hv0pos, hv0κ⟩] with w hw
    exact hsmall w hw
  have hall := hLan.eqOn_of_preconnected_of_eventuallyEq hRan isPreconnected_Ioi
    (show v0 ∈ Ioi (0:ℝ) from hv0pos) hev
  have hvpos : 0 < v := lt_trans hκ hvk
  have := hall (show v ∈ Ioi (0:ℝ) from hvpos)
  simp only [hL, hR] at this
  rw [this, hdsl v hvk.ne']


end Avram2004.EX.CBIG

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q v x : ℝ} (hq : 0 < q) (hvk : kap P X q < v) (hx : 0 < x) :
    ∫ ω, wexp X q v x (Exit.Tminus x X 0 ω) ω ∂P =
      ZZ P X q v x - (Shared.psi P X v - q) / (v - kap P X q) * WW P X q x :=
  @Avram2004.EX.CBIG.S_one_sided_big_pf Ω m 𝓕 P _ X hX q v x hq hvk hx
