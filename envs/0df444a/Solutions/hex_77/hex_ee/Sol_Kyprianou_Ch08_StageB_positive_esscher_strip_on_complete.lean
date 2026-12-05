-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positive_esscher_strip_on_complete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:55:05.029644+00:00
-- url     : https://prove2.me/submissions/593609ee-5cb8-4a15-a72d-bd37b0242de8

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_42.hex_4e.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_density_martingale
import Theorems.hex_d2.hex_16.Thm_Kyprianou_Ch08_StageB_source_nonnegative_tilt_bounded_stop_balance
import Theorems.hex_db.hex_a3.Thm_Kyprianou_Ch08_StageB_source_halfline_exponential_occupation
import Theorems.hex_5f.hex_9e.Thm_Kyprianou_Ch08_StageB_one_sided_exponential_terminal_limit
import Theorems.hex_93.hex_a8.Thm_Kyprianou_Ch08_StageB_actual_down_overshoot_clock
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x c p : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hψc : ψ c < p) (hφc : c < Phi ψ p) :
    Integrable (downEsscherPayoff D.X p c x) P ∧
    (∫ w, downEsscherPayoff D.X p c x w ∂P) =
      Real.exp (c*x) * (1 + (p-ψ c) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y) -
      (p-ψ c)/(Phi ψ p-c)*W p x := by
  let T := downEsscherPayoff D.X p c x
  let τ := tauMinus (shifted D.X x) 0
  let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  let ξ : Ω → ℝ := fun w => x + D.X (r w) w
  let V (s : ℝ≥0) (w : Ω) := Real.exp (-p * (s : ℝ) + c * (x + D.X s w))
  obtain ⟨⟨F,hF,hStop⟩,ht,hm,hNeg,hEq⟩ := actual_down_overshoot_clock Ω P D ψ hψ x
  change Measurable τ at ht
  change Measurable ξ at hm
  change ∀ᵐ w ∂P, τ w ≠ ⊤ → ξ w ≤ 0 at hNeg
  change MeasureTheory.IsStoppingTime F τ at hStop
  change τ = tauMinus D.X (-x) at hEq
  have hTrep : T = fun w => if τ w = ⊤ then 0 else V (r w) w := by
    funext w
    unfold T downEsscherPayoff
    rw [← hEq]
    cases he : τ w with
    | top => simp
    | coe s =>
      have hne : (s : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
      simp only [hne, if_false, r, he, WithTop.untopD_coe, V]
      congr 2
      ring
  have hTm : Measurable T := by
    rw [hTrep]
    have hh : Measurable (fun w => -p*((r w : ℝ≥0) : ℝ) + c*ξ w) :=
      (measurable_const.mul (measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD 0).comp ht))).add
        (measurable_const.mul hm)
    exact Measurable.ite (measurableSet_eq_fun ht measurable_const) measurable_const hh.exp
  have hTI : Integrable T P := Integrable.of_bound hTm.aestronglyMeasurable 1 (by
    filter_upwards [hNeg] with w hw
    rw [hTrep]
    by_cases hf : τ w = ⊤
    · simp [hf]
    · dsimp only
      rw [if_neg hf,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (r w).coe_nonneg)
        (mul_nonpos_of_nonneg_of_nonpos hc (hw hf)))
  have hVI (s : ℝ≥0) : Integrable (V s) P := by
    by_cases hs : 0 < s
    · have hi : Integrable (fun w => Real.exp (c * D.X s w)) P := (hψ c s hc hs).1
      exact (hi.const_mul (Real.exp (-p * (s : ℝ) + c*x))).congr (Eventually.of_forall fun w => by
        dsimp [V]; rw [← Real.exp_add]; congr 1; ring)
    · have he : s = 0 := le_antisymm (le_of_not_gt hs) bot_le
      simp [V,he,D.levy.start_zero,integrable_const]
  obtain ⟨_,_,hMass⟩ := source_nonnegative_tilt_density_martingale Ω P D F hF ψ hψ c hc
  have hVS (s : ℝ≥0) : (∫ w, V s w ∂P) =
      Real.exp (c*x) * Real.exp ((ψ c-p)*(s : ℝ)) := by
    let Z (w : Ω) := Real.exp (c*D.X s w - ψ c*(s : ℝ))
    have hz : (∫ w, Z w ∂P) = 1 := hMass s
    calc
      _ = (Real.exp (c*x) * Real.exp ((ψ c-p)*(s : ℝ))) * (∫ w, Z w ∂P) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all P fun w => by
          dsimp [Z,V]; rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ = _ := by rw [hz,mul_one]
  have hVlim : Tendsto (fun n : ℕ => ∫ w, V n w ∂P) atTop (𝓝 0) := by
    have hZ : Tendsto (fun n : ℕ => (ψ c-p)*(n : ℝ)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hψc)).mpr tendsto_natCast_atTop_atTop
    have h := (Real.tendsto_exp_atBot.comp hZ).const_mul (Real.exp (c*x))
    simpa only [Function.comp_def, mul_zero, NNReal.coe_natCast, hVS] using h
  have hTlim := one_sided_exponential_terminal_limit P τ ht V hVI (fun _ _ => Real.exp_nonneg _) hVlim T hTI
    (fun w hf => by rw [hTrep]; exact if_neg hf) (fun w hw => by rw [hTrep]; exact if_pos hw)
  let G (s : ℝ) := ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w}, V s.toNNReal w ∂P
  obtain ⟨hGI,hGE⟩ := source_halfline_exponential_occupation Ω P D ψ hψ W hW p c x hp hc hx hφc
  change IntegrableOn G (Ioi (0 : ℝ)) volume at hGI
  change (∫ s in Ioi (0 : ℝ), G s) = _ at hGE
  have hStep (n : ℕ) : (∫ w, V ((min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w ∂P) =
      Real.exp (c*x) + (ψ c-p)*(∫ s in (0 : ℝ)..(n : ℝ), G s) := by
    simpa only [NNReal.coe_natCast] using
      source_nonnegative_tilt_bounded_stop_balance Ω P D F hF ψ hψ p c x hc n τ hStop
  have hB := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hGI
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hlim2 : Tendsto (fun n : ℕ => ∫ w, V ((min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w ∂P)
      atTop (𝓝 (Real.exp (c*x)+(ψ c-p)*(∫ s in Ioi (0 : ℝ), G s))) := by
    simpa only [hStep] using (hB.const_mul (ψ c-p)).const_add (Real.exp (c*x))
  refine ⟨hTI,?_⟩
  change (∫ w, T w ∂P) = _
  rw [tendsto_nhds_unique hTlim hlim2, hGE]
  ring
