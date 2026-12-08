-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrivalMeasureBalance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:31:47.314811+00:00
-- url     : https://prove2.me/submissions/64c07c49-98b2-4aa2-8e32-0106e848a549

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W V : ℝ → ℝ)
    (b x : ℝ) (hb : 0 ≤ b) (hθ : 0 < phi L (q+r)) (hg : 0 < g L q r W b)
    (hW : Monotone W) (hWnon : ∀ t ≥ 0, 0 ≤ W t)
    (hV : Measurable V) (K : Measure ℝ)
    (hBelow : ∀ z ≤ b, profile L q r W V b z = r*W z/(phi L (q+r)*g L q r W b))
    (hDen : K = ENNReal.ofReal r • (volume.restrict (Ici 0)).withDensity
      (fun y : ℝ => ENNReal.ofReal (Real.exp (-(phi L (q+r))*y)*V x - V (x-y))))
    (hNon : ∀ y ≥ 0, 0 ≤ Real.exp (-(phi L (q+r))*y)*V x - V (x-y))
    (hBal : let θ := phi L (q+r)
      let A := r/(θ*g L q r W b)
      let f := fun y : ℝ => A*W (min b y)+max 0 (y-b)
      let d := fun y : ℝ => Real.exp (-θ*y)*V x - V (x-y)
      IntegrableOn (fun y => d y*f y) (Ici 0) ∧
        r*(∫ y in Ici (0:ℝ), d y*f y) = profile L q r W V b x) :
    0 ≤ profile L q r W V b x ∧
      ENNReal.ofReal (profile L q r W V b x) =
        ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) + ENNReal.ofReal (profile L q r W V b (min b y)) ∂K := by
  let θ := phi L (q+r)
  let A := r/(θ*g L q r W b)
  let f := fun y : ℝ => A*W (min b y)+max 0 (y-b)
  let d := fun y : ℝ => Real.exp (-θ*y)*V x - V (x-y)
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hA : 0 ≤ A := div_nonneg hr.le (mul_nonneg hθ.le hg.le)
  have hF (y : ℝ) (hy : y ∈ Ici (0:ℝ)) : 0 ≤ f y :=
    add_nonneg (mul_nonneg hA (hWnon _ (le_min hb hy))) (le_max_left _ _)
  have hD (y : ℝ) (hy : y ∈ Ici (0:ℝ)) : 0 ≤ d y := hNon y hy
  have hn : 0 ≤ᵐ[μ] (fun y => d y*f y) := by
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall (fun y hy => ?_))
    exact mul_nonneg (hD y hy) (hF y hy)
  refine ⟨?_,?_⟩
  · rw [← hBal.2]
    exact mul_nonneg hr.le (integral_nonneg_of_ae hn)
  · have hf : Measurable f :=
      (measurable_const.mul (hW.measurable.comp (measurable_const.min measurable_id))).add
        (measurable_const.max (measurable_id.sub measurable_const))
    have hd : Measurable d :=
      ((measurable_const.mul measurable_id).exp.mul_const (V x)).sub
        (hV.comp (measurable_const.sub measurable_id))
    have hPoint (y : ℝ) (hy : y ∈ Ici (0:ℝ)) :
        ENNReal.ofReal (max 0 (y-b)) + ENNReal.ofReal (profile L q r W V b (min b y)) =
          ENNReal.ofReal (f y) := by
      have hh : profile L q r W V b (min b y) = A*W (min b y) := by
        rw [hBelow _ (min_le_left _ _)]
        dsimp [A,θ]
        ring
      rw [hh,← ENNReal.ofReal_add (le_max_left _ _) (mul_nonneg hA (hWnon _ (le_min hb hy)))]
      exact congrArg ENNReal.ofReal (add_comm _ _)
    have hAE : ∀ᵐ y ∂μ.withDensity (fun y => ENNReal.ofReal (d y)), y ∈ Ici (0:ℝ) := by
      apply (withDensity_absolutelyContinuous _ _).ae_le
      exact ae_restrict_mem measurableSet_Ici
    rw [hDen,lintegral_smul_measure,smul_eq_mul]
    change ENNReal.ofReal (profile L q r W V b x) =
      ENNReal.ofReal r * (∫⁻ y, _ ∂μ.withDensity (fun y => ENNReal.ofReal (d y)))
    calc
      _ = ENNReal.ofReal r * ENNReal.ofReal (∫ y, d y*f y ∂μ) := by
        rw [← ENNReal.ofReal_mul hr.le]
        exact congrArg ENNReal.ofReal hBal.2.symm
      _ = ENNReal.ofReal r * (∫⁻ y, ENNReal.ofReal (d y*f y) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hBal.1 hn]
      _ = ENNReal.ofReal r * (∫⁻ y, ENNReal.ofReal (d y)*ENNReal.ofReal (f y) ∂μ) := by
        congr 1
        apply lintegral_congr_ae
        exact (ae_restrict_mem measurableSet_Ici).mono (fun y hy => ENNReal.ofReal_mul (hD y hy))
      _ = ENNReal.ofReal r * (∫⁻ y, ENNReal.ofReal (f y) ∂μ.withDensity (fun y => ENNReal.ofReal (d y))) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal hf.ennreal_ofReal]
        rfl
      _ = _ := by congr 1; exact lintegral_congr_ae (hAE.mono fun y hy => (hPoint y hy).symm)
