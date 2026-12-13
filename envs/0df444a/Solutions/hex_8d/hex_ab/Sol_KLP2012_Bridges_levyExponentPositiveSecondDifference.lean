-- Prove2me | solution 1 for KLP2012.Bridges.levyExponentPositiveSecondDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:50.34097+00:00
-- url     : https://prove2.me/submissions/8ef64464-6b9f-407e-a173-5bf73b68ae21

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬X.HasMonotonePaths) (θ : ℝ) (hθ : 0≤θ) :
    0<X.ψ (θ+2)+X.ψ θ-2*X.ψ (θ+1) := by
  let ν := X.ν.restrict (Iio 0)
  let B (s y : ℝ) := Real.exp (s*y)-1-s*y*(Ioo (-1:ℝ) 1).indicator (fun _=>1) y
  let F (y : ℝ) := Real.exp (θ*y)*(1-Real.exp y)^2
  have hI (s : ℝ) (hs : 0 ≤ s) : Integrable (B s) ν := levy_compensated_jump_integrable_nonneg X s hs
  have hB (y : ℝ) : B (θ+2) y+B θ y-2*B (θ+1) y=F y := by
    dsimp only [B,F]
    rw [show (θ+2)*y=θ*y+(y+y) by ring,show (θ+1)*y=θ*y+y by ring,
      Real.exp_add (θ*y) (y+y),Real.exp_add y y,Real.exp_add (θ*y) y]
    ring
  have hJ : Integrable F ν := by
    apply (((hI (θ+2) (by linarith)).add (hI θ hθ)).sub
      ((hI (θ+1) (by linarith)).const_mul 2)).congr
    exact Eventually.of_forall hB
  have hQ : (∫ y,F y ∂ν)=(∫ y,B (θ+2) y ∂ν)+(∫ y,B θ y ∂ν)-2*(∫ y,B (θ+1) y ∂ν) := by
    simp_rw [← hB]
    have hS := integral_sub ((hI (θ+2) (by linarith)).add (hI θ hθ))
      ((hI (θ+1) (by linarith)).const_mul 2)
    simp only [Pi.add_apply] at hS
    rw [hS,integral_add (hI (θ+2) (by linarith)) (hI θ hθ),integral_const_mul]
  have hNon : 0≤∫ y,F y ∂ν := integral_nonneg (fun y=>by dsimp [F]; positivity)
  have E := fun s : ℝ => show X.ψ s=X.c*s+X.σ^2*s^2/2+∫ y,B s y ∂ν from rfl
  rw [E,E,E]
  have hEq : X.c*(θ+2)+X.σ^2*(θ+2)^2/2+(∫ y,B (θ+2) y ∂ν)+
      (X.c*θ+X.σ^2*θ^2/2+(∫ y,B θ y ∂ν))-
      2*(X.c*(θ+1)+X.σ^2*(θ+1)^2/2+(∫ y,B (θ+1) y ∂ν)) =
      X.σ^2+∫ y,F y ∂ν := by rw [hQ]; ring
  rw [hEq]
  by_cases hs : X.σ=0
  · have hν : X.ν≠0 := fun hz=>hX ⟨by simp [SpectrallyNegativeLevy.BoundedVariation,hs,hz],Or.inr hz⟩
    have hre : ν=X.ν := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff,show {y : ℝ | ¬ y∈Iio 0}=Ici 0 from by ext t; simp]
      exact X.ν_Ici
    have hPosν : 0<ν (Iio (0:ℝ)) := by
      have hu : ν univ≠0 := Measure.measure_univ_ne_zero.mpr (hre.symm ▸ hν)
      have hpν : 0<ν univ := bot_lt_iff_ne_bot.mpr hu
      change 0<X.ν.restrict (Iio (0:ℝ)) (Iio 0)
      rw [Measure.restrict_apply_self]
      simpa only [ν,Measure.restrict_apply_univ] using hpν
    have hPos : 0<∫ y,F y ∂ν := by
      apply (integral_pos_iff_support_of_nonneg (fun y=>by dsimp [F]; positivity) hJ).2
      exact hPosν.trans_le (measure_mono fun y hy=>by
        have hE : Real.exp y<1 := by exact Real.exp_lt_one_iff.mpr hy
        exact (mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hE))).ne')
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hPos
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) hNon
