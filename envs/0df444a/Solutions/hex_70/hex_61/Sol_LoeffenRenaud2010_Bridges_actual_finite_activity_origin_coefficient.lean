-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_activity_origin_coefficient
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:30:56.302046+00:00
-- url     : https://prove2.me/submissions/5f23613c-c4e5-4256-93f8-eff4536a1730
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a6.hex_a1.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_mean_drift
import Theorems.hex_f2.hex_d7.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_scale_renewal
import Theorems.hex_d5.hex_cf.Thm_AvramDividend_Classical_scaleFunction_derivZeroPlus_nonneg
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q S K : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hσ : X.σ=0)
    (hfin : X.ν (Iio (0 : ℝ)) < ⊤)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν))
    (hth : K*(∫ y in Iio (0 : ℝ), -y ∂X.ν)+S*q ≤ X.drift) :
    0 ≤ LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K 0 := by
  obtain ⟨hbv,hmD⟩ :=
    LoeffenRenaud2010.Bridges.actual_finite_activity_mean_drift X hm hσ hfin
  have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hbv,Or.inl h⟩)
  let f := fun y => (q + LoeffenRenaud2010.jumpTail X.ν y)/X.drift
  have hW0 := LoeffenRenaud2010.Bridges.actual_finite_activity_scale_renewal X q hq W hW hσ hfin hd hlc 0 le_rfl
  change X.drift*W 0 = ∑' n, LoeffenRenaud2010.renewalPower f n 0 at hW0
  rw [tsum_eq_single 0] at hW0
  swap
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [LoeffenRenaud2010.renewalPower]
  have h1 : X.drift*W 0=1 := by simpa [LoeffenRenaud2010.renewalPower] using hW0
  have hn : 0 ≤ 1 - LoeffenRenaud2010.A W q (LoeffenRenaud2010.meanRate X) S K 0 := by
    have H := mul_le_mul_of_nonneg_right hth (hW.2.1 0 le_rfl)
    rw [h1] at H
    simp only [LoeffenRenaud2010.A,LoeffenRenaud2010.integratedScale,intervalIntegral.integral_same,
      mul_zero,add_zero,hmD]
    nlinarith [congrArg (fun u : ℝ => K*u) h1]
  have hd0 := AvramDividend.Classical.scaleFunction_derivZeroPlus_nonneg X q W hW
  by_cases h : derivZeroPlus W = ⊤
  · simp [LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,AvramDividend.Classical.divE,h]
  · simpa [LoeffenRenaud2010.F,AvramDividend.Classical.scaleDeriv,AvramDividend.Classical.divE,h] using
      div_nonneg hn (EReal.toReal_nonneg hd0)
