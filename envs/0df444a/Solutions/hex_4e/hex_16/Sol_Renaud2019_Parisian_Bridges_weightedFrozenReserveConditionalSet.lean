-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.weightedFrozenReserveConditionalSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:00:28.268418+00:00
-- url     : https://prove2.me/submissions/7392ad1d-10b8-4988-a694-423e78d06fb4

import Theorems.hex_06.hex_df.Thm_AvramDividend_Classical_levy_increment_condExp_integrable_adapted_reserve_lipschitz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ u v, |f u-f v| ≤ K*|u-v|)
    (hBound : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (U : Ω → ℝ)
    (hU : Measurable[𝓕 s] U) (S : Set Ω) (hS : MeasurableSet[𝓕 s] S)
    (R : ℝ) (hR : 0 ≤ R) (hB : ∀ ω ∈ S, U ω ∈ Icc (-R) R)
    (w : Ω → ℝ) (hw : Measurable[𝓕 s] w) (hwb : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) :
    (∫ ω in S, w ω * (∫ η, f (U ω+L.X (t-s) η) ∂P) ∂P) =
      ∫ ω in S, w ω * f (U ω+(L.X t ω-L.X s ω)) ∂P := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hU₀ : Measurable U := hU.mono (𝓕.le s) le_rfl
  have hXs : Measurable (L.X s) := (L.adapted s).mono (𝓕.le s) le_rfl
  have hXt : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have hXstep : Measurable (L.X (t-s)) :=
    (L.adapted (t-s)).mono (𝓕.le (t-s)) le_rfl
  let Z (ω : Ω) := max (-R) (min R (U ω))
  have hZ : Measurable[𝓕 s] Z := measurable_const.max (measurable_const.min hU)
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hZb (ω : Ω) : Z ω ∈ Icc (-R) R := by
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hZI : Integrable Z P := Integrable.of_mem_Icc _ _ hZm.aemeasurable (ae_of_all _ hZb)
  have hInt (Y : Ω → ℝ) (hY : Measurable Y) : Integrable (fun ω => f (Y ω)) P :=
    Integrable.of_mem_Icc 0 1 (hf.comp hY).aemeasurable (ae_of_all _ fun ω => hBound (Y ω))
  have hPay := hInt _ (hZm.add (hXt.sub hXs))
  have hc := levy_increment_condExp_integrable_adapted_reserve_lipschitz L s t hst f hf K hK
    hLip (fun x => hInt _ (measurable_const.add hXstep)) Z hZ hZm hZI hPay
    (fun n => hInt _ ((SimpleFunc.measurable _).add (hXt.sub hXs)))
  have hS₀ := 𝓕.le s S hS
  have hZeq (ω : Ω) (hω : ω ∈ S) : Z ω = U ω := by
    simp [Z,min_eq_right (hB ω hω).2,max_eq_right (hB ω hω).1]
  let J (ω : Ω) := f (Z ω+(L.X t ω-L.X s ω))
  have hw₀ : Measurable w := hw.mono (𝓕.le s) le_rfl
  have hwJ : Integrable (w*J) P := by
    apply Integrable.of_mem_Icc (0:ℝ) 1
      (hw₀.mul (hf.comp (hZm.add (hXt.sub hXs)))).aemeasurable
    apply Eventually.of_forall
    intro ω
    have H := hBound (Z ω+(L.X t ω-L.X s ω))
    exact ⟨mul_nonneg (hwb ω).1 H.1,mul_le_one₀ (hwb ω).2 H.1 H.2⟩
  have hPull := condExp_mul_of_stronglyMeasurable_left
    (m := 𝓕 s) hw.stronglyMeasurable hwJ hPay
  calc
    _ = ∫ ω in S, w ω * (∫ η, f (Z ω+L.X (t-s) η) ∂P) ∂P := by
      exact setIntegral_congr_fun hS₀ (fun ω hω => by rw [hZeq ω hω])
    _ = ∫ ω in S, (P[w*J | 𝓕 s]) ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hPull, ae_restrict_of_ae hc] with ω h₁ h₂
      change w ω * (∫ η, f (Z ω+L.X (t-s) η) ∂P) = (P[w*J | 𝓕 s]) ω
      rw [h₁]
      exact congrArg (fun y => w ω*y) h₂.symm
    _ = ∫ ω in S, w ω * J ω ∂P :=
      setIntegral_condExp (𝓕.le s) hwJ hS
    _ = _ := setIntegral_congr_fun hS₀ (fun ω hω => by
      change w ω * f (Z ω+(L.X t ω-L.X s ω)) = _
      rw [hZeq ω hω])
