-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.frozenReserveConditionalSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:44.611758+00:00
-- url     : https://prove2.me/submissions/1d2e2b1e-e434-4579-9eb7-a5de967fff86

import Theorems.hex_06.hex_df.Thm_AvramDividend_Classical_levy_increment_condExp_integrable_adapted_reserve_lipschitz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ u v, |f u-f v| ≤ K*|u-v|)
    (hBound : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (U : Ω → ℝ)
    (hU : Measurable[𝓕 s] U) (S : Set Ω) (hS : MeasurableSet[𝓕 s] S)
    (R : ℝ) (hR : 0 ≤ R) (hB : ∀ ω ∈ S, U ω ∈ Icc (-R) R) :
    (∫ ω in S, ∫ η, f (U ω+L.X (t-s) η) ∂P ∂P) =
      ∫ ω in S, f (U ω+(L.X t ω-L.X s ω)) ∂P := by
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
  calc
    _ = ∫ ω in S, ∫ η, f (Z ω+L.X (t-s) η) ∂P ∂P := by
      exact setIntegral_congr_fun hS₀ (fun ω hω => by rw [hZeq ω hω])
    _ = ∫ ω in S, (P[(fun η => f (Z η+(L.X t η-L.X s η))) | 𝓕 s]) ω ∂P :=
      integral_congr_ae (ae_restrict_of_ae hc.symm)
    _ = ∫ ω in S, f (Z ω+(L.X t ω-L.X s ω)) ∂P :=
      setIntegral_condExp (𝓕.le s) hPay hS
    _ = _ := setIntegral_congr_fun hS₀ (fun ω hω => by rw [hZeq ω hω])
