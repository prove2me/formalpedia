-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.positiveCausalTriangleFubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:46:35.861202+00:00
-- url     : https://prove2.me/submissions/bb48093a-b61d-4b9f-b126-b97c7fb586a2

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution (V ρ : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hV : IntervalIntegrable V volume 0 s) (hρ : IntervalIntegrable ρ volume 0 s) :
    (∫ y in (0 : ℝ)..s, V y*(∫ u in (0:ℝ)..(s-y), ρ u)) =
    ∫ u in (0 : ℝ)..s, ρ u*(∫ y in (0:ℝ)..(s-u), V y) := by
  let S := Ioc (0 : ℝ) s
  let μ : Measure ℝ := volume.restrict S
  let D := {p : ℝ × ℝ | p.1+p.2 ≤ s}
  let K := D.indicator (fun p : ℝ × ℝ => V p.1*ρ p.2)
  have hD : MeasurableSet D := by
    exact (measurable_fst.add measurable_snd) measurableSet_Iic
  have hVI : Integrable V μ := by
    change IntegrableOn V (Ioc (0:ℝ) s)
    exact hV.1
  have hρI : Integrable ρ μ := by
    change IntegrableOn ρ (Ioc (0:ℝ) s)
    exact hρ.1
  have hK : Integrable K (μ.prod μ) := (hVI.mul_prod hρI).indicator hD
  have band (a : ℝ) (ha : a ∈ S) : S ∩ Iic (s-a) = Ioc 0 (s-a) := by
    ext b
    change (0 < b ∧ b ≤ s) ∧ b ≤ s-a ↔ 0 < b ∧ b ≤ s-a
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,h.2.trans (sub_le_self _ ha.1.le)⟩,h.2⟩
  have row (y : ℝ) (hy : y ∈ S) :
      (∫ u, K (y,u) ∂μ) = V y*(∫ u in (0:ℝ)..(s-y), ρ u) := by
    have H (u : ℝ) : K (y,u) = (Iic (s-y)).indicator (fun z => V y*ρ z) u := by
      change D.indicator (fun p : ℝ × ℝ => V p.1*ρ p.2) (y,u) = _
      by_cases h : y+u ≤ s
      · have hk : u ∈ Iic (s-y) := mem_Iic.mpr (by linarith)
        rw [indicator_of_mem (show (y,u) ∈ D from h),indicator_of_mem hk]
      · have hk : u ∉ Iic (s-y) := fun he => h (by linarith [show u ≤ s-y from he])
        rw [indicator_of_notMem (show (y,u) ∉ D from h),indicator_of_notMem hk]
    simp_rw [H]
    change (∫ u in S, (Iic (s-y)).indicator (fun z => V y*ρ z) u) = _
    rw [setIntegral_indicator measurableSet_Iic,band y hy,intervalIntegral.integral_of_le (sub_nonneg.mpr hy.2),
      integral_const_mul]
  have col (u : ℝ) (hu : u ∈ S) :
      (∫ y, K (y,u) ∂μ) = ρ u*(∫ y in (0:ℝ)..(s-u), V y) := by
    have H (y : ℝ) : K (y,u) = (Iic (s-u)).indicator (fun z => ρ u*V z) y := by
      change D.indicator (fun p : ℝ × ℝ => V p.1*ρ p.2) (y,u) = _
      by_cases h : y+u ≤ s
      · have hk : y ∈ Iic (s-u) := mem_Iic.mpr (by linarith)
        rw [indicator_of_mem (show (y,u) ∈ D from h),indicator_of_mem hk,mul_comm]
      · have hk : y ∉ Iic (s-u) := fun he => h (by linarith [show y ≤ s-u from he])
        rw [indicator_of_notMem (show (y,u) ∉ D from h),indicator_of_notMem hk]
    simp_rw [H]
    change (∫ y in S, (Iic (s-u)).indicator (fun z => ρ u*V z) y) = _
    rw [setIntegral_indicator measurableSet_Iic,band u hu,intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2),
      integral_const_mul]
  simp only [intervalIntegral.integral_of_le hs]
  change (∫ y, V y*(∫ u in (0:ℝ)..(s-y), ρ u) ∂μ) =
    ∫ u, ρ u*(∫ y in (0:ℝ)..(s-u), V y) ∂μ
  have he : ∀ᵐ z ∂μ, z ∈ S := ae_restrict_mem measurableSet_Ioc
  rw [← integral_congr_ae (he.mono row),← integral_prod K hK,integral_prod_symm K hK]
  exact integral_congr_ae (he.mono col)
