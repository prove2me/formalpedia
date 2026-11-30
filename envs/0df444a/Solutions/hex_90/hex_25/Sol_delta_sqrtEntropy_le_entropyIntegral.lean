-- Prove2me | solution 1 for delta_sqrtEntropy_le_entropyIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:36.04305+00:00
-- url     : https://prove2.me/submissions/691aff19-5082-4849-ad5c-a3cf804358a6

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_33.hex_bf.Thm_sqrtEntropy_nonneg
import Theorems.hex_6a.hex_d9.Thm_sqrtEntropy_anti_eps_of_totallyBounded

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_D : δ ≤ D)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    δ * sqrtEntropy δ s ≤ entropyIntegral s D := by
  -- sqrtEntropy is antitone: for t ≤ δ, sqrtEntropy t s ≥ sqrtEntropy δ s
  have h_anti : ∀ t ∈ Set.Ioc 0 δ, sqrtEntropy δ s ≤ sqrtEntropy t s := by
    intro t ht
    exact sqrtEntropy_anti_eps_of_totallyBounded ht.1 ht.2 hs
  have h_sqrtEntropy_nonneg : 0 ≤ sqrtEntropy δ s := sqrtEntropy_nonneg δ s
  -- Key insight: δ * f(δ) = ∫_{(0,δ]} f(δ) dt ≤ ∫_{(0,δ]} f(t) dt ≤ ∫_{(0,D]} f(t) dt
  -- Step 1: δ * sqrtEntropy δ s as an integral of constant over (0, δ]
  have h_const_integral : δ * sqrtEntropy δ s =
      (∫⁻ _ in Set.Ioc 0 δ, ENNReal.ofReal (sqrtEntropy δ s)).toReal := by
    rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hδ_pos),
        ENNReal.toReal_ofReal h_sqrtEntropy_nonneg]
    ring
  -- Step 2: Ioc 0 δ ⊆ Ioc 0 D
  have h_subset : Set.Ioc 0 δ ⊆ Set.Ioc 0 D := fun x hx => ⟨hx.1, le_trans hx.2 hδ_le_D⟩
  -- Step 3: Integral over (0, δ] ≤ integral over (0, D]
  have h_int_mono : (∫⁻ t in Set.Ioc 0 δ, dudleyIntegrand t s) ≤
      (∫⁻ t in Set.Ioc 0 D, dudleyIntegrand t s) := by
    apply lintegral_mono'
    · exact Measure.restrict_mono h_subset le_rfl
    · exact fun _ => le_rfl
  -- Step 4: Finiteness of the restricted integral
  have h_finite_subset : (∫⁻ t in Set.Ioc 0 δ, dudleyIntegrand t s) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite h_int_mono
  -- Step 5: ∫ (constant f(δ)) ≤ ∫ f(t) on (0, δ]
  have h_const_le_func : (∫⁻ _ in Set.Ioc 0 δ, ENNReal.ofReal (sqrtEntropy δ s)) ≤
      (∫⁻ t in Set.Ioc 0 δ, dudleyIntegrand t s) := by
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    unfold dudleyIntegrand
    exact ENNReal.ofReal_le_ofReal (h_anti t ht)
  -- Step 6: Combine
  calc δ * sqrtEntropy δ s
      = (∫⁻ _ in Set.Ioc 0 δ, ENNReal.ofReal (sqrtEntropy δ s)).toReal := h_const_integral
    _ ≤ (∫⁻ t in Set.Ioc 0 δ, dudleyIntegrand t s).toReal := by
        apply ENNReal.toReal_mono h_finite_subset h_const_le_func
    _ ≤ (∫⁻ t in Set.Ioc 0 D, dudleyIntegrand t s).toReal := by
        apply ENNReal.toReal_mono hfinite h_int_mono
    _ = entropyIntegral s D := rfl
