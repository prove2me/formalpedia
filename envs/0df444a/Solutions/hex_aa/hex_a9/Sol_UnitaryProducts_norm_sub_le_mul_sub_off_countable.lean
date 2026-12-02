-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_mul_sub_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:05:25.703332+00:00
-- url     : https://prove2.me/submissions/7d6cea67-2907-4be4-abad-e655d6976418

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {f f' : ℝ → ℝ} {a b C : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → ‖f' t‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hC : 0 ≤ C := by
    by_contra hn
    have hsub : Ioo a b ⊆ S := fun t ht ↦ by
      by_contra htS
      exact hn ((norm_nonneg _).trans (hb t ht htS))
    have hz : volume (Ioo a b) = 0 := measure_mono_null hsub (hS.measure_zero volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
    linarith
  classical
  let D := (Ioo a b \ S).indicator (deriv f)
  have hDb : ∀ t, ‖D t‖ ≤ C := fun t ↦ by
    by_cases ht : t ∈ Ioo a b \ S
    · rw [show D t = deriv f t from Set.indicator_of_mem ht _, (hd t ht.1 ht.2).deriv]
      exact hb t ht.1 ht.2
    · simpa only [show D t = 0 from Set.indicator_of_notMem ht _, norm_zero] using hC
  have hm : StronglyMeasurable D :=
    (stronglyMeasurable_deriv f).indicator (isOpen_Ioo.measurableSet.diff hS.measurableSet)
  have hi : IntervalIntegrable D volume a b :=
    (intervalIntegrable_const (a := a) (b := b) (c := C)).mono_fun hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ (hDb t).trans (le_abs_self C))
  have he := integral_eq_of_hasDerivAt_off_countable_of_le f D hab hS hc
    (fun t ht ↦ (hd t ht.1 ht.2).congr_deriv (by
      rw [show D t = deriv f t from Set.indicator_of_mem ht _, (hd t ht.1 ht.2).deriv])) hi
  rw [← he]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (fun t _ ↦ hDb t))
end UnitaryProducts
