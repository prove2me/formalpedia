-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_below_level_with_finite_reciprocal_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:56:49.378083+00:00
-- url     : https://prove2.me/submissions/455f88bd-c8ab-4560-8e21-ff91e3e7ecf5

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_66.hex_6b.Thm_Kyprianou_Ch10_Grey_flow_separation_on_nonzero_strip
import Theorems.hex_90.hex_17.Thm_Kyprianou_Ch10_Grey_nonnegative_mechanism_prevents_upcross
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (inversePositiveMechanism)

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {a b t : ℝ}
    (ht : 0 ≤ t) (hab : a < b)
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hpos : ∀ v ≥ a, 0 < Mechanism.psi T (Real.toNNReal v))
    (htail : (∫⁻ v in Ici a, inversePositiveMechanism T (Real.toNNReal v)
      ∂(volume : Measure ℝ)) < ENNReal.ofReal t) :
    u t θ < b := by
  by_contra! hend
  have hbelow (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : b ≤ u r θ := by
    by_contra! hn
    let k := max a (u r θ)
    have hk : k < b := max_lt hab hn
    exact (not_lt_of_ge hend) (Kyprianou.Ch10.Grey.nonnegative_mechanism_prevents_upcross
      T u hu θ hr.1 hr.2 hk (fun v hv => (hpos v ((le_max_left _ _).trans hv.1)).le)
      (le_max_right _ _))
  have hθ : b ≤ (θ : ℝ) := by simpa only [hu.1] using hbelow 0 ⟨le_rfl,ht⟩
  have habθ : a ≤ (θ : ℝ) := hab.le.trans hθ
  have hupper (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : u r θ ≤ (θ : ℝ) := by
    by_contra! hn
    exact (lt_irrefl _) (Kyprianou.Ch10.Grey.nonnegative_mechanism_prevents_upcross
      T u hu θ le_rfl hr.1 hn (fun v hv => (hpos v (habθ.trans hv.1)).le) (hu.1 θ).le)
  have hstrip (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : u r θ ∈ Icc b (θ : ℝ) :=
    ⟨hbelow r hr,hupper r hr⟩
  have hsep := Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip T u hu θ hθ le_rfl ht
    hψ.continuousOn (fun v hv => (hpos v (hab.le.trans hv.1)).ne') hstrip
  rw [hu.1, sub_zero] at hsep
  rw [intervalIntegral.integral_symm (u t θ) (θ : ℝ)] at hsep
  simp only [inv_neg,intervalIntegral.integral_neg,neg_neg] at hsep
  let f : ℝ → ℝ := fun v => (Mechanism.psi T (Real.toNNReal v))⁻¹
  let S := Ioc (u t θ) (θ : ℝ)
  have hS : S ⊆ Icc b (θ : ℝ) := fun v hv => ⟨hend.trans hv.1.le,hv.2⟩
  have hc : ContinuousOn f (Icc b (θ : ℝ)) :=
    hψ.continuousOn.inv₀ (fun v hv => (hpos v (hab.le.trans hv.1)).ne')
  have hi : IntegrableOn f S := (hc.integrableOn_compact isCompact_Icc).mono_set hS
  have hn : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet S)] with v hv
    exact inv_nonneg.mpr (hpos v (hab.le.trans (hS hv).1)).le
  have htime : (∫⁻ v in S, inversePositiveMechanism T (Real.toNNReal v) ∂volume) =
      ENNReal.ofReal t := by
    calc
      (∫⁻ v in S, inversePositiveMechanism T (Real.toNNReal v) ∂volume) =
          ∫⁻ v in S, ENNReal.ofReal (f v) ∂volume := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro v hv
        simp [inversePositiveMechanism, f, (hpos v (hab.le.trans (hS hv).1)).not_ge, one_div]
      _ = ENNReal.ofReal (∫ v in S, f v ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hi hn).symm
      _ = ENNReal.ofReal t := by
        rw [← intervalIntegral.integral_of_le (hupper t ⟨ht,le_rfl⟩)]
        exact congrArg ENNReal.ofReal hsep
  exact (not_le_of_gt htail) (by
    rw [← htime]
    exact lintegral_mono_set fun v hv => hab.le.trans (hS hv).1)
