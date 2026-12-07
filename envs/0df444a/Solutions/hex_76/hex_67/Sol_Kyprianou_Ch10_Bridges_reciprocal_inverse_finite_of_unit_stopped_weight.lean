-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reciprocal_inverse_finite_of_unit_stopped_weight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:46:58.312251+00:00
-- url     : https://prove2.me/submissions/88f72a47-ae48-46cf-a03d-16cf4907aff7

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_25.hex_05.Thm_Kyprianou_Ch10_Bridges_closed_clock_cutoff_measurable_in_later_history
import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
import Theorems.hex_e8.hex_af.Thm_Kyprianou_Ch10_Bridges_stopped_levy_density_as_forward_mass
import Theorems.hex_0e.hex_ac.Thm_Kyprianou_Ch10_Bridges_reciprocal_clock_stopped_density_bound
import Theorems.hex_83.hex_14.Thm_Kyprianou_Ch10_Bridges_finite_clock_from_lower_stopped_density

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (hMass : (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
        ∂X.law (x : ℝ)) = 1) :
    ∀ᵐ w ∂Q, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤ := by
  let σ := fun w => Clock.inverse (Clock.reciprocal X.path w) (t : Mass)
  let D := fun w => if σ w = ⊤ then 0 else levyDensity X x (σ w).toNNReal w
  let S := fun n : ℕ => {w | σ w ≤ ((n : Time) : Mass)}
  have hHist := Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    hHist.2.1 ((n : Time)+1) _
      (closed_clock_cutoff_measurable_in_later_history (levyNaturalPast X) hHist.1 σ
        (reciprocal_inverse_before_natural_past X hX (t : Mass)) n (n+1) (lt_add_one _))
  have hSo : Monotone S := fun a b hab _ hw =>
    (show _ ≤ ((a : Time) : Mass) from hw).trans (by exact_mod_cast hab)
  have hS : (⋃ n, S n) = {w | σ w ≠ ⊤} := by
    ext w
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (show σ w ≤ ((n : Time) : Mass) from hn)
    · intro hw
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (show σ w ≠ ⊤ from hw)
      exact mem_iUnion.mpr ⟨n, show σ w ≤ ((n : Time) : Mass) by
        simpa only [ENNReal.coe_natCast] using hn.le⟩
  have hW : (∫⁻ w, D w ∂X.law (x : ℝ)) = 1 := by
    rw [← hMass]
    exact lintegral_congr (stopped_levy_density_as_forward_mass X x t)
  have hZero : ∀ᵐ w ∂(X.law (x : ℝ)).restrict (⋃ n, S n)ᶜ, D w = 0 := by
    filter_upwards [ae_restrict_mem (μ := X.law (x : ℝ)) (MeasurableSet.iUnion hSm).compl] with w hw
    have he : σ w = ⊤ := by
      by_contra hn
      apply hw
      rwa [hS]
    simp [D,he]
  have hSlice (n : ℕ) : (∫⁻ w in S n, D w ∂X.law (x : ℝ)) ≤ Q (S n) := by
    have he : (∫⁻ w in S n, D w ∂X.law (x : ℝ)) =
        ∫⁻ w in S n, levyDensity X x (σ w).toNNReal w ∂X.law (x : ℝ) := by
      apply setLIntegral_congr_fun (hSm n)
      intro w hw
      have hne := ne_top_of_le_ne_top ENNReal.coe_ne_top (show σ w ≤ ((n : Time) : Mass) from hw)
      simp [D,hne]
    rw [he]
    exact reciprocal_clock_stopped_density_bound X hX x Q (t : Mass) n hD
  have hA := finite_clock_from_lower_stopped_density (X.law (x : ℝ)) Q D hW S hSm hSo hZero hSlice
  filter_upwards [hA] with w hw
  rw [hS] at hw
  exact hw
