-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.stopped_forward_prefix_density_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:24:08.097486+00:00
-- url     : https://prove2.me/submissions/924bdd98-b376-4b54-9303-89dc92357770

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_82.hex_d2.Thm_Kyprianou_Ch10_Bridges_levy_stopped_density_of_history_slices_lower
import Theorems.hex_8d.hex_2a.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_clock_slice_measurable
import Theorems.hex_d4.hex_e7.Thm_Kyprianou_Ch10_Bridges_stopped_forward_prefix_slice_measurable
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Theorems.hex_13.hex_30.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_upper_approximation

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : Time) (Q : Measure Ω) (t N : Time)
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (B : Set ({s : Time // s ≤ t} → Mass)) (hB : MeasurableSet B) :
    let σ (u : Time) w := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
    let A := ({w | σ t w ≤ (N : Mass)} ∩
        {w | (fun s : {s : Time // s ≤ t} =>
          ENNReal.ofReal (X.path (σ s.1 w).toNNReal w)) ∈ B})
    (∫⁻ w in A, levyDensity X x (σ t w).toNNReal w ∂X.law (x : ℝ)) ≤ Q A := by
  intro σ A
  have hσ (r : Time) : MeasurableSet[levyNaturalPast X r] {w | σ t w < (r : Mass)} :=
    reciprocal_inverse_before_natural_past X hX (t : Mass) r
  have hF := (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).1
  let d (n j : ℕ) : Time := (j : Time) / (2 : Time)^n
  let v (n j : ℕ) : Time := ((j : Time) + 1) / (2 : Time)^n
  let k (n : ℕ) (w : Ω) := Nat.ceil ((σ t w).toNNReal * (2 : Time)^n)
  apply levy_stopped_density_of_history_slices_lower X hX x Q A
    (fun w => (σ t w).toNNReal) v k
  · intro n j
    dsimp [v]
    positivity
  · intro n j
    let E := {w | σ t w ≤ (N : Mass)} ∩ {w | k n w = j}
    let F := {w | σ t w ≤ (d n j : Mass)} ∩ {w |
      (fun s : {s : Time // s ≤ t} => ENNReal.ofReal (X.path (σ s.1 w).toNNReal w)) ∈ B}
    have hE : MeasurableSet[levyNaturalPast X (v n j)] E :=
      shifted_dyadic_clock_slice_measurable (levyNaturalPast X) hF (σ t) hσ N n j
    have hdv : d n j < v n j := by
      exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
    have hM : MeasurableSet[levyNaturalPast X (v n j)] F :=
      stopped_forward_prefix_slice_measurable X hX t (d n j) (v n j) hdv B hB
    have he : A ∩ {w | k n w = j} = E ∩ F := by
      ext w
      simp only [A,E,F,mem_inter_iff,mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hN,hB'⟩,hk⟩
        have hn : σ t w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hN
        have hh : (σ t w).toNNReal ≤ d n j := by
          apply (le_div_iff₀ (by positivity : 0 < (2 : Time)^n)).mpr
          exact Nat.ceil_le.mp hk.le
        have hh' : σ t w ≤ (d n j : Mass) := by
          rw [← ENNReal.coe_toNNReal hn, ENNReal.coe_le_coe]
          exact hh
        exact ⟨⟨hN,hk⟩,hh',hB'⟩
      · rintro ⟨⟨hN,hk⟩,_,hB'⟩
        exact ⟨⟨hN,hB'⟩,hk⟩
    rw [he]
    exact hE.inter hM
  · exact hD
  · exact fun r => (Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable X hX x r).1
  · exact Eventually.of_forall (fun w => shifted_dyadic_upper_approximation ((σ t w).toNNReal))
