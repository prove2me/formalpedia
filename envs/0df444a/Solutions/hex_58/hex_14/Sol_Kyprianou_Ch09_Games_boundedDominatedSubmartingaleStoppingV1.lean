-- Prove2me | solution 1 for Kyprianou.Ch09.Games.boundedDominatedSubmartingaleStoppingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:43:42.244594+00:00
-- url     : https://prove2.me/submissions/b3104b17-7c08-45ef-aba8-ce7040704ab8

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_3b.hex_a4.Thm_AvramDividend_Classical_dyadic_ceiling_index_sublevel_measurable

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- A single integrable envelope upgrades the nonnegative Fatou argument
to both signs of the continuous-time bounded optional sampling inequality. -/
theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Submartingale Z F P)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t)
    (B : Ω → ℝ) (hB : Integrable B P)
    (hdom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ‖Z t w‖ ≤ B w)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0)
    (hT : ∀ w, τ w ≤ T) :
    (∫ w, Z 0 w ∂P) ≤ ∫ w, Z (τ w) w ∂P := by
  let t (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0)^n
  let ρ (n : ℕ) (w : Ω) : ℕ := Nat.ceil ((τ w : ℝ) * (2 : ℝ)^n)
  let R (n : ℕ) (w : Ω) : ℝ≥0 := t n (ρ n w)
  let f (n : ℕ) (w : Ω) : ℝ := Z (R n w) w
  have hDiscrete (n : ℕ) : Integrable (f n) P ∧
      (∫ w, Z 0 w ∂P) ≤ ∫ w, f n w ∂P := by
    have hT' : ∀ w, ρ n w ≤ Nat.ceil ((T : ℝ) * (2 : ℝ)^n) := fun w =>
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hT w)
        (pow_nonneg (by norm_num) _))
    obtain ⟨hi, hd⟩ := Kyprianou.Ch09.gridOptionalBoundV1 P F (-Z) hZ.neg (t n)
      (fun _ _ hi => div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity))
      (by simp [t]) (ρ n) _ hT'
      (AvramDividend.Classical.dyadic_ceiling_index_sublevel_measurable F τ hτ n)
    change Integrable (fun w => - f n w) P at hi
    change (∫ w, - f n w ∂P) ≤ ∫ w, - Z 0 w ∂P at hd
    simp only [integral_neg, neg_le_neg_iff] at hd
    exact ⟨neg_neg (f n) ▸ hi.neg, hd⟩
  have hLower (n : ℕ) (w : Ω) : τ w ≤ R n w := by
    have hp : (0 : ℝ) < (2 : ℝ)^n := pow_pos (by norm_num) _
    have hh := (le_div_iff₀ hp).mpr (Nat.le_ceil ((τ w : ℝ) * (2 : ℝ)^n))
    apply NNReal.coe_le_coe.mp
    simpa [R,t,ρ] using hh
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (Z (τ w) w)) := by
    filter_upwards [hr] with w hw
    have hR : Tendsto (fun n => R n w) atTop (𝓝 (τ w)) :=
      AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (τ w)
    have hc : Tendsto (fun n => R n w) atTop (𝓝[Ici (τ w)] (τ w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hR,Eventually.of_forall (fun n => hLower n w)⟩
    exact (hw (τ w)).tendsto.comp hc
  have hD := tendsto_integral_of_dominated_convergence B
    (fun n => (hDiscrete n).1.aestronglyMeasurable) hB
    (fun n => hdom.mono fun w hw => hw (R n w)) hLim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hD (fun n => (hDiscrete n).2)
