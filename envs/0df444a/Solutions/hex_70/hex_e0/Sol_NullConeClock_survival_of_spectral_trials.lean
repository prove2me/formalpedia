-- Prove2me | solution 1 for NullConeClock.survival_of_spectral_trials
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:21:20.866549+00:00
-- url     : https://prove2.me/submissions/bd727e2a-c96c-4871-8524-bd75f38c5d57

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_0a.hex_7c.Thm_NullConeClock_spectral_minimizes

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ClockBoostProof4
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def spectralEnergy (μ : Measure X) (u : X → ℝ) (φ : Lp ℂ 2 μ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (u x) * ‖φ x‖ₑ ^ 2 ∂μ

variable {H : Type*} [NormedAddCommGroup H]

theorem variational_error {κ : Type*} {F : Filter κ} [F.NeBot] {L B : ℝ}
    (hL : 0 < L) (Ω trial ψ : H) (cutψ : κ → H) (minEnergy trialEnergy : κ → ℝ)
    (limit : Tendsto cutψ F (𝓝 ψ)) (positive : ∀ᶠ k in F, 0 ≤ minEnergy k)
    (budget : ∀ᶠ k in F, trialEnergy k ≤ B)
    (minimizes : ∀ᶠ k in F, ‖cutψ k - Ω‖ ^ 2 + minEnergy k / L ≤
      ‖trial - Ω‖ ^ 2 + trialEnergy k / L) :
    ‖ψ - Ω‖ ^ 2 ≤ ‖trial - Ω‖ ^ 2 + B / L := by
  have c : Tendsto (fun _ : κ => Ω) F (𝓝 Ω) := tendsto_const_nhds
  apply le_of_tendsto (((limit.sub c).norm).pow 2)
  filter_upwards [positive, budget, minimizes] with k hmin hbudget hineq
  calc
    _ ≤ ‖cutψ k - Ω‖ ^ 2 + minEnergy k / L := le_add_of_nonneg_right (div_nonneg hmin hL.le)
    _ ≤ _ := hineq
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hbudget hL.le)

theorem projection_fixes_of_trials (Ω p : H) (ψ : ℝ → H) (trial : ℕ → H) (B : ℕ → ℝ)
    (clock_limit : Tendsto ψ atTop (𝓝 p)) (approx : Tendsto trial atTop (𝓝 Ω))
    (comparison : ∀ n L, 0 < L → ‖ψ L - Ω‖ ^ 2 ≤ ‖trial n - Ω‖ ^ 2 + B n / L) :
    p = Ω := by
  have per (n : ℕ) : ‖p - Ω‖ ^ 2 ≤ ‖trial n - Ω‖ ^ 2 := by
    have c : Tendsto (fun _ : ℝ => Ω) atTop (𝓝 Ω) := tendsto_const_nhds
    have d : Tendsto (fun _ : ℝ => ‖trial n - Ω‖ ^ 2) atTop (𝓝 (‖trial n - Ω‖ ^ 2)) :=
      tendsto_const_nhds
    have rhs : Tendsto (fun L : ℝ => ‖trial n - Ω‖ ^ 2 + B n / L) atTop (𝓝 (‖trial n - Ω‖ ^ 2)) := by
      simpa using d.add (tendsto_id.const_div_atTop (B n))
    exact le_of_tendsto_of_tendsto ((clock_limit.sub c).norm.pow 2) rhs
      ((eventually_gt_atTop (0 : ℝ)).mono (fun L hL => comparison n L hL))
  have c : Tendsto (fun _ : ℕ => Ω) atTop (𝓝 Ω) := tendsto_const_nhds
  have zero : Tendsto (fun n => ‖trial n - Ω‖ ^ 2) atTop (𝓝 0) := by
    simpa using (approx.sub c).norm.pow 2
  have h : ‖p - Ω‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds zero per
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - Ω)]))

theorem survival_of_uniform_trials {κ : Type*} {F : Filter κ} [F.NeBot]
    (Ω projected : H) (ψ : ℝ → H) (cutψ : ℝ → κ → H) (trial : ℕ → H)
    (minEnergy : ℝ → κ → ℝ) (trialEnergy : ℕ → κ → ℝ) (B : ℕ → ℝ)
    (first_limit : ∀ L, 0 < L → Tendsto (cutψ L) F (𝓝 (ψ L)))
    (second_limit : Tendsto ψ atTop (𝓝 projected))
    (approx : Tendsto trial atTop (𝓝 Ω))
    (positive : ∀ L, 0 < L → ∀ᶠ k in F, 0 ≤ minEnergy L k)
    (budget : ∀ n, ∀ᶠ k in F, trialEnergy n k ≤ B n)
    (minimizes : ∀ n L, 0 < L → ∀ᶠ k in F, ‖cutψ L k - Ω‖ ^ 2 + minEnergy L k / L ≤
      ‖trial n - Ω‖ ^ 2 + trialEnergy n k / L) :
    projected = Ω :=
  projection_fixes_of_trials Ω projected ψ trial B second_limit approx fun n L hL =>
    variational_error hL Ω (trial n) (ψ L) (cutψ L) (minEnergy L) (trialEnergy n)
      (first_limit L hL) (positive L hL) (budget n) (minimizes n L hL)

end
end ClockBoostProof4

open ClockBoostProof4

theorem solution {H κ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F : Filter κ} [F.NeBot] {Y : κ → Type*} [∀ k, MeasurableSpace (Y k)]
    (μk : ∀ k, Measure (Y k)) (u : ∀ k, Y k → ℝ)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, 0 ≤ u k x)
    (T : ∀ k, H →ₗᵢ[ℂ] Lp ℂ 2 (μk k))
    (Ω projected : H) (ψ : ℝ → H) (cut : ℝ → κ → H)
    (trial : ℕ → H) (B : ℕ → ℝ≥0)
    (damped : ∀ L, 0 < L → ∀ k, ∀ᵐ x ∂μk k,
      T k (cut L k) x = ((L / (L + u k x) : ℝ) : ℂ) * T k Ω x)
    (first : ∀ L, 0 < L → Tendsto (cut L) F (𝓝 (ψ L)))
    (second : Tendsto ψ atTop (𝓝 projected)) (approx : Tendsto trial atTop (𝓝 Ω))
    (budget : ∀ n, ∀ᶠ k in F, (∫⁻ x, ENNReal.ofReal (u k x) * ‖T k (trial n) x‖ₑ ^ 2 ∂μk k) ≤ B n) :
    projected = Ω := by
  let E (k : κ) (v : H) := spectralEnergy (μk k) (u k) (T k v)
  apply survival_of_uniform_trials Ω projected ψ cut trial (fun L k => (E k (cut L k)).toReal)
    (fun n k => (E k (trial n)).toReal) (fun n => (B n : ℝ)) first second approx
  · exact fun _ _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  · intro n
    filter_upwards [budget n] with k hk
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hk : _)
  · intro n L hL
    filter_upwards [budget n] with k hk
    have h := (NullConeClock.spectral_minimizes (hu k) (hu0 k) hL (T k Ω) (T k (trial n))
      (T k (cut L k)) (damped L hL k) (ne_top_of_le_ne_top ENNReal.coe_ne_top hk)).2
    simpa only [E, spectralEnergy, ← (T k).map_sub, (T k).norm_map] using h
