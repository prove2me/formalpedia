-- Prove2me | solution 1 for NullConeClock.survival_of_uniform_trials
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:20:47.428188+00:00
-- url     : https://prove2.me/submissions/b7025420-5e45-4707-b442-3bf53c54eed4

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology



namespace NullConeClock
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H]

/-- Apply the minimizing inequality (5.5) before removing the focusing cutoff.
Only this trial vector's energies must have a common bound across that cutoff. -/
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

/-- In (C.13) the vector p is the projection of Ω onto the closure of the limiting form
domain. The bounds B n may grow without limit as the trial vectors approach Ω. -/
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

/-- A complete conditional route through the two limits in their order in (5.6) and
(C.13). The physical input still required is a sequence of exact quantum trial states
with cutoff-uniform energies which approaches the specified preparation. -/
theorem checked_survival_of_uniform_trials {κ : Type*} {F : Filter κ} [F.NeBot]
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

end NullConeClock


theorem solution {H : Type*} [NormedAddCommGroup H]  {κ : Type*} {F : Filter κ} [F.NeBot]
    (Ω projected : H) (ψ : ℝ → H) (cutψ : ℝ → κ → H) (trial : ℕ → H)
    (minEnergy : ℝ → κ → ℝ) (trialEnergy : ℕ → κ → ℝ) (B : ℕ → ℝ)
    (first_limit : ∀ L, 0 < L → Tendsto (cutψ L) F (𝓝 (ψ L)))
    (second_limit : Tendsto ψ atTop (𝓝 projected))
    (approx : Tendsto trial atTop (𝓝 Ω))
    (positive : ∀ L, 0 < L → ∀ᶠ k in F, 0 ≤ minEnergy L k)
    (budget : ∀ n, ∀ᶠ k in F, trialEnergy n k ≤ B n)
    (minimizes : ∀ n L, 0 < L → ∀ᶠ k in F, ‖cutψ L k - Ω‖ ^ 2 + minEnergy L k / L ≤
      ‖trial n - Ω‖ ^ 2 + trialEnergy n k / L) :
    projected = Ω := by
  exact NullConeClock.checked_survival_of_uniform_trials Ω projected ψ cutψ trial minEnergy trialEnergy B first_limit second_limit approx positive budget minimizes
