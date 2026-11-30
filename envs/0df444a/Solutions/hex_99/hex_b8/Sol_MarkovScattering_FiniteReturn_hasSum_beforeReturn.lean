-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.hasSum_beforeReturn
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:17:02.404953+00:00
-- url     : https://prove2.me/submissions/ec5b8f05-7dd7-49ac-a469-2291f85b3afe

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Theorems.hex_55.hex_72.Thm_MarkovScattering_FiniteReturn_tendsto_killed_stationary

/-!
# Occupation of a finite Markov excursion

Start at `r` and discard a path when it next enters `r`. At step zero the path is
still alive. Summing the surviving mass at `x` over time counts its expected visits
before return. Stationarity and accessibility of `r` identify this sum exactly,
without a normalization assumption on the stationary weights.
-/

namespace MarkovScattering.FiniteReturn

open Filter Topology

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable section

private theorem one_step_balance {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hstat : ∀ y, ∑ x, μ x * P x y = μ y) (n : ℕ) (y : Ω) :
    μ r * beforeReturn P r n y + evolve P r μ (n+1) y = evolve P r μ n y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y = r <;> simp [beforeReturn, evolve, killedStep, hy, hstat]
  | succ n ih =>
    change μ r * killedStep P r (beforeReturn P r n) y +
      killedStep P r (evolve P r μ (n+1)) y = killedStep P r (evolve P r μ n) y
    by_cases hy : y = r
    · simp [killedStep, hy]
    · simp only [killedStep, if_neg hy, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc, ← add_mul, ih]

end
end MarkovScattering.FiniteReturn

set_option autoImplicit false

open MarkovScattering
open MarkovScattering.FiniteReturn
open Filter Topology
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
noncomputable section
theorem solution {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hr : 0 < μ r) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r)
    (y : Ω) : HasSum (fun n => beforeReturn P r n y) (μ y / μ r) := by
  have finite (N : ℕ) :
      μ r * (∑ n ∈ Finset.range N, beforeReturn P r n y) + evolve P r μ N y = μ y := by
    induction N with
    | zero => simp [evolve]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc, one_step_balance r μ hstat, ih]
  have partialSums (N : ℕ) :
      (∑ n ∈ Finset.range N, beforeReturn P r n y) = (μ y - evolve P r μ N y) / μ r := by
    apply (eq_div_iff hr.ne').2
    rw [mul_comm]
    linarith [finite N]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => beforeReturn_nonneg hP r n y) _).2
  simp_rw [partialSums]
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub (tendsto_killed_stationary r μ hP hrow hμ hstat hreach y)).div_const (μ r)
