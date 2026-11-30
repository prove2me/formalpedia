-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.tendsto_killed_stationary
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:15:03.902526+00:00
-- url     : https://prove2.me/submissions/c3a1adae-95b5-43f2-b91e-d31d4ba3d3e8

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn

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

private theorem evolve_decreases {P : Ω → Ω → ℝ} (r : Ω) (μ : Ω → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hμ : ∀ x, 0 ≤ μ x)
    (hstat : ∀ y, ∑ x, μ x * P x y = μ y) (n : ℕ) (y : Ω) :
    evolve P r μ (n+1) y ≤ evolve P r μ n y := by
  induction n generalizing y with
  | zero =>
    by_cases h : y = r <;> simp [evolve, killedStep, h, hstat, hμ]
  | succ n ih =>
    change killedStep P r (evolve P r μ (n+1)) y ≤ killedStep P r (evolve P r μ n) y
    by_cases h : y = r
    · simp [killedStep, h]
    · simp only [killedStep, if_neg h]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (ih x) (hP x y)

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
    (hμ : ∀ x, 0 ≤ μ x) (hstat : ∀ y, ∑ x, μ x * P x y = μ y)
    (hreach : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x r)
    (y : Ω) : Tendsto (fun n => evolve P r μ n y) atTop (𝓝 0) := by
  let L (x : Ω) := ⨅ n, evolve P r μ n x
  have hlim (x) : Tendsto (fun n => evolve P r μ n x) atTop (𝓝 (L x)) := by
    apply tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => evolve_decreases r μ hP hμ hstat n x)
    exact ⟨0, fun _ ⟨n, hn⟩ => hn ▸ evolve_nonneg hP r hμ n x⟩
  have hL (x) : 0 ≤ L x := le_ciInf fun n => evolve_nonneg hP r hμ n x
  have fixed (x) : L x = killedStep P r L x := by
    apply tendsto_nhds_unique ((hlim x).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n => killedStep P r (evolve P r μ n) x) atTop (𝓝 (killedStep P r L x))
    by_cases hx : x = r
    · simp [killedStep, hx]
    · simp only [killedStep, if_neg hx]
      exact tendsto_finsetSum _ fun a _ => (hlim a).mul_const _
  have hroot : L r = 0 := by simpa [killedStep] using fixed r
  have deficit (x) : 0 ≤ (∑ a, L a * P a x) - L x := by
    by_cases hx : x = r
    · rw [hx, hroot, sub_zero]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hL a) (hP a r)
    · rw [show L x = ∑ a, L a * P a x by simpa [killedStep, hx] using fixed x, sub_self]
  have total : (∑ x, ((∑ a, L a * P a x) - L x)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_push P hrow L, sub_self]
  have statL (y) : ∑ a, L a * P a y = L y :=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => deficit i)).mp total y (Finset.mem_univ _))
  have back {x y : Ω} (hxy : 0 < P x y) (hy : L y = 0) : L x = 0 := by
    have hle : L x * P x y ≤ ∑ a, L a * P a y :=
      Finset.single_le_sum (f := fun a => L a * P a y)
        (fun a _ => mul_nonneg (hL a) (hP a y)) (Finset.mem_univ x)
    rw [statL y, hy] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hxy) (hL x)
  have vanish {x z : Ω} (p : Relation.ReflTransGen (fun a b => 0 < P a b) x z) :
      L z = 0 → L x = 0 := by
    induction p with
    | refl => exact id
    | tail _ h ih => exact fun hz => ih (back h hz)
  simpa only [vanish (hreach y) hroot] using hlim y
