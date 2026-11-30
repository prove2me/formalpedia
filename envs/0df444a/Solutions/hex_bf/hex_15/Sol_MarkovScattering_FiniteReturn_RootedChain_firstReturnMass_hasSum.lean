-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.RootedChain.firstReturnMass_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:19:29.371522+00:00
-- url     : https://prove2.me/submissions/9c0bfa6f-6b87-4d47-9ee8-b7abbf457541

import Theorems.hex_fb.hex_81.Thm_MarkovScattering_FiniteReturn_RootedChain_survival_hasSum
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)

private theorem survival_balance (P : Ω → Ω → ℝ) (r : Ω) (hrow : ∀ x, ∑ y, P x y = 1) (n : ℕ) :
    survival P r (n+1) + firstReturnMass P r n = survival P r n := by
  let incoming (y : Ω) := ∑ x, beforeReturn P r n x * P x y
  calc
    _ = (∑ y, if y = r then 0 else incoming y) + ∑ y, (if y = r then incoming y else 0) := by
      simp [survival, firstReturnMass, beforeReturn, evolve, killedStep, incoming]
    _ = ∑ y, incoming y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      split <;> simp
    _ = _ := sum_push P hrow _

private theorem returnMass_nonneg (n : ℕ) : 0 ≤ firstReturnMass M.P M.root n :=
  Finset.sum_nonneg fun x _ => mul_nonneg (beforeReturn_nonneg M.nonneg _ n x) (M.nonneg _ _)

theorem solution : HasSum (firstReturnMass M.P M.root) 1 := by
  have partialSums (N : ℕ) :
      (∑ n ∈ Finset.range N, firstReturnMass M.P M.root n) + survival M.P M.root N = 1 := by
    induction N with
    | zero => simp [survival, beforeReturn, evolve]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, add_comm (firstReturnMass ..),
        survival_balance M.P M.root M.rowSum, ih]
  apply (hasSum_iff_tendsto_nat_of_nonneg (returnMass_nonneg M) _).2
  have he (N : ℕ) : (∑ n ∈ Finset.range N, firstReturnMass M.P M.root n) =
      1 - survival M.P M.root N := by linarith [partialSums N]
  simp_rw [he]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub M.survival_hasSum.summable.tendsto_atTop_zero
