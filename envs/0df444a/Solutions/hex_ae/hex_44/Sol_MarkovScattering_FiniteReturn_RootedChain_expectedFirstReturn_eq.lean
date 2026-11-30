-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.RootedChain.expectedFirstReturn_eq
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:17:50.040285+00:00
-- url     : https://prove2.me/submissions/cc94d90e-f919-4aad-aa2f-75fb417a6e15

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel
import Theorems.hex_99.hex_b8.Thm_MarkovScattering_FiniteReturn_hasSum_beforeReturn

/-! The positive-time first-return distribution and its first moment, on a chain
and on its true first-hit trace. -/

namespace MarkovScattering.FiniteReturn

open Filter Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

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

namespace RootedChain

variable (M : RootedChain Ω)

private theorem survival_hasSum :
    HasSum (survival M.P M.root) ((∑ x, M.mass x) / M.mass M.root) := by
  have h := hasSum_sum (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) =>
    hasSum_beforeReturn M.root M.mass M.nonneg M.rowSum (fun z => (M.positive z).le)
      (M.positive M.root) M.stationary M.toRoot x)
  change HasSum (fun n => ∑ x, beforeReturn M.P M.root n x) _
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h

private theorem firstReturnMass_nonneg (n : ℕ) : 0 ≤ firstReturnMass M.P M.root n :=
  Finset.sum_nonneg fun x _ => mul_nonneg (beforeReturn_nonneg M.nonneg _ n x) (M.nonneg _ _)

/-- For a decreasing summable tail, `n * tail n` tends to zero. The last half of
the first `n` terms bounds this quantity by twice the mass of that half. -/
private theorem weighted_survival_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * survival M.P M.root n) atTop (𝓝 0) := by
  let s := survival M.P M.root
  let partialSum (n : ℕ) := ∑ j ∈ Finset.range n, s j
  have hs (n : ℕ) : 0 ≤ s n := Finset.sum_nonneg fun x _ => beforeReturn_nonneg M.nonneg _ n x
  have anti : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    have h := survival_balance M.P M.root M.rowSum n
    change survival M.P M.root (n+1) ≤ survival M.P M.root n
    linarith [M.firstReturnMass_nonneg n]
  have bounds (n : ℕ) : (n : ℝ) * s n ≤ 2 * (partialSum n - partialSum (n/2)) := by
    have hl : n/2 ≤ n := by omega
    have hc : n ≤ 2 * (n - n/2) := by omega
    have hsum : ((n - n/2 : ℕ) : ℝ) * s n ≤ ∑ j ∈ Finset.Ico (n/2) n, s j := by
      calc
        _ = ∑ _j ∈ Finset.Ico (n/2) n, s n := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => anti (Finset.mem_Ico.mp hj).2.le
    rw [Finset.sum_Ico_eq_sub _ hl] at hsum
    have hcast : (n : ℝ) ≤ 2 * ((n - n/2 : ℕ) : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ (2 * ((n - n/2 : ℕ) : ℝ)) * s n := mul_le_mul_of_nonneg_right hcast (hs n)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have H : Tendsto partialSum atTop (𝓝 ((∑ x, M.mass x) / M.mass M.root)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hs _).1 M.survival_hasSum
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (hs n)) bounds
  simpa only [Function.comp_def, sub_self, mul_zero] using
    (H.sub (H.comp (Nat.tendsto_div_const_atTop (n := 2) (by decide)))).const_mul 2

end RootedChain
end
end MarkovScattering.FiniteReturn

set_option autoImplicit false

open MarkovScattering
open MarkovScattering.FiniteReturn
open Filter Topology
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)
theorem solution :
    expectedFirstReturn M.P M.root = (∑ x, M.mass x) / M.mass M.root := by
  have moment (N : ℕ) :
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * firstReturnMass M.P M.root n) =
        (∑ n ∈ Finset.range N, survival M.P M.root n) - (N : ℝ) * survival M.P M.root N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ]
      have diff : firstReturnMass M.P M.root n = survival M.P M.root n - survival M.P M.root (n+1) := by
        linarith [survival_balance M.P M.root M.rowSum n]
      rw [diff]
      ring
  have hs (n : ℕ) : 0 ≤ survival M.P M.root n :=
    Finset.sum_nonneg fun x _ => beforeReturn_nonneg M.nonneg _ n x
  have sumLaw := (hasSum_iff_tendsto_nat_of_nonneg hs _).1 M.survival_hasSum
  unfold expectedFirstReturn
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (by positivity) (M.firstReturnMass_nonneg n)) _).2
  simp_rw [moment]
  simpa only [sub_zero] using sumLaw.sub M.weighted_survival_limit
