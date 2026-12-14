-- Prove2me | solution 1 for IncProx.Cyclic.iterate_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:50:06.891979+00:00
-- url     : https://prove2.me/submissions/5a5fffdf-19b0-4edd-a169-2c97a0498dab

import Mathlib
import Definitions.hex_5c.hex_fa.Def_IncProx_Cyclic_Basic

open IncProx.Cyclic

namespace IncProxIterateStepBoundAux

/-- Variational inequality for a nearest point `p` of a convex set `X` to `u`:
`⟪u - p, y - p⟫ ≤ 0` for every `y ∈ X`. -/
theorem proj_inner_le {n : ℕ} {X : Set (Vec n)} (hX : Convex ℝ X) {u p : Vec n}
    (hp : IsProj X u p) {y : Vec n} (hy : y ∈ X) : inner ℝ (u - p) (y - p) ≤ 0 := by
  obtain ⟨hpX, hmin⟩ := hp
  have hne : Nonempty X := ⟨⟨p, hpX⟩⟩
  -- `p` realizes the infimum of the distances from `u` to the points of `X`
  have hle : ‖u - p‖ ≤ ⨅ w : X, ‖u - (w : Vec n)‖ := le_ciInf fun w => hmin w w.2
  have hge : ⨅ w : X, ‖u - (w : Vec n)‖ ≤ ‖u - p‖ :=
    ciInf_le ⟨0, Set.forall_mem_range.2 fun w => norm_nonneg _⟩ (⟨p, hpX⟩ : X)
  exact (norm_eq_iInf_iff_real_inner_le_zero hX hpX).1 (le_antisymm hle hge) y hy

/-- Projection on a convex set does not increase the distance to a point of the set:
`‖p - y‖ ≤ ‖u - y‖` for `p = P_X(u)` and `y ∈ X`. -/
theorem proj_norm_sub_le {n : ℕ} {X : Set (Vec n)} (hX : Convex ℝ X) {u p : Vec n}
    (hp : IsProj X u p) {y : Vec n} (hy : y ∈ X) : ‖p - y‖ ≤ ‖u - y‖ := by
  have hv : inner ℝ (u - p) (y - p) ≤ 0 := proj_inner_le hX hp hy
  have key : ‖u - y‖ ^ 2 = ‖u - p‖ ^ 2 - 2 * inner ℝ (u - p) (y - p) + ‖p - y‖ ^ 2 := by
    have e : u - y = (u - p) - (y - p) := by abel
    rw [e, norm_sub_sq_real, norm_sub_rev y p]
  have hsq : ‖p - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 := by
    linarith [sq_nonneg ‖u - p‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Leaving `y ∈ X` along `-(a • g)` with `a ≥ 0` and projecting back on the convex set `X`
moves `y` by at most `a * ‖g‖`. -/
theorem proj_step_le {n : ℕ} {X : Set (Vec n)} (hX : Convex ℝ X) {a : ℝ} (ha : 0 ≤ a)
    {y g p : Vec n} (hp : IsProj X (y - a • g) p) (hy : y ∈ X) : ‖p - y‖ ≤ a * ‖g‖ := by
  have h : ‖p - y‖ ≤ ‖y - a • g - y‖ := proj_norm_sub_le hX hp hy
  rwa [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ha] at h

/-- Every step of iteration (19), (20) or (21) ends with a projection, so it ends in `X`. -/
theorem step_mem {n m : ℕ} {P : Problem n m} {A : Alg} {i : Fin m} {a : ℝ}
    {x z gF gH x' : Vec n} (hstep : Step P A i a x z gF gH x') : x' ∈ P.X := by
  cases A with
  | a19 => exact hstep.2.2.2.1
  | a20 => exact hstep.2.2.2.1
  | a21 => exact hstep.2.2.2.1

/-- The norm bounds (22)/(24): both subgradients used at step `k` have norm at most `c`. -/
theorem subgrad_bounds {n m : ℕ} {P : Problem n m} {A : Alg} {x z gF gH : ℕ → Vec n} {c : ℝ}
    (hA : AssumptionFor P A x z gF gH c) (k : ℕ) : ‖gF k‖ ≤ c ∧ ‖gH k‖ ≤ c := by
  cases A with
  | a19 => exact hA.1 k
  | a20 => exact hA.1 k
  | a21 => exact hA.1 k

/-- One step of iteration (19), (20) or (21) that starts at a point `x ∈ X`, with stepsize `a > 0`
and subgradients of norm at most `c`, moves `x` by at most `2 a c`. -/
theorem step_bound {n m : ℕ} {P : Problem n m} (hX : Convex ℝ P.X) {A : Alg} {i : Fin m}
    {a c : ℝ} (ha : 0 < a) {x z gF gH x' : Vec n} (hstep : Step P A i a x z gF gH x')
    (hx : x ∈ P.X) (hF : ‖gF‖ ≤ c) (hH : ‖gH‖ ≤ c) : ‖x' - x‖ ≤ 2 * a * c := by
  have hFa : a * ‖gF‖ ≤ a * c := mul_le_mul_of_nonneg_left hF ha.le
  have hHa : a * ‖gH‖ ≤ a * c := mul_le_mul_of_nonneg_left hH ha.le
  cases A with
  | a19 =>
    -- (19): `z = P_X(x - a gF)` and `x' = P_X(z - a gH)`, two projected moves
    obtain ⟨-, hz, -, hx'⟩ := hstep
    have h1 : ‖z - x‖ ≤ a * ‖gF‖ := proj_step_le hX ha.le hz hx
    have h2 : ‖x' - z‖ ≤ a * ‖gH‖ := proj_step_le hX ha.le hx' hz.1
    have h3 : ‖x' - x‖ ≤ ‖x' - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub x' z x
    linarith
  | a20 =>
    -- (20): `z = x - a gF`, so `x' = P_X(x - a (gF + gH))`, one projected move
    obtain ⟨-, rfl, -, hx'⟩ := hstep
    rw [sub_sub, ← smul_add] at hx'
    have h1 : ‖x' - x‖ ≤ a * ‖gF + gH‖ := proj_step_le hX ha.le hx' hx
    have h2 : a * ‖gF + gH‖ ≤ a * (‖gF‖ + ‖gH‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le gF gH) ha.le
    linarith
  | a21 =>
    -- (21): `z = x - a gH`, so `x' = P_X(x - a (gH + gF))`, one projected move
    obtain ⟨-, rfl, -, hx'⟩ := hstep
    rw [sub_sub, ← smul_add] at hx'
    have h1 : ‖x' - x‖ ≤ a * ‖gH + gF‖ := proj_step_le hX ha.le hx' hx
    have h2 : a * ‖gH + gF‖ ≤ a * (‖gH‖ + ‖gF‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le gH gF) ha.le
    linarith

end IncProxIterateStepBoundAux

theorem solution {n m : ℕ} [NeZero m] (P : Problem n m) (hP : P.Standing) (A : Alg)
    (α : ℕ → ℝ) (hα : CyclicStepsize m α) (x z gF gH : ℕ → Vec n)
    (hrun : IsRun P A cyc α x z gF gH) (c : ℝ) (hA : AssumptionFor P A x z gF gH c) :
    ∀ k : ℕ, 1 ≤ k → ‖x (k + 1) - x k‖ ≤ 2 * α k * c := by
  intro k hk
  -- write `k = j + 1`; then `x k` is the output of step `j`, hence a point of `X`
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hx : x (j + 1) ∈ P.X := IncProxIterateStepBoundAux.step_mem (hrun j)
  obtain ⟨hF, hH⟩ := IncProxIterateStepBoundAux.subgrad_bounds hA (j + 1)
  exact IncProxIterateStepBoundAux.step_bound hP.X_convex (hα.1 (j + 1)) (hrun (j + 1)) hx hF hH
