-- Prove2me | solution 1 for VRPTWColGen92.Bound.vrptw_solution_lp_feasible
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T19:21:48.653815+00:00
-- url     : https://prove2.me/submissions/7946b318-8ea0-4c48-8ab5-f2d949eccfdd

import Mathlib
import Definitions.hex_42.hex_fb.Def_VRPTWColGen92_Bound_Network
import Definitions.hex_f9.hex_87.Def_VRPTWColGen92_Bound_CoveringLP
import Theorems.hex_e3.hex_6d.Thm_VRPTWColGen92_Bound_route_isPath3

open VRPTWColGen92 VRPTWColGen92.Bound
open Finset

set_option autoImplicit false

variable {n : ℕ} {I : Instance n} {S : Finset (List (Fin (n + 1)))}

/-- The 0/1 column vector of the solution `S`: `1` on `S`, `0` elsewhere. -/
noncomputable def x01 (S : Finset (List (Fin (n + 1)))) : List (Fin (n + 1)) →₀ ℝ :=
  Finsupp.mk S (fun p => if h : p ∈ S then (1 : ℝ) else 0)
    (fun p => by
      by_cases h : p ∈ S
      · simp [h]
      · simp [h])

/-- Its support is exactly `S`. -/
lemma x01_support : (x01 S).support = S := by
  ext p
  simp [x01]

/-- On `S` it is `1`. -/
lemma x_one_on_S (p : List (Fin (n + 1))) (hp : p ∈ S) : x01 S p = 1 := by
  simp [x01, hp]

/-- Off `S` it is `0`. -/
lemma x_zero_off_S (p : List (Fin (n + 1))) (hn : p ∉ S) : x01 S p = 0 := by
  simp [x01, hn]

/-- Every column of the solution is a path of the third model (no 2-cycles). -/
lemma S_cols_path3 (hS : IsVRPTWSolution I S) (p : List (Fin (n + 1))) (hp : p ∈ S) :
    IsPath3 I p := by
  exact (route_isPath3 I p).1 (hS.1 p hp)

/-- The sum of the coordinates over `S` is `|S|`. -/
lemma x_sum_card : (∑ p ∈ S, x01 S p) = (S.card : ℝ) := by
  rw [Finset.sum_congr rfl (fun p hp => x_one_on_S p hp), Finset.sum_const]
  norm_num

/-- The weighted sum `∑_S c_r x_r` is the cost of the solution. -/
lemma cost_x_sum_solCost : (∑ p ∈ S, cost I p * x01 S p) = solCost I S := by
  rw [Finset.sum_congr rfl (fun p hp => by rw [x_one_on_S p hp, mul_one]), solCost]

namespace P2MHole01_722e7ea9
theorem solution {n : ℕ} {I : Instance n} {S : Finset (List (Fin (n + (1 : ℕ))))} (hS : IsVRPTWSolution I S)
  (i : Fin (n + (1 : ℕ))) (hi : i ≠ (0 : Fin (n + (1 : ℕ)))) : ∑ p ∈ S, ↑(List.count i p) * (x01 S) p = (1 : ℝ) := by
  refine (sum_congr rfl (fun p hp => by rw [x_one_on_S p hp, mul_one])).trans ?_
  exact hS.2 i hi
end P2MHole01_722e7ea9

/-- The covering rows: each customer is visited exactly once, weighted by the coordinates. -/
lemma cover_sum_eq (hS : IsVRPTWSolution I S) (i : Fin (n + 1)) (hi : i ≠ 0) :
    ∑ p ∈ S, (p.count i : ℝ) * x01 S p = 1 := by
  (first | exact P2MHole01_722e7ea9.solution hS i hi | (apply P2MHole01_722e7ea9.solution <;> assumption))

namespace P2MHole02_a0973875
/-- Sum of `f` over the adjacent pairs of `l`, in the sense of `l.zip l.tail`:
if every adjacent pair of `l` has nonnegative `f`-value, the sum is nonnegative. -/
lemma zipTailSumNonneg {α : Type*} {f : α → α → ℝ} (l : List α)
    (hf : ∀ k (hk : k + 1 < l.length), 0 ≤ f l[k] l[k + 1]) :
    0 ≤ ((l.zip l.tail).map (fun e => f e.1 e.2)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      have hl1 : (a :: b :: rest').length = 2 + rest'.length := by
        rw [List.length_cons, List.length_cons]
        omega
      have hl2 : (a :: b :: rest').length = 1 + (b :: rest').length := by
        rw [List.length_cons, List.length_cons]
        omega
      apply add_nonneg
      · exact hf 0 (by omega)
      · exact ih (fun k hk => by
          have : k + 1 + 1 < (a :: b :: rest').length := by omega
          exact hf (k + 1) this)

theorem solution {n : ℕ} {I : Instance n} {S : Finset (List (Fin (n + (1 : ℕ))))}
  (hc : ∀ (i j : Fin (n + (1 : ℕ))), I.arc i j → (0 : ℝ) ≤ I.c i j) (hS : IsVRPTWSolution I S)
  (p : List (Fin (n + (1 : ℕ)))) (hp : p ∈ S) : (0 : ℝ) ≤ cost I p := by
  have hroute : IsRoute I p := hS.1 p hp
  have harc : ArcsOK I p := hroute.1.2.2.1
  have hterm : ∀ k (hk : k + 1 < (nodes p).length), 0 ≤ I.c (nodes p)[k] (nodes p)[k + 1] := by
    intro k hk
    exact hc (nodes p)[k] (nodes p)[k + 1] (harc k hk)
  have hf : 0 ≤ (((nodes p).zip (nodes p).tail).map (fun e => I.c e.1 e.2)).sum :=
    zipTailSumNonneg (nodes p) hterm
  simp [cost, arcSum]
  exact hf
end P2MHole02_a0973875

-- riskiest
/-- A feasible route uses only arcs of `A`; with nonnegative arc costs its cost is nonnegative. -/
lemma cost_nonneg (hc : ∀ i j, I.arc i j → 0 ≤ I.c i j) (hS : IsVRPTWSolution I S)
    (p : List (Fin (n + 1))) (hp : p ∈ S) : 0 ≤ cost I p := by
  (first | exact P2MHole02_a0973875.solution hc hS p hp | (apply P2MHole02_a0973875.solution <;> assumption))

/-- Hence the cost of the whole solution is nonnegative. -/
lemma solCost_nonneg (hc : ∀ i j, I.arc i j → 0 ≤ I.c i j) (hS : IsVRPTWSolution I S) :
    0 ≤ solCost I S := by
  exact Finset.sum_nonneg (fun p hp => cost_nonneg hc hS p hp)

theorem solution {n : ℕ} (I : Instance n)
    (hc : ∀ i j, I.arc i j → 0 ≤ I.c i j)
    (S : Finset (List (Fin (n + 1)))) (hS : IsVRPTWSolution I S) :
    ∃ z : LPPoint n, LPFeasible I {p | IsPath3 I p} z ∧
      z.x.support = S ∧ (∀ p ∈ S, z.x p = 1) ∧
      z.Xd = S.card ∧ z.Xc = solCost I S ∧ objective I z = solCost I S := by
  set z : LPPoint n := ⟨x01 S, (S.card : ℝ), solCost I S⟩
  have hzx : z.x = x01 S := rfl
  have hzxsup : z.x.support = S := by rw [hzx]; exact x01_support
  have hsum : ∑ p ∈ z.x.support, z.x p = z.Xd := by
    rw [hzxsup, hzx]
    exact x_sum_card
  have hsumc : ∑ p ∈ z.x.support, cost I p * z.x p = z.Xc := by
    rw [hzxsup, hzx]
    exact cost_x_sum_solCost
  have hXc : z.Xc = solCost I S := rfl
  have hobj : objective I z = solCost I S := by
    dsimp only [objective]
    rw [hsumc, hXc]
  have hnonneg : ∀ p, 0 ≤ z.x p := by
    intro p
    have h : z.x p = if h : p ∈ S then (1 : ℝ) else 0 := by
      rw [hzx, x01]
      simp
    rw [h]
    split_ifs
    · norm_num
    · norm_num
  have hcover : ∀ i : Fin (n + 1), i ≠ 0 → 1 ≤ ∑ p ∈ z.x.support, (p.count i : ℝ) * z.x p := by
    intro i hi
    have h : ∑ p ∈ z.x.support, (p.count i : ℝ) * z.x p = 1 := by
      rw [hzxsup, hzx]
      exact cover_sum_eq hS i hi
    linarith [h]
  refine ⟨z, ⟨fun p hp => S_cols_path3 hS p hp, hnonneg, hcover, hsum, hsumc,
          Nat.cast_nonneg _, solCost_nonneg hc hS⟩,
          hzxsup, fun p hp => by rw [hzx]; exact x_one_on_S p hp, rfl, hXc, hobj⟩
