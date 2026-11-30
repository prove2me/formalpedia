-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_optimal_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:41.729765+00:00
-- url     : https://prove2.me/submissions/3990be1f-7cf5-4fa7-8042-0ce68ab72cc4

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_76.hex_17.Thm_SplitDeliveryVRPTW_Known_exists_elementary_le

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

/-- node at position `k` of the path of `vs` (default `start` out of range). -/
abbrev nd (vs : List (Fin n)) (k : ℕ) : Node n := (nodePath vs).getD k .start

/-- the cost of the `k`-th arc of the path of `vs`. -/
abbrev arcC (I : Instance n) (vs : List (Fin n)) (k : ℕ) : ℝ := I.c (nd vs k) (nd vs (k + 1))

theorem Route.cost_eq (r : Route I) :
    r.cost = ∑ k ∈ Finset.range (r.visits.length + 1), arcC I r.visits k := rfl

/-- cost of the path of a visit list -/
abbrev pathCost (I : Instance n) (vs : List (Fin n)) : ℝ :=
  ∑ k ∈ Finset.range (vs.length + 1), arcC I vs k

theorem pathCost_nonneg (I : Instance n) (vs : List (Fin n)) : 0 ≤ pathCost I vs :=
  Finset.sum_nonneg (fun _ _ => I.c_nonneg _ _)

/-- The costs, bounded by `C`, of feasible solutions with elementary routes form a finite set. -/
theorem finite_elementary_costs (C : ℝ) :
    {x : ℝ | ∃ S : Solution I, S.Feasible ∧ (∀ f, (S.routes f).visits.Nodup) ∧ S.cost = x ∧
      x ≤ C}.Finite := by
  classical
  let P := {l : List (Fin n) // l.Nodup}
  let N : ℕ := ∑ l : P, ⌈C / pathCost I l.1⌉₊
  let F : (P → Fin (N + 1)) → ℝ := fun σ => ∑ l : P, ((σ l : ℕ) : ℝ) * pathCost I l.1
  refine (Set.finite_range F).subset ?_
  rintro x ⟨S, -, hel, rfl, hC⟩
  let h : Fin S.m → P := fun f => ⟨(S.routes f).visits, hel f⟩
  let cnt : P → ℕ := fun l => (Finset.univ.filter (fun f => h f = l)).card
  have hcost : S.cost = ∑ l : P, (cnt l : ℝ) * pathCost I l.1 := by
    unfold Solution.cost
    rw [← Finset.sum_fiberwise Finset.univ h (fun f => (S.routes f).cost)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => pathCost I l.1), Finset.sum_const, nsmul_eq_mul]
    intro f hf
    simp only [Finset.mem_filter] at hf
    rw [Route.cost_eq]
    have : (S.routes f).visits = l.1 := congrArg Subtype.val hf.2
    rw [this]
  have hbound : ∀ l : P, 0 < pathCost I l.1 → cnt l ≤ N := by
    intro l hl
    have h1 : (cnt l : ℝ) * pathCost I l.1 ≤ C := by
      refine le_trans ?_ (hcost ▸ hC)
      exact Finset.single_le_sum (f := fun l : P => (cnt l : ℝ) * pathCost I l.1)
        (fun l _ => mul_nonneg (Nat.cast_nonneg _) (pathCost_nonneg I l.1)) (Finset.mem_univ l)
    have h2 : (cnt l : ℝ) ≤ C / pathCost I l.1 := by rw [le_div_iff₀ hl]; exact h1
    have h3 : cnt l ≤ ⌈C / pathCost I l.1⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil _)
    exact h3.trans (Finset.single_le_sum (f := fun l : P => ⌈C / pathCost I l.1⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  refine ⟨fun l => ⟨min (cnt l) N, by omega⟩, ?_⟩
  show F _ = S.cost
  rw [hcost]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases (pathCost_nonneg I l.1).lt_or_eq with hl | hl
  · simp only
    rw [min_eq_left (hbound l hl)]
  · rw [← hl]; simp

/-- Existence of an optimal solution. -/
theorem exists_optimal_solution (I : Instance n) (hTri : I.TriangleInequality)
    (hFeas : ∃ S : Solution I, S.Feasible) : ∃ S : Solution I, S.IsOptimal := by
  obtain ⟨S0, hS0⟩ := hFeas
  obtain ⟨S1, hS1, -, hel1⟩ := exists_elementary_le hTri S0 hS0
  set X := {x : ℝ | ∃ S : Solution I, S.Feasible ∧ (∀ f, (S.routes f).visits.Nodup) ∧
    S.cost = x ∧ x ≤ S1.cost} with hX
  have hfin : X.Finite := finite_elementary_costs S1.cost
  have hne : X.Nonempty := ⟨S1.cost, S1, hS1, hel1, rfl, le_rfl⟩
  obtain ⟨x0, hx0, hmin⟩ := Set.exists_min_image X id hfin hne
  obtain ⟨S, hS, hel, hcx, hx0C⟩ := hx0
  refine ⟨S, hS, fun T hT => ?_⟩
  obtain ⟨T', hT', hcT, helT⟩ := exists_elementary_le hTri T hT
  rcases le_total T'.cost S1.cost with h | h
  · have := hmin T'.cost ⟨T', hT', helT, rfl, h⟩
    simp only [id] at this
    linarith
  · linarith

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} (I : Instance n) (hTri : I.TriangleInequality)
    (hFeas : ∃ S : Solution I, S.Feasible) : ∃ S : Solution I, S.IsOptimal :=
  exists_optimal_solution I hTri hFeas
