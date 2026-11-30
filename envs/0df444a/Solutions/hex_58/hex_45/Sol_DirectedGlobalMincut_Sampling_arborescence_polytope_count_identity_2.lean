-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.arborescence_polytope_count_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:02.396305+00:00
-- url     : https://prove2.me/submissions/6efbd2ce-819c-49eb-8844-10fe6805d8a0

import Mathlib
import Theorems.hex_2b.hex_0a.Thm_DirectedGlobalMincut_Sampling_tree_arcs_count_identity

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (S : Finset (Fin n)) (hr : r ∉ S) :
    ∀ x ∈ arborescencePolytope G r,
      ∑ e ∈ G.enteringArcs S, x e +
        ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e = (S.card : ℝ) := by
  intro x hx
  let F : (Fin m → ℝ) → ℝ := fun y => ∑ e ∈ G.enteringArcs S, y e +
    ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), y e
  have hconv : Convex ℝ {y : Fin m → ℝ | F y = (S.card : ℝ)} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_setOf_eq, F] at hy hz ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have : a * (∑ e ∈ G.enteringArcs S, y e) + b * (∑ e ∈ G.enteringArcs S, z e) +
        (a * (∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), y e) +
          b * (∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), z e)) =
        a * F y + b * F z := by simp only [F]; ring
    rw [this]
    have hy' : F y = (S.card : ℝ) := hy
    have hz' : F z = (S.card : ℝ) := hz
    rw [hy', hz', ← add_mul, hab, one_mul]
  have hsub : {y | ∃ T, IsTree G r T ∧ y = incidence T} ⊆
      {y : Fin m → ℝ | F y = (S.card : ℝ)} := by
    rintro y ⟨T, hT, rfl⟩
    simp only [Set.mem_setOf_eq, F, incidence]
    rw [Finset.sum_boole, Finset.sum_boole]
    have h := tree_arcs_count_identity G r T hT S hr
    have e1 : (G.enteringArcs S).filter (fun e => e ∈ T) = T ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    have e2 : (Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).filter
        (fun e => e ∈ T) = T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S) := by
      ext e; simp [and_comm]
    rw [e1, e2]
    exact_mod_cast h
  exact convexHull_min hsub hconv hx
