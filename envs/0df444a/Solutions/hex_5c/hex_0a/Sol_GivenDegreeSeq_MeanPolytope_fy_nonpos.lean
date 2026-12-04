-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.fy_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:46:54.711834+00:00
-- url     : https://prove2.me/submissions/e3e5f061-882d-4aa4-886c-ebaea89e555c

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

open GivenDegreeSeq.MeanPolytope

open Classical in
lemma gds_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    ∑ i, x i * degSeq G i =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then x i + x j else 0) := by
  classical
  have hdeg : ∀ i, degSeq G i = ∑ j, (if G.Adj i j then (1 : ℝ) else 0) := by
    intro i
    simp only [degSeq, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_boole]
  have h1 : ∀ i, x i * degSeq G i = ∑ j, (if G.Adj i j then x i else 0) := by
    intro i; rw [hdeg, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_filter]
  have h2 : ∀ i j : Fin n, (if i < j then (if G.Adj i j then x i + x j else 0) else 0) =
      (if i < j then (if G.Adj i j then x i else 0) else 0) +
      (if i < j then (if G.Adj i j then x j else 0) else 0) := by
    intro i j; split_ifs <;> simp
  simp_rw [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then (if G.Adj i j then x j else 0) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have : ¬ j < i := lt_asymm hij
    simp [hij, this]
  · by_cases hji : j < i
    · simp [hij, hji, G.adj_comm j i]
    · have : i = j := le_antisymm (not_lt.1 hji) (not_lt.1 hij)
      subst this; simp

lemma gds_fy_D {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : fy (degSeq G) x ≤ 0 := by
  unfold fy
  rw [gds_sum_deg, sub_nonpos]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · calc x i + x j = Real.log (Real.exp (x i + x j)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 + Real.exp (x i + x j)) :=
        Real.log_le_log (Real.exp_pos _) (by linarith)
  · exact Real.log_nonneg (by linarith [Real.exp_pos (x i + x j)])

theorem solution {n : ℕ} :
    ∀ y ∈ convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n), ∀ x : Fin n → ℝ,
      GivenDegreeSeq.MeanPolytope.fy y x ≤ 0 := by
  intro y hy x
  set C := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    Real.log (1 + Real.exp (x i + x j))
  have hlin : IsLinearMap ℝ (fun y : Fin n → ℝ => ∑ i, x i * y i) :=
    ⟨fun a b => by simp [mul_add, Finset.sum_add_distrib],
     fun c a => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring⟩
  have hS : convexHull ℝ (D n) ⊆ {y | ∑ i, x i * y i ≤ C} := by
    refine convexHull_min ?_ (convex_halfSpace_le hlin C)
    rintro _ ⟨G, rfl⟩
    have := gds_fy_D G x
    unfold fy at this
    simp only [Set.mem_ofPred_eq]; linarith
  have := hS hy
  simp only [Set.mem_ofPred_eq] at this
  unfold fy; linarith
