-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.robustValue_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:13.554541+00:00
-- url     : https://prove2.me/submissions/55c0ebc8-07c5-4e94-b82c-8ef7beba84bb

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPVert
open RobustOpt2009.RobustMDP

lemma bdd_hull {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∀ x ∈ convexHull ℝ S, ∑ j, x j * v j ≤ ∑ j, |v j| := by
  intro x hx
  have hx' : x ∈ stdSimplex ℝ (Fin n) :=
    (convexHull_min hS (convex_stdSimplex ℝ (Fin n))) hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma sSup_hull {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (v : Fin n → ℝ) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' convexHull ℝ S) =
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  set f : (Fin n → ℝ) → ℝ := fun p => ∑ j, p j * v j with hf
  have hbS : BddAbove (f '' S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_hull S hS v p (subset_convexHull ℝ S hp)
  have hbH : BddAbove (f '' convexHull ℝ S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_hull S hS v p hp
  have hconv : ConvexOn ℝ (convexHull ℝ S) f := by
    have hlin : f = (∑ j, (v j) • (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)) := by
      funext p; simp [hf, LinearMap.sum_apply, mul_comm]
    rw [hlin]
    exact LinearMap.convexOn _ (convex_convexHull ℝ S)
  apply le_antisymm
  · apply csSup_le ((hne.mono (subset_convexHull ℝ S)).image f)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hconv.exists_ge_of_mem_convexHull (subset_convexHull ℝ S) hx
    exact le_trans hxy (le_csSup hbS ⟨y, hy, rfl⟩)
  · apply csSup_le (hne.image f)
    rintro _ ⟨x, hx, rfl⟩
    exact le_csSup hbH ⟨x, subset_convexHull ℝ S hx, rfl⟩

lemma rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

end RDPVert

open RobustOpt2009.RobustMDP RDPVert in
theorem solution {n m N : ℕ} (M : Robust.Model n m N)
    (F : Fin N → Fin n → Fin m → Finset (Fin n → ℝ)) (hF : ∀ t i a, (F t i a).Nonempty)
    (hrows : ∀ t i a, M.rows t i a = convexHull ℝ (↑(F t i a) : Set (Fin n → ℝ)))
    (t : ℕ) (h : t < N) (i : Fin n) :
    Robust.robustValue M t i =
      ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a +
        (F ⟨t, h⟩ i a).sup' (hF ⟨t, h⟩ i a)
          (fun p => ∑ j, p j * Robust.robustValue M (t + 1) j)) := by
  rw [rv_lt M t h]
  refine iInf_congr fun a => ?_
  unfold Robust.actionValue
  congr 1
  have hsub : (↑(F ⟨t, h⟩ i a) : Set (Fin n → ℝ)) ⊆ stdSimplex ℝ (Fin n) := by
    intro p hp
    exact M.rows_simplex ⟨t, h⟩ i a (by rw [hrows]; exact subset_convexHull ℝ _ hp)
  rw [hrows, sSup_hull _ (by exact_mod_cast hF ⟨t, h⟩ i a) hsub, Finset.sup'_eq_csSup_image]
