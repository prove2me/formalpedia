-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.cut_polytope_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:17:29.206618+00:00
-- url     : https://prove2.me/submissions/9c54897a-81d4-4ded-9b40-576e2c21343a

import Mathlib
import Theorems.hex_91.hex_c1.Thm_DirectedGlobalMincut_Sampling_cut_polytope_swap_hull

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    let P : Set (Fin m → ℝ) := {h | (∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S}
    P = convexHull ℝ {x | x ∈ P ∧ ∃ R : Finset (Fin m), x = incidence R} ∧
      ∀ h ∈ P.extremePoints ℝ, ∃ R : Finset (Fin m), h = incidence R := by
  intro P
  set X : Set (Fin m → ℝ) := {x | x ∈ P ∧ ∃ R : Finset (Fin m), x = incidence R} with hX
  have hconv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun e => ?_, ?_, fun S hS => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1]
      rw [← add_mul, hab, one_mul]
    · have h1 := hx.2.2 S hS
      have h2 := hy.2.2 S hS
      simp only [cutWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      have hs : ∑ e ∈ G.enteringArcs S, (incidence T e + (a * x e + b * y e)) =
          a * ∑ e ∈ G.enteringArcs S, (incidence T e + x e) +
            b * ∑ e ∈ G.enteringArcs S, (incidence T e + y e) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _
        linear_combination (-(incidence T e)) * hab
      rw [hs]; nlinarith
  have hXP : X ⊆ P := fun x hx => hx.1
  have hPX : P ⊆ convexHull ℝ X := by
    intro h hh
    obtain ⟨ι, _, w, R, σ, hw0, hw1, hR, heq⟩ := (cut_polytope_swap_hull G r T hT h).1 hh
    have hmem : ∀ i, 0 < w i → incidence (R i) ∈ P := by
      intro i hi
      exact (cut_polytope_swap_hull G r T hT (incidence (R i))).2
        ⟨Unit, inferInstance, fun _ => 1, fun _ => R i, fun _ => σ i, fun _ => zero_le_one,
          by simp, fun _ _ => hR i hi, fun e => by simp⟩
    have hpos : ∀ i ∈ (Finset.univ : Finset ι), w i ≠ 0 → 0 < w i :=
      fun i _ hne => lt_of_le_of_ne (hw0 i) (Ne.symm hne)
    have hrepr : h = ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i • incidence (R i) := by
      ext e
      rw [heq e, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_filter_of_ne]
      intro i _ hne
      exact lt_of_le_of_ne (hw0 i) (fun h0 => hne (by rw [← h0]; ring))
    rw [hrepr]
    apply (convex_convexHull ℝ X).sum_mem
    · intro i _; exact hw0 i
    · rw [Finset.sum_filter_of_ne hpos]; exact hw1
    · intro i hi
      exact subset_convexHull ℝ X ⟨hmem i (Finset.mem_filter.1 hi).2, R i, rfl⟩
  have hPeq : P = convexHull ℝ X := le_antisymm hPX (convexHull_min hXP hconv)
  refine ⟨hPeq, fun h hh => ?_⟩
  have h1 : h ∈ (convexHull ℝ X).extremePoints ℝ := by rw [← hPeq]; exact hh
  obtain ⟨-, R, hR⟩ := extremePoints_convexHull_subset h1
  exact ⟨R, hR⟩
