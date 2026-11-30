-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.marginal_contraction_iterate_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:36.791315+00:00
-- url     : https://prove2.me/submissions/953ac48d-cd75-453b-8fd2-2b2d21422834

import Mathlib
import Theorems.hex_9e.hex_83.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_exact

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T₀ : Finset (Fin m))
    (hT₀ : IsTree G r T₀) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) (t : ℕ) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e =
        (1 - (2 : ℝ)⁻¹ ^ t) * x e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e := by
  classical
  induction t with
  | zero =>
    refine ⟨1, fun _ => 1, fun _ => T₀, fun _ => zero_le_one, by simp, fun _ => hT₀, fun e => ?_⟩
    simp
  | succ t ih =>
    obtain ⟨k, c, U, hc0, hc1, hU, hm⟩ := ih
    have hstep : ∀ i : Fin k, ∃ (k' : ℕ) (c' : Fin k' → ℝ) (U' : Fin k' → Finset (Fin m)),
        (∀ j, 0 ≤ c' j) ∧ ∑ j, c' j = 1 ∧ (∀ j, IsTree G r (U' j)) ∧
        ∀ e, ∑ j, c' j * incidence (U' j) e = (incidence (U i) e + x e) / 2 :=
      fun i => marginal_contraction_exact G r (U i) (hU i) x hx
    choose k' c' U' hc0' hc1' hU' hm' using hstep
    let J := Σ i : Fin k, Fin (k' i)
    let eqv : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    let cJ : J → ℝ := fun j => c j.1 * c' j.1 j.2
    let UJ : J → Finset (Fin m) := fun j => U' j.1 j.2
    have hJ : ∀ F : J → ℝ, ∑ j, F (eqv.symm j) = ∑ j, F j := fun F => Equiv.sum_comp eqv.symm F
    refine ⟨Fintype.card J, fun j => cJ (eqv.symm j), fun j => UJ (eqv.symm j),
      fun j => mul_nonneg (hc0 _) (hc0' _ _), ?_, fun j => hU' _ _, fun e => ?_⟩
    · rw [hJ cJ]
      simp only [cJ, J, Fintype.sum_sigma]
      simp_rw [← Finset.mul_sum, hc1', mul_one]; exact hc1
    · rw [hJ (fun j => cJ j * incidence (UJ j) e)]
      simp only [cJ, UJ, J, Fintype.sum_sigma]
      have : ∀ i : Fin k, ∑ j, c i * c' i j * incidence (U' i j) e =
          c i * ((incidence (U i) e + x e) / 2) := by
        intro i; rw [← hm' i e, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [this]
      have h2 : ∑ i, c i * ((incidence (U i) e + x e) / 2) =
          ((∑ i, c i * incidence (U i) e) + x e * ∑ i, c i) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h2, hm e, hc1, pow_succ]; ring
