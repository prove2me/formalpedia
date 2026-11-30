-- Prove2me | solution 1 for MetricTSPSublinear.claim_7_1_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:10:16.256643+00:00
-- url     : https://prove2.me/submissions/e6d2458c-4314-4c82-8c3e-d7ca79a5cc64

import Mathlib
import Theorems.hex_5e.hex_4e.Thm_MetricTSPSublinear_claim_7_1_monotone_cover

open Finset

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) {ι Seg : Type} [Fintype Seg] [DecidableEq Seg]
    (σ : ℝ) (hσ : 0 < σ) (frag : Fin n → ι) (path : Fin n → List Seg) (y : Seg → ℝ)
    (anc : Seg → Seg → Prop) (rk : Seg → ℕ) (hrk : ∀ e f, anc e f → rk f < rk e)
    (hanc : ∀ e f, anc e f → ∀ u (i : Fin (path u).length), (path u).get i = f →
      ∃ i' : Fin (path u).length, i < i' ∧ (path u).get i' = e)
    (hcover : ∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ y ((path u).get i) + y ((path v).get j)) :
    ∃ π : Equiv.Perm Seg,
      (∀ u v, frag u ≠ frag v → ∀ (i : Fin (path u).length) (j : Fin (path v).length),
        d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ y (π ((path u).get i)) + y (π ((path v).get j))) ∧
      ∑ s, y (π s) = ∑ s, y s ∧ ∀ e f, anc e f → y (π f) ≤ y (π e) := by
  classical
  let Cov : (Seg → ℝ) → Prop := fun z => ∀ u v, frag u ≠ frag v →
    ∀ (i : Fin (path u).length) (j : Fin (path v).length),
      d u v < ((i : ℝ) + 1 + ((j : ℝ) + 1)) * σ → 1 ≤ z ((path u).get i) + z ((path v).get j)
  let Φ : Equiv.Perm Seg → ℝ := fun π => ∑ s, y (π s) * (rk s : ℝ)
  set S : Finset (Equiv.Perm Seg) := univ.filter (fun π => Cov (fun s => y (π s))) with hS
  have hne : S.Nonempty := ⟨1, by simp [hS, Cov]; exact hcover⟩
  obtain ⟨π, hπS, hπmax⟩ := exists_max_image S Φ hne
  have hπ : Cov (fun s => y (π s)) := by simpa [hS] using hπS
  refine ⟨π, hπ, Equiv.sum_comp π y, ?_⟩
  intro e f hef
  by_contra hlt
  push Not at hlt
  have hne' : e ≠ f := by intro h; subst h; exact lt_irrefl _ (hrk e e hef)
  -- swap keeps the cover feasible
  obtain ⟨hcov', -⟩ := MetricTSPSublinear.claim_7_1_monotone_cover d σ hσ frag path (fun s => y (π s)) e f
    (hanc e f hef) hπ hlt
  set π' : Equiv.Perm Seg := (Equiv.swap e f).trans π with hπ'
  have hπ'app : ∀ s, π' s = π (Equiv.swap e f s) := fun s => rfl
  have hπ'S : π' ∈ S := by
    simp only [hS, mem_filter, mem_univ, true_and, Cov, hπ'app]; exact hcov'
  have hle := hπmax π' hπ'S
  -- but Φ strictly increased
  have hdiff : Φ π' - Φ π = (y (π f) - y (π e)) * ((rk e : ℝ) - rk f) := by
    simp only [Φ, hπ'app, ← sum_sub_distrib]
    rw [← sum_erase_add _ _ (mem_univ e), ← sum_erase_add _ _ (mem_erase.mpr ⟨hne'.symm, mem_univ f⟩)]
    have hz : ∑ x ∈ (univ.erase e).erase f,
        (y (π (Equiv.swap e f x)) * (rk x : ℝ) - y (π x) * rk x) = 0 := by
      apply sum_eq_zero; intro x hx
      simp only [mem_erase] at hx
      rw [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]; ring
    rw [hz, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have hpos : 0 < (y (π f) - y (π e)) * ((rk e : ℝ) - rk f) := by
    apply mul_pos (by linarith)
    have := hrk e f hef
    have : (rk f : ℝ) < rk e := by exact_mod_cast this
    linarith
  linarith
