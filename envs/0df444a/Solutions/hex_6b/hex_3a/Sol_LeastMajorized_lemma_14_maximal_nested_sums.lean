-- Prove2me | solution 1 for LeastMajorized.lemma_14_maximal_nested_sums
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:04:26.103154+00:00
-- url     : https://prove2.me/submissions/bb7f5f9d-f70e-4fa9-862d-59d6e9952fa6

import Mathlib
import Definitions.hex_02.hex_e0.Def_LeastMajorized_IsLeastWeakSuperABMajorized

open LeastMajorized

theorem solution {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : IsClosed C) (hCb : Bornology.IsBounded C)
    (hleast : ∀ b : Fin n → ℝ, ∃ x, IsLeastWeakSuperABMajorized (fun _ => 1) b C x) :
    ∀ π : Equiv.Perm (Fin n), ∃ xs ∈ C, ∀ x ∈ C, ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x (π i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), xs (π i) := by
  intro π
  obtain ⟨R0, hR0⟩ := hCb.exists_norm_le
  set R : ℝ := max R0 0 with hR
  have hR0' : 0 ≤ R := le_max_right _ _
  have hbd : ∀ x ∈ C, ∀ i, |x i| ≤ R := by
    intro x hx i
    have h1 := norm_le_pi_norm x i
    have h2 := hR0 x hx
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_trans h2 (le_max_left _ _))
  set L : ℝ := 4 * R + 4 with hL
  set b : Fin n → ℝ := fun i => L * ((π.symm i : ℕ) : ℝ) with hb
  obtain ⟨xs, hxsC, hxs⟩ := hleast b
  refine ⟨xs, hxsC, ?_⟩
  intro x hx k
  set α : ℝ := L * ((k : ℕ) + 1 / 2 : ℝ) with hα
  set φ : ℝ → ℝ := fun t => max 0 (α - t) with hφ
  have hanti : Antitone φ := by
    intro s t hst; simp only [hφ]; exact max_le_max le_rfl (by linarith)
  have hconv : ConvexOn ℝ Set.univ φ := by
    have h1 : ConvexOn ℝ Set.univ (fun _ : ℝ => (0 : ℝ)) := convexOn_const _ convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun t : ℝ => α - t) := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul]
      have : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
      nlinarith
    exact h1.sup h2
  have hcont : Continuous φ := by simp only [hφ]; fun_prop
  have key : ∀ z ∈ C, ∑ i, (1 : ℝ) * φ ((z i + b i) / 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), (α - L * ((i : ℕ) : ℝ) - z (π i)) := by
    intro z hz
    rw [← Equiv.sum_comp π, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hb, Equiv.symm_apply_apply, one_mul, div_one, hφ]
    have hzi := abs_le.mp (hbd z hz (π i))
    split_ifs with hik
    · have : ((i : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast hik
      rw [max_eq_right (by nlinarith)]; ring
    · have : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by
        have : (k : ℕ) + 1 ≤ (i : ℕ) := by
          have := not_le.mp hik; exact this
        exact_mod_cast this
      rw [max_eq_left (by nlinarith)]
  have h := hxs x hx φ hanti hconv hcont
  rw [key xs hxsC, key x hx] at h
  simp only [Finset.sum_sub_distrib] at h
  linarith
