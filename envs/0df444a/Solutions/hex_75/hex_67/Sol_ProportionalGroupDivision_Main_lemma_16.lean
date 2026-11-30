-- Prove2me | solution 1 for ProportionalGroupDivision.Main.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:31:32.525505+00:00
-- url     : https://prove2.me/submissions/e8d09908-87ba-4a27-9275-743bc8d22f98

import Mathlib
import Theorems.hex_29.hex_06.Thm_ProportionalGroupDivision_Main_theorem_15

open Finset

namespace HAD16aux

lemma sum_pad {m N : ℕ} (h : N ≤ m) (f : Fin m → ℝ) (hf : ∀ g : Fin m, N ≤ g.val → f g = 0) :
    ∑ g, f g = ∑ g : Fin N, f (Fin.castLE h g) := by
  have hS : (Finset.univ.filter (fun g : Fin m => g.val < N)) = (Finset.univ : Finset (Fin N)).map (Fin.castLEEmb h) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨a, rfl⟩; simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun g : Fin m => g.val < N)))
    (fun g _ hg => hf g (by simpa using hg)), hS, Finset.sum_map]
  rfl

end HAD16aux

open HAD16aux in
theorem solution (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ B : Matrix (Fin (2 * r)) (Fin m) ℝ, (∀ i g, B i g = 0 ∨ B i g = 1) ∧
        ∀ v : Fin m → ℝ, (∀ g, v g = 0 ∨ v g = 1) →
          ∃ i : Fin (2 * r),
            ∑ g, B i g * v g ≤
              ∑ g, B i g * (1 / (k : ℝ)) - Real.sqrt ((r : ℝ) - 1) / 16 +
                max 0 (∑ g, v g - (m : ℝ) / k) := by
  obtain ⟨A, hA01, hA⟩ := ProportionalGroupDivision.Main.theorem_15 r k hr hk
  refine ⟨r * k, fun m hm => ?_⟩
  let A' : Fin r → Fin m → ℝ := fun a g => if h : g.val < r * k then A a ⟨g.val, h⟩ else 0
  let e : Fin (2 * r) ≃ Fin r ⊕ Fin r := (finCongr (two_mul r)).trans finSumFinEquiv.symm
  have hA'01 : ∀ a g, A' a g = 0 ∨ A' a g = 1 := by
    intro a g; simp only [A']; split_ifs
    · exact hA01 _ _
    · left; rfl
  refine ⟨fun i g => Sum.elim (fun a => A' a g) (fun a => 1 - A' a g) (e i), ?_, ?_⟩
  · intro i g
    cases he : e i with
    | inl a => simpa [he] using hA'01 a g
    | inr a => rcases hA'01 a g with h | h <;> simp [he, h]
  · intro v hv
    set s := Real.sqrt ((r : ℝ) - 1) / 16
    let v0 : Fin (r * k) → ℝ := fun g => v (Fin.castLE hm g)
    obtain ⟨a, ha⟩ := hA v0 (fun g => hv _)
    have hD : ∑ g, A' a g * (v g - 1 / (k:ℝ)) = ∑ g, A a g * (v0 g - 1 / (k:ℝ)) := by
      rw [sum_pad hm]
      · congr 1; ext g; simp [A', v0]
      · intro g hg; simp [A', not_lt.mpr hg]
    rw [← hD] at ha
    have hsplitD : ∑ g, A' a g * (v g - 1 / (k:ℝ)) =
        ∑ g, A' a g * v g - ∑ g, A' a g * (1 / (k:ℝ)) := by
      rw [← Finset.sum_sub_distrib]; congr 1; ext g; ring
    have hconst : ∑ _g : Fin m, (1 / (k:ℝ)) = (m:ℝ) / k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rcases le_abs'.mp ha with hneg | hpos
    · refine ⟨e.symm (Sum.inl a), ?_⟩
      simp only [Equiv.apply_symm_apply, Sum.elim_inl]
      have := le_max_left (0:ℝ) (∑ g, v g - (m:ℝ) / k)
      linarith
    · refine ⟨e.symm (Sum.inr a), ?_⟩
      simp only [Equiv.apply_symm_apply, Sum.elim_inr]
      have h1 : ∑ g, (1 - A' a g) * v g = ∑ g, v g - ∑ g, A' a g * v g := by
        rw [← Finset.sum_sub_distrib]; congr 1; ext g; ring
      have h2 : ∑ g, (1 - A' a g) * (1 / (k:ℝ)) = (m:ℝ) / k - ∑ g, A' a g * (1 / (k:ℝ)) := by
        rw [← hconst, ← Finset.sum_sub_distrib]; congr 1; ext g; ring
      rw [h1, h2]
      have := le_max_right (0:ℝ) (∑ g, v g - (m:ℝ) / k)
      linarith
