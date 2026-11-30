-- Prove2me | solution 1 for DantzigSimplex.Technique.Supplement.theorem_a_basic_feasible
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:57.691193+00:00
-- url     : https://prove2.me/submissions/bf656005-1666-4373-9b9b-57ac7d3508ca

import Mathlib
import Definitions.hex_b2.hex_22.Def_DantzigSimplex_Technique_Problem

open DantzigSimplex
open DantzigSimplex.Technique

open DantzigSimplex.Technique

theorem solution {m n : ℕ} (p : Problem m n)
    (hfeas : ∃ w : Fin n → ℝ, p.Feasible w) :
    ∃ w : Fin n → ℝ, p.Feasible w ∧
      (Finset.univ.filter (fun j => 0 < w j)).card ≤ m ∧
      (n : ℤ) - (m : ℤ) ≤ ((Finset.univ.filter (fun j => w j = 0)).card : ℤ) := by
        classical
        have hex : ∃ k, ∃ w : Fin n → ℝ, p.Feasible w ∧ (Finset.univ.filter (fun j => 0 < w j)).card = k := by
          obtain ⟨w, hw⟩ := hfeas
          exact ⟨_, w, hw, rfl⟩
        obtain ⟨w, hw, hwk⟩ := Nat.find_spec hex
        have hmin : ∀ v : Fin n → ℝ, p.Feasible v →
            Nat.find hex ≤ (Finset.univ.filter (fun j => 0 < v j)).card := by
          intro v hv
          exact Nat.find_min' hex ⟨v, hv, rfl⟩
        set S := Finset.univ.filter (fun j => 0 < w j) with hS
        have hind : LinearIndepOn ℝ p.col (S : Set (Fin n)) := by
          by_contra hdep
          rw [linearIndepOn_finset_iff] at hdep
          push Not at hdep
          obtain ⟨f, hf0, i, hiS, hfi⟩ := hdep
          have hg : ∃ g : Fin n → ℝ, (∀ j, w j = 0 → g j = 0) ∧ (∑ j, g j • p.col j = 0) ∧ ∃ j, 0 < g j := by
            let g0 : Fin n → ℝ := fun j => if j ∈ S then f j else 0
            have hg0 : ∑ j, g0 j • p.col j = 0 := by
              rw [← hf0]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S)]
              have h2 : ∑ x ∈ Finset.univ.filter (fun j => ¬ j ∈ S), g0 x • p.col x = 0 := by
                apply Finset.sum_eq_zero
                intro x hx
                simp only [Finset.mem_filter] at hx
                simp [g0, hx.2]
              rw [h2, add_zero]
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              apply Finset.sum_congr rfl
              intro x hx
              simp [g0, hx]
            have hsupp : ∀ j, w j = 0 → g0 j = 0 := by
              intro j hj
              have : j ∉ S := by simp [hS, hj]
              simp [g0, this]
            rcases lt_or_gt_of_ne hfi with hlt | hgt
            · refine ⟨fun j => - g0 j, ?_, ?_, i, ?_⟩
              · intro j hj; simp [hsupp j hj]
              · simp only [neg_smul, Finset.sum_neg_distrib, hg0, neg_zero]
              · simp [g0, hiS, hlt]
            · exact ⟨g0, hsupp, hg0, i, by simp [g0, hiS, hgt]⟩
          obtain ⟨g, hgsupp, hgsum, j1, hj1⟩ := hg
          set T := Finset.univ.filter (fun j => 0 < g j) with hT
          have hTne : T.Nonempty := ⟨j1, by simp [hT, hj1]⟩
          obtain ⟨j0, hj0T, hj0min⟩ := Finset.exists_min_image T (fun j => w j / g j) hTne
          have hgj0 : 0 < g j0 := by simpa [hT] using hj0T
          set t := w j0 / g j0 with ht
          have hw0 : ∀ j, 0 ≤ w j := hw.1
          have ht0 : 0 ≤ t := div_nonneg (hw0 j0) hgj0.le
          let w' : Fin n → ℝ := fun j => w j - t * g j
          have hw'feas : p.Feasible w' := by
            refine ⟨?_, ?_⟩
            · intro j
              show 0 ≤ w j - t * g j
              by_cases hgj : 0 < g j
              · have := hj0min j (by simp [hT, hgj])
                have : t * g j ≤ w j := by
                  rw [← le_div_iff₀ hgj]; exact this
                linarith
              · push Not at hgj
                have : t * g j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hgj
                linarith [hw0 j]
            · funext a
              have hga : ∑ j, g j * p.col j a = 0 := by
                have := congrFun hgsum a
                simpa [Finset.sum_apply] using this
              have hwa := congrFun hw.2 a
              unfold Problem.combine at hwa ⊢
              simp only [w', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hga, mul_zero, sub_zero]
              exact hwa
          have hlt : (Finset.univ.filter (fun j => 0 < w' j)).card < S.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨j0, ?_, ?_⟩
              · have : w j0 ≠ 0 := fun h => by linarith [hgsupp j0 h]
                have : 0 < w j0 := lt_of_le_of_ne (hw0 j0) (Ne.symm this)
                simp [hS, this]
              · have : w' j0 = 0 := by
                  show w j0 - t * g j0 = 0
                  rw [ht, div_mul_cancel₀ _ hgj0.ne']; ring
                simp [this]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hwjpos : 0 < w j := by
                by_contra hwj
                have hwj0 : w j = 0 := le_antisymm (not_lt.mp hwj) (hw0 j)
                have : w' j = 0 := by
                  show w j - t * g j = 0
                  rw [hgsupp j hwj0, hwj0]; ring
                linarith
              simp [hS, hwjpos]
          have := hmin w' hw'feas
          omega
        have hcard : S.card ≤ m := by
          have := hind.fintype_card_le_finrank
          simpa using this
        refine ⟨w, hw, hcard, ?_⟩
        have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => 0 < w j)
        have heq : Finset.univ.filter (fun j => ¬ 0 < w j) = Finset.univ.filter (fun j => w j = 0) := by
          apply Finset.filter_congr
          intro j _
          constructor
          · intro h; exact le_antisymm (not_lt.mp h) (hw.1 j)
          · intro h; simp [h]
        rw [heq, Finset.card_univ, Fintype.card_fin] at hsplit
        rw [← hS] at hsplit
        omega
