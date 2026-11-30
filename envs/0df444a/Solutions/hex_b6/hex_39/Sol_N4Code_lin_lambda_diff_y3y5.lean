-- Prove2me | solution 1 for N4Code.lin_lambda_diff_y3y5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:13.332536+00:00
-- url     : https://prove2.me/submissions/21fc48df-3968-44bd-95e3-8f377e35d923

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_54.hex_32.Thm_N4Code_lin_y_mem
import Theorems.hex_2e.hex_25.Thm_N4Code_linY1_Y2_disjoint
import Theorems.hex_2f.hex_54.Thm_N4Code_linY2_Y3_disjoint
import Theorems.hex_c4.hex_d1.Thm_N4Code_linY1_Y4_disjoint
import Theorems.hex_90.hex_68.Thm_N4Code_linY3_Y4_disjoint
import Theorems.hex_63.hex_68.Thm_N4Code_linY1_Y5_disjoint
import Theorems.hex_45.hex_2d.Thm_N4Code_linY3_Y5_disjoint
import Theorems.hex_6a.hex_f9.Thm_N4Code_lin_y_rel_1
import Theorems.hex_c3.hex_f2.Thm_N4Code_lin_y_rel_2
import Theorems.hex_e5.hex_30.Thm_N4Code_lin_y_rel_3
import Theorems.hex_7d.hex_e7.Thm_N4Code_lin_y_rel_4
import Theorems.hex_b9.hex_8e.Thm_N4Code_lin_y_rel_5
import Theorems.hex_6d.hex_f5.Thm_N4Code_linG1_involutive

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) (ε : ℝ) :
    lambda C' ε - lambda C ε =
      (1 / 4 : ℝ) *
        ((∑ y ∈ Finset.univ.filter (linY3 C t),
            (weight n ε (dCode C y - 1) - weight n ε (dCode C y))) +
         (∑ y ∈ Finset.univ.filter (linY5 C t),
            (weight n ε (dCode C y + 1) - weight n ε (dCode C y)))) := by
  unfold lambda
  rw [← mul_sub]
  congr 1
  have hg : (∑ y : Word n, weight n ε (dCode C' y)) =
      ∑ y : Word n, weight n ε (dCode C' (linG1 C t y)) := by
    refine Finset.sum_bij (fun y _ => linG1Equiv C t y) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact (linG1Equiv C t).injective hab
    · intro b _
      refine ⟨linG1Equiv C t b, Finset.mem_univ _, ?_⟩
      change linG1 C t (linG1 C t b) = b
      exact linG1_involutive C t b
    · intro y _
      have hg1 : linG1 C t (linG1Equiv C t y) = y := by
        change linG1 C t (linG1 C t y) = y
        exact linG1_involutive C t y
      rw [hg1]
  change (∑ y : Word n, weight n ε (dCode C' y)) - ∑ y : Word n, weight n ε (dCode C y) =
      (∑ y ∈ Finset.univ.filter (linY3 C t),
          (weight n ε (dCode C y - 1) - weight n ε (dCode C y))) +
      (∑ y ∈ Finset.univ.filter (linY5 C t),
          (weight n ε (dCode C y + 1) - weight n ε (dCode C y)))
  rw [hg, ← Finset.sum_sub_distrib]
  have hf : ∀ y : Word n,
      weight n ε (dCode C' (linG1 C t y)) - weight n ε (dCode C y) =
        (if linY3 C t y then weight n ε (dCode C y - 1) - weight n ε (dCode C y) else 0) +
        (if linY5 C t y then weight n ε (dCode C y + 1) - weight n ε (dCode C y) else 0) := by
    intro y
    by_cases h3 : linY3 C t y
    · have h5 : ¬ linY5 C t y := fun hy => linY3_Y5_disjoint C t y ⟨h3, hy⟩
      have hd : dCode C' (linG1 C t y) = dCode C y - 1 := by
        have h := (lin_y_rel_3 C C' t hcol hcol' hsame h3).2
        have h3g : gY3 (linO C) (linP C) t y := h3
        simp [linG1, gG1, h3g]
        omega
      simp [h3, h5, hd]
    · by_cases h5 : linY5 C t y
      · have h1 : ¬ linY1 C t y := fun hy => linY1_Y5_disjoint C t y ⟨hy, h5⟩
        have h1g : ¬ gY1 (linO C) (linP C) t y := h1
        have h3g : ¬ gY3 (linO C) (linP C) t y := h3
        have hg1 : linG1 C t y = flipBit t y := by
          simp [linG1, gG1, h1g, h3g]
        have hd : dCode C' (linG1 C t y) = dCode C y + 1 := by
          rw [hg1]
          exact (lin_y_rel_5 C C' t hcol hcol' hsame h5).1.symm
        simp [h3, h5, hd]
      · have h0 : weight n ε (dCode C' (linG1 C t y)) - weight n ε (dCode C y) = 0 := by
          have hy : linY1 C t y ∨ linY2 C t y ∨ linY4 C t y := by
            rcases lin_y_mem C t y with hy | hy | hy | hy | hy
            · exact Or.inl hy
            · exact Or.inr (Or.inl hy)
            · exfalso; exact h3 hy
            · exact Or.inr (Or.inr hy)
            · exfalso; exact h5 hy
          rcases hy with hy | hy | hy
          · have h := lin_y_rel_1 C C' t hcol hcol' hsame hy
            have hd : dCode C' (linG1 C t y) = dCode C y := by
              have hyg : gY1 (linO C) (linP C) t y := hy
              simp [linG1, gG1, hyg, h.1]
            rw [hd]
            ring
          · have h1 : ¬ linY1 C t y := fun hy1 => linY1_Y2_disjoint C t y ⟨hy1, hy⟩
            have h3' : ¬ linY3 C t y := fun hy3 => linY2_Y3_disjoint C t y ⟨hy, hy3⟩
            have h1g : ¬ gY1 (linO C) (linP C) t y := h1
            have h3g : ¬ gY3 (linO C) (linP C) t y := h3'
            have hg1 : linG1 C t y = flipBit t y := by
              simp [linG1, gG1, h1g, h3g]
            have hd : dCode C' (linG1 C t y) = dCode C y := by
              rw [hg1]
              exact (lin_y_rel_2 C C' t hcol hcol' hsame hy).1.symm
            rw [hd]
            ring
          · have h1 : ¬ linY1 C t y := fun hy1 => linY1_Y4_disjoint C t y ⟨hy1, hy⟩
            have h3' : ¬ linY3 C t y := fun hy3 => linY3_Y4_disjoint C t y ⟨hy3, hy⟩
            have h1g : ¬ gY1 (linO C) (linP C) t y := h1
            have h3g : ¬ gY3 (linO C) (linP C) t y := h3'
            have hg1 : linG1 C t y = flipBit t y := by
              simp [linG1, gG1, h1g, h3g]
            have hd : dCode C' (linG1 C t y) = dCode C y := by
              rw [hg1]
              exact (lin_y_rel_4 C C' t hcol hcol' hsame hy).2.1.symm
            rw [hd]
            ring
        simp [h3, h5, h0]
  have hsum : (∑ y : Word n,
      (weight n ε (dCode C' (linG1 C t y)) - weight n ε (dCode C y))) =
      ∑ y : Word n,
        ((if linY3 C t y then weight n ε (dCode C y - 1) - weight n ε (dCode C y) else 0) +
         (if linY5 C t y then weight n ε (dCode C y + 1) - weight n ε (dCode C y) else 0)) := by
    congr 1
    funext y
    exact hf y
  rw [hsum]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_filter]
  rw [Finset.sum_filter]
end N4Code
