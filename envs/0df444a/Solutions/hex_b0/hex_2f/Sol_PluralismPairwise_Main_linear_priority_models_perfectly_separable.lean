-- Prove2me | solution 1 for PluralismPairwise.Main.linear_priority_models_perfectly_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:24.090308+00:00
-- url     : https://prove2.me/submissions/b7e864bf-fb02-451e-a2ca-6d603f9f9989

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

open PluralismPairwise.Main

theorem solution {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X] {Y : X → Type*} [∀ x, Fintype (Y x)] {d : ℕ}
    (psi : (x : X) → Y x → Fin d → ℝ) (w : Fin d → ℝ) :
    PerfectlySeparableModel (linearPriorityModel psi w) ∧
    ∀ (q : Query X Y) (j : Fin d) (F : Rule X Y),
      gap (linearPriorityModel psi w) j F q =
        (1 / (Fintype.card X : ℝ)) * (psi q.x q.y j - psi q.x q.y' j) := by
  have hsum : ∀ (F : Rule X Y) (x : X) (y : Y x) (j : Fin d),
      ∑ x', psi x' (Function.update F x y x') j =
        (∑ x', psi x' (F x') j) - psi x (F x) j + psi x y j := by
    intro F x y j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have : ∑ x' ∈ Finset.univ.erase x, psi x' (Function.update F x y x') j =
        ∑ x' ∈ Finset.univ.erase x, psi x' (F x') j := by
      refine Finset.sum_congr rfl fun x' hx' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx')]
    rw [this]; simp; ring
  have hgap : ∀ (q : Query X Y) (j : Fin d) (F : Rule X Y),
      gap (linearPriorityModel psi w) j F q =
        (1 / (Fintype.card X : ℝ)) * (psi q.x q.y j - psi q.x q.y' j) := by
    intro q j F
    simp only [gap, project, linearPriorityModel, hsum]
    ring
  exact ⟨fun j q => ⟨_, fun F => hgap q j F⟩, hgap⟩
