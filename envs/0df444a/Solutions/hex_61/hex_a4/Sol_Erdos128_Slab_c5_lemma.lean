-- Prove2me | solution 1 for Erdos128.Slab.c5_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:49:31.858768+00:00
-- url     : https://prove2.me/submissions/634c01b7-5169-46f9-85b0-164b3f5527ad

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab
import Theorems.hex_3b.hex_70.Thm_Erdos128_Slab_c5_zero

section
namespace Erdos128.Slab

open Finset

noncomputable section

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
theorem solution (m : Fin 5 → ℝ) (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∑ j, m j = 1) (i₀ : Fin 5) :
    ∃ z : Fin 5 → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ m j) ∧ ∑ j, z j = 1 / 2 ∧
      e5 z ≤ max 0 (1 / 50 - 3 / 20 * (m i₀ + m (i₀ + 2) - 2 / 5)) := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => m j + m (j + 2)) univ_nonempty
  set n : Fin 5 → ℝ := fun k => m (i + k) with hn
  have hsum : ∑ k, n k = 1 := by
    rw [← hm1]; exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun k => rfl)
  rw [sum_five] at hsum
  have e1 : i + 1 + 2 = i + 3 := by rw [add_assoc]; rfl
  have e4 : i + 4 + 2 = i + 1 := by rw [add_assoc]; rfl
  have hP1 := hi (i + 1) (mem_univ _)
  have hP4 := hi (i + 4) (mem_univ _)
  simp only [e1, e4] at hP1 hP4
  obtain ⟨z0, z1, z2, z3, z4, b0, b1, b2, b3, b4, hz, he⟩ :=
    c5_zero (n 0) (n 1) (n 2) (n 3) (n 4) (hm0 _) (hm0 _) (hm0 _) (hm0 _) (hm0 _) hsum
      (by simp only [hn, add_zero]; linarith) (by simp only [hn, add_zero]; linarith)
  set w : Fin 5 → ℝ := ![z0, z1, z2, z3, z4] with hw
  have hwn : ∀ k, 0 ≤ w k ∧ w k ≤ n k := by
    intro k; fin_cases k <;> simpa [hw]
  refine ⟨fun j => w (j - i), fun j => ?_, ?_, ?_⟩
  · have := hwn (j - i)
    simpa [hn, add_sub_cancel] using this
  · rw [show ∑ j, w (j - i) = ∑ k, w k from Fintype.sum_equiv (Equiv.subRight i) _ _
      (fun _ => rfl), sum_five]
    simpa [hw] using hz
  · have hrot : e5 (fun j => w (j - i)) = e5 w := by
      unfold e5
      refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => ?_)
      simp only [Equiv.subRight_apply]
      rw [show j + 1 - i = j - i + 1 by abel]
    rw [hrot]
    have hP0 := hi i₀ (mem_univ _)
    calc e5 w = z0 * z1 + z1 * z2 + z2 * z3 + z3 * z4 + z4 * z0 := by
          simp [e5, sum_five, hw]
      _ ≤ max 0 (1 / 50 - 3 / 20 * (n 0 + n 2 - 2 / 5)) := he
      _ ≤ max 0 (1 / 50 - 3 / 20 * (m i₀ + m (i₀ + 2) - 2 / 5)) := by
          apply max_le_max le_rfl
          simp only [hn, add_zero]
          linarith
