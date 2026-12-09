-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_mul_degreeLT_four_le
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:40.939326+00:00
-- url     : https://prove2.me/submissions/89e756f4-c33a-40ab-a1c4-1f1c54f1da3c

import Mathlib
import Theorems.hex_59.hex_38.Thm_DiazModulus_two_by_three_configuration_of_pencil_kernel

open Polynomial

namespace DiazModulus

theorem two_by_three_configuration_of_mul_degreeLT_four_le_aux_mem {k : Type*} [Field k] {z : k[X]} {j : ℕ}
    (hz : z ∈ degreeLT k j) : X * z ∈ degreeLT k (j + 1) := by
  rw [mem_degreeLT] at hz ⊢
  by_cases h0 : z = 0
  · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  rw [degree_mul, degree_X]
  rw [degree_eq_natDegree h0] at hz ⊢
  have : z.natDegree < j := by exact_mod_cast hz
  exact_mod_cast (by omega : 1 + z.natDegree < j + 1)

theorem two_by_three_configuration_of_mul_degreeLT_four_le_aux_li {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) :
    LinearIndependent k ![w, w * X] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h : w * (C s + C t * X) = 0 := by
    rw [← hst, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]; ring
  have h2 : C s + C t * X = 0 := (mul_eq_zero.mp h).resolve_left hw
  have e0 := congrArg (fun p => coeff p 0) h2
  have e1 := congrArg (fun p => coeff p 1) h2
  simp at e0 e1
  exact ⟨e0, e1⟩

/-- Step 5, first case: `w·P₃ ⊆ F` is a configuration (`X = span(1, T)`, `Z = w·P₂`). -/
theorem two_by_three_configuration_of_mul_degreeLT_four_le {k : Type*} [Field k] (F : Submodule k k[X]) (w : k[X]) (hw : w ≠ 0)
    (h : ∀ z ∈ degreeLT k 4, w * z ∈ F) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  refine two_by_three_configuration_of_pencil_kernel F w (w * X) (two_by_three_configuration_of_mul_degreeLT_four_le_aux_li w hw) (degreeLT k 3) ?_ ?_
  · rw [(degreeLTEquiv k 3).finrank_eq]; simp
  · intro z hz
    refine ⟨h z ?_, ?_⟩
    · exact degreeLT_mono (by norm_num) hz
    · rw [mul_assoc]; exact h _ (two_by_three_configuration_of_mul_degreeLT_four_le_aux_mem hz)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (F : Submodule k k[X]) (w : k[X]) (hw : w ≠ 0)
    (h : ∀ z ∈ degreeLT k 4, w * z ∈ F) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_mul_degreeLT_four_le F w hw h
