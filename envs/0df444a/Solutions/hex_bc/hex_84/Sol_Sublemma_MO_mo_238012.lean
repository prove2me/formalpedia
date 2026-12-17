-- Prove2me | solution 1 for Sublemma.MO.mo_238012
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:59.611486+00:00
-- url     : https://prove2.me/submissions/09a8486f-5ec1-4716-982e-75cda6283ca2

import Mathlib

set_option autoImplicit false

-- Problem: sums of three distinct matrices of determinant one (MathOverflow 238012)
-- Credit: @yhay81
-- SL(2, F_2) has exactly six elements; listing them reduces both directions to a finite check.

namespace OMA.P238012

abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- The six elements of `SL(2, F_2)`. -/
def L : Fin 6 → M2 :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1], !![1, 0; 1, 1], !![0, 1; 1, 1],
    !![1, 1; 1, 0]]

theorem ext2 (X Y : M2) (h00 : X 0 0 = Y 0 0) (h01 : X 0 1 = Y 0 1) (h10 : X 1 0 = Y 1 0)
    (h11 : X 1 1 = Y 1 1) : X = Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem memL_aux : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
    ∃ i : Fin 6, a = L i 0 0 ∧ b = L i 0 1 ∧ c = L i 1 0 ∧ d = L i 1 1 := by
  decide

theorem memL (B : M2) (hB : B.det = 1) : ∃ i, B = L i := by
  rw [Matrix.det_fin_two] at hB
  obtain ⟨i, h1, h2, h3, h4⟩ := memL_aux _ _ _ _ hB
  exact ⟨i, ext2 _ _ h1 h2 h3 h4⟩

theorem L_inj_aux : ∀ i j : Fin 6, L i 0 0 = L j 0 0 → L i 0 1 = L j 0 1 →
    L i 1 0 = L j 1 0 → L i 1 1 = L j 1 1 → i = j := by
  decide

theorem L_inj (i j : Fin 6) (h : L i = L j) : i = j := by
  exact L_inj_aux i j (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h])

theorem L_det (i : Fin 6) : (L i).det = 1 := by
  rw [Matrix.det_fin_two]
  revert i
  decide

theorem fwd_aux : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    (L i 0 0 + L j 0 0 + L k 0 0) * (L i 1 1 + L j 1 1 + L k 1 1) -
      (L i 0 1 + L j 0 1 + L k 0 1) * (L i 1 0 + L j 1 0 + L k 1 0) = 0 := by
  decide

theorem bwd_aux : ∀ a b c d : ZMod 2, a * d - b * c = 0 →
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      a = L i 0 0 + L j 0 0 + L k 0 0 ∧ b = L i 0 1 + L j 0 1 + L k 0 1 ∧
      c = L i 1 0 + L j 1 0 + L k 1 0 ∧ d = L i 1 1 + L j 1 1 + L k 1 1 := by
  decide

theorem key : ∀ A : M2,
    (∃ B C D : M2, B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := by
  intro A
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, rfl⟩
    obtain ⟨i, rfl⟩ := memL B hB
    obtain ⟨j, rfl⟩ := memL C hC
    obtain ⟨k, rfl⟩ := memL D hD
    rw [Matrix.det_fin_two]
    simpa only [Matrix.add_apply] using
      fwd_aux i j k (fun h => hBC (h ▸ rfl)) (fun h => hBD (h ▸ rfl)) (fun h => hCD (h ▸ rfl))
  · intro hA
    rw [Matrix.det_fin_two] at hA
    obtain ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩ := bwd_aux _ _ _ _ hA
    refine ⟨L i, L j, L k, L_det i, L_det j, L_det k, fun h => hij (L_inj _ _ h),
      fun h => hik (L_inj _ _ h), fun h => hjk (L_inj _ _ h), ext2 _ _ ?_ ?_ ?_ ?_⟩ <;>
      simpa only [Matrix.add_apply]

end OMA.P238012

theorem solution : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
    (∃ B C D : Matrix (Fin 2) (Fin 2) (ZMod 2), B.det = 1 ∧ C.det = 1 ∧ D.det = 1 ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D) ↔ A.det = 0 := OMA.P238012.key
