-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:31.524508+00:00
-- url     : https://prove2.me/submissions/8a0535b4-cc8d-4e97-ad9f-41c7bd34629d

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa

open NetworkEquilibriumCLS.LinearNash.FGHS25

theorem MSAux_prod_le (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : a * b ≤ 1 := by
  have h := mul_le_one₀ ha (abs_nonneg b) hb
  rw [← abs_mul] at h
  exact (le_abs_self _).trans h

theorem solution (ℓ Γ : ℝ) (hℓ : 0 < ℓ) (hΓ : 0 < Γ) (p g : Fin 2 → ℝ) (A : Fin 5 → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hg : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1)
    (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hd : ℓ / 2 + 3 / Γ ≤ dInf x p) :
    mesa ℓ Γ p A g x ≤ 0 := by
  have h3 : Γ * (3 / Γ) = 3 := by field_simp
  have hu : |x 0 - p 0| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hp 0, hx 0]
  have hv : |x 1 - p 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hp 1, hx 1]
  have hg0 : |g 0| ≤ 1 := abs_le.mpr (hg 0)
  have hg1 : |g 1| ≤ 1 := abs_le.mpr (hg 1)
  have a1 := MSAux_prod_le _ _ hu hg0
  have a2 := MSAux_prod_le _ _ hv hg1
  have a1' := MSAux_prod_le (-(x 0 - p 0)) (g 0) (by rw [abs_neg]; exact hu) hg0
  have a2' := MSAux_prod_le (-(x 1 - p 1)) (g 1) (by rw [abs_neg]; exact hv) hg1
  have hA1 := hA 1
  have hA2 := hA 2
  have hA3 := hA 3
  have hA4 := hA 4
  unfold dInf at hd
  unfold mesa
  rcases le_max_iff.mp hd with h | h
  · rcases le_abs'.mp h with h' | h'
    · refine (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))).trans ?_
      unfold mPl
      nlinarith [mul_le_mul_of_nonneg_left (show 3 / Γ ≤ -(x 0 - p 0) - ℓ / 2 by linarith) hΓ.le]
    · refine min_le_of_right_le (min_le_left _ _) |>.trans ?_
      unfold mPr
      nlinarith [mul_le_mul_of_nonneg_left (show 3 / Γ ≤ (x 0 - p 0) - ℓ / 2 by linarith) hΓ.le]
  · rcases le_abs'.mp h with h' | h'
    · refine min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))) |>.trans ?_
      unfold mPb
      nlinarith [mul_le_mul_of_nonneg_left (show 3 / Γ ≤ -(x 1 - p 1) - ℓ / 2 by linarith) hΓ.le]
    · refine min_le_of_right_le (min_le_of_right_le (min_le_left _ _)) |>.trans ?_
      unfold mPt
      nlinarith [mul_le_mul_of_nonneg_left (show 3 / Γ ≤ (x 1 - p 1) - ℓ / 2 by linarith) hΓ.le]
