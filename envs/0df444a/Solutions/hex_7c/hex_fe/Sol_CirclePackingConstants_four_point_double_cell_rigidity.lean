-- Prove2me | solution 1 for CirclePackingConstants.four_point_double_cell_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:21:18.533575+00:00
-- url     : https://prove2.me/submissions/445c8a90-26c5-49c6-9e16-58a750371fd6

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingDoubleCell

private theorem gap_of_bound {a b : ℤ} {w g : ℤ} (ha : 0 ≤ a) (hb : |b| ≤ w)
    (hg : g^2+(w+1)^2 ≤ (1536:ℤ)^2)
    (h : (1536:ℤ)^2 < (|a|+1)^2+(|b|+1)^2) : g ≤ a := by
  rw [abs_of_nonneg ha] at h
  by_contra! small
  have h₁ : (a+1)^2 ≤ g^2 := pow_le_pow_left₀ (by omega) (by omega) 2
  have h₂ : (|b|+1)^2 ≤ (w+1)^2 := pow_le_pow_left₀ (by positivity) (by omega) 2
  omega

private theorem vertical {a b : ℤ} (ha : 0≤a ∧ a≤1280) (hb : 0≤b ∧ b≤1280)
    (h : 1267≤|a-b|) :
    (a≤13 ∧ 1267≤b) ∨ (1267≤a ∧ b≤13) := by
  rcases le_total a b with u | u
  · rw [abs_of_nonpos (by omega)] at h
    exact Or.inl ⟨by omega,by omega⟩
  · rw [abs_of_nonneg (by omega)] at h
    exact Or.inr ⟨by omega,by omega⟩

end CirclePackingDoubleCell

open CirclePackingDoubleCell in
theorem solution (x y : Fin 4 → ℤ) (hx : ∀ i, 0≤x i ∧ x i≤2560)
    (hy : ∀ i, 0≤y i ∧ y i≤1280) (ordered : Monotone x)
    (far : ∀ i j, i<j → (1536:ℤ)^2 < (|x j-x i|+1)^2+(|y j-y i|+1)^2) :
    (∀ i, 847*(i.val:ℤ)≤x i ∧ x i≤847*(i.val:ℤ)+19) ∧
    ((y 0≤13 ∧ 1267≤y 1 ∧ y 2≤13 ∧ 1267≤y 3) ∨
     (1267≤y 0 ∧ y 1≤13 ∧ 1267≤y 2 ∧ y 3≤13)) := by
  have dx (i j : Fin 4) (hij : i<j) : 847≤x j-x i := by
    have u := hy i
    have v := hy j
    exact gap_of_bound (w:=1280) (by exact sub_nonneg.mpr (ordered hij.le))
      (abs_le.mpr ⟨by omega,by omega⟩) (by decide) (far i j hij)
  have d₁ := dx 0 1 (by decide)
  have d₂ := dx 1 2 (by decide)
  have d₃ := dx 2 3 (by decide)
  have left := (hx 0).1
  have right := (hx 3).2
  have dy (i j : Fin 4) (hij : i<j) (upper : x j-x i≤866) :
      (y i≤13 ∧ 1267≤y j) ∨ (1267≤y i ∧ y j≤13) := by
    have xpos := sub_nonneg.mpr (ordered hij.le)
    have horizontal : |x j-x i|≤866 := by simpa [abs_of_nonneg xpos] using upper
    have sep : (1536:ℤ)^2 < (|(|y i-y j|:ℤ)|+1)^2+(|x j-x i|+1)^2 := by
      simpa only [abs_abs,abs_sub_comm (y i) (y j),add_comm] using far i j hij
    apply vertical (hy i) (hy j)
    exact gap_of_bound (a:=|y i-y j|) (w:=866) (abs_nonneg _) horizontal (by decide) sep
  have v₁ := dy 0 1 (by decide) (by omega)
  have v₂ := dy 1 2 (by decide) (by omega)
  have v₃ := dy 2 3 (by decide) (by omega)
  constructor
  · intro i
    fin_cases i
    · change 0 ≤ x 0 ∧ x 0 ≤ 19
      omega
    · change 847 ≤ x 1 ∧ x 1 ≤ 866
      omega
    · change 1694 ≤ x 2 ∧ x 2 ≤ 1713
      omega
    · change 2541 ≤ x 3 ∧ x 3 ≤ 2560
      omega
  · rcases v₁ with h|h <;> rcases v₂ with k|k <;> rcases v₃ with l|l <;> omega
