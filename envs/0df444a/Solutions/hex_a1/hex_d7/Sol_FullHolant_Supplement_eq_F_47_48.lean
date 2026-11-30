-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_47_48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:50.53821+00:00
-- url     : https://prove2.me/submissions/9eba3e55-a479-4575-b32f-84d217708500

import Mathlib
import Definitions.hex_71.hex_d5.Def_FullHolant_KMatrix

set_option autoImplicit false

open FullHolant

open FullHolant

theorem solution (A B c : ℂ) (hA : A ≠ 0) (hc : c ≠ 0) :
    ((∃ v : Fin 3 → Bool → ℂ, ∀ y : Fin 3 → Bool,
        (if y 0 = y 1 ∧ y 1 = y 2 then A * B + c ^ 2 else 2 * c ^ 2) = ∏ k, v k (y k)) →
      A * B = c ^ 2) ∧
    (∀ s : ℂ, s ^ 8 = c / A → A * B = c ^ 2 → A * s ^ 8 = c ∧ B * (s ^ 8)⁻¹ = c) ∧
    (∀ s : ℂ, s ≠ 0 →
      (Matrix.diagonal fun b : Bool => if b then s⁻¹ else s).transpose * matX *
        (Matrix.diagonal fun b : Bool => if b then s⁻¹ else s) = matX) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 := hv ![false, false, false]
    have h2 := hv ![false, true, true]
    have h3 := hv ![false, false, true]
    have h4 := hv ![false, true, false]
    simp [Fin.prod_univ_three] at h1 h2 h3 h4
    -- minor through the complementary string 000
    have key : (A * B + c ^ 2) * (2 * c ^ 2) = (2 * c ^ 2) * (2 * c ^ 2) := by
      linear_combination (2 * c ^ 2) * h1 + (v 0 false * v 1 false * v 2 false) * h2 -
        (v 0 false * v 1 true * v 2 false) * h3 - (2 * c ^ 2) * h4
    have h2c : (2 * c ^ 2) ≠ 0 := by
      have := pow_ne_zero 2 hc; exact mul_ne_zero two_ne_zero this
    have := mul_right_cancel₀ h2c key
    linear_combination this
  · intro s hs hAB
    rw [hs]
    constructor
    · field_simp
    · rw [inv_div]
      field_simp
      linear_combination hAB
  · intro s hs
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, matX, hs]

