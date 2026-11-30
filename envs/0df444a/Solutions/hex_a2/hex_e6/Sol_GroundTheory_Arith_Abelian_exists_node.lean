-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_node
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:44:13.40613+00:00
-- url     : https://prove2.me/submissions/add83fa6-77a9-4478-8fec-a53e1c30be8f

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {F : Type*} [Field F] (V : WeierstrassCurve F)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : V.Δ = 0) (hc : V.c₄ ≠ 0) :
    ∃ x y : F, V.toAffine.Equation x y ∧
      V.a₁ * y - (3 * x ^ 2 + 2 * V.a₂ * x + V.a₄) = 0 ∧ 2 * y + V.a₁ * x + V.a₃ = 0 := by
  by_cases h2 : (2 : F) = 0
  · have ha : V.a₁ ≠ 0 := by
      intro h0
      apply hc
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, h0]
      linear_combination (8 * V.a₂ ^ 2 - 24 * V.a₄) * h2
    set x₀ := V.a₃ / V.a₁ with hx₀
    set y₀ := (x₀ ^ 2 + V.a₄) / V.a₁ with hy₀
    refine ⟨x₀, y₀, ?_, ?_, ?_⟩
    · rw [Affine.equation_iff']
      have key : V.a₁ ^ 6 * (y₀ ^ 2 + V.a₁ * x₀ * y₀ + V.a₃ * y₀ -
          (x₀ ^ 3 + V.a₂ * x₀ ^ 2 + V.a₄ * x₀ + V.a₆)) = V.Δ + 2 * (6 * V.a₁ ^ 4 * V.a₂ * V.a₆ -
          4 * V.a₁ ^ 3 * V.a₂ * V.a₃ * V.a₄ - 18 * V.a₁ ^ 3 * V.a₃ * V.a₆ +
          4 * V.a₁ ^ 2 * V.a₂ ^ 2 * V.a₃ ^ 2 + 24 * V.a₁ ^ 2 * V.a₂ ^ 2 * V.a₆ -
          4 * V.a₁ ^ 2 * V.a₂ * V.a₄ ^ 2 + 16 * V.a₁ ^ 2 * V.a₃ ^ 2 * V.a₄ -
          36 * V.a₁ ^ 2 * V.a₄ * V.a₆ - 8 * V.a₁ * V.a₂ ^ 2 * V.a₃ * V.a₄ -
          18 * V.a₁ * V.a₂ * V.a₃ ^ 3 - 72 * V.a₁ * V.a₂ * V.a₃ * V.a₆ +
          48 * V.a₁ * V.a₃ * V.a₄ ^ 2 + 8 * V.a₂ ^ 3 * V.a₃ ^ 2 + 32 * V.a₂ ^ 3 * V.a₆ -
          8 * V.a₂ ^ 2 * V.a₄ ^ 2 - 36 * V.a₂ * V.a₃ ^ 2 * V.a₄ - 144 * V.a₂ * V.a₄ * V.a₆ +
          14 * V.a₃ ^ 4 + 108 * V.a₃ ^ 2 * V.a₆ + 32 * V.a₄ ^ 3 + 216 * V.a₆ ^ 2) := by
        rw [hy₀, hx₀]
        simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        field_simp
        ring
      rw [hΔ, h2, zero_mul, add_zero] at key
      exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 6 ha)
    · rw [hy₀]; field_simp; linear_combination (-(x₀ ^ 2) - V.a₂ * x₀) * h2
    · rw [hx₀]; field_simp; linear_combination (y₀ + V.a₃) * h2
  · set x₀ := (18 * V.b₆ - V.b₂ * V.b₄) / V.c₄ with hx₀
    have hD : V.b₂ ^ 2 * (V.b₂ * V.b₆ - V.b₄ ^ 2) + 32 * V.b₄ ^ 3 + 108 * V.b₆ ^ 2 -
        36 * V.b₂ * V.b₄ * V.b₆ = 0 := by
      have := V.b_relation
      rw [WeierstrassCurve.Δ] at hΔ
      linear_combination -4 * hΔ - V.b₂ ^ 2 * this
    have hc4 : V.c₄ = V.b₂ ^ 2 - 24 * V.b₄ := rfl
    have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have hf : 4 * x₀ ^ 3 + V.b₂ * x₀ ^ 2 + 2 * V.b₄ * x₀ + V.b₆ = 0 := by
      have key : V.c₄ ^ 3 * (4 * x₀ ^ 3 + V.b₂ * x₀ ^ 2 + 2 * V.b₄ * x₀ + V.b₆) =
          (V.b₂ ^ 3 - 36 * V.b₂ * V.b₄ + 216 * V.b₆) * (V.b₂ ^ 2 * (V.b₂ * V.b₆ - V.b₄ ^ 2) +
            32 * V.b₄ ^ 3 + 108 * V.b₆ ^ 2 - 36 * V.b₂ * V.b₄ * V.b₆) := by
        rw [hx₀]; field_simp; rw [hc4]; ring
      rw [hD, mul_zero] at key
      exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 3 hc)
    have hf' : 12 * x₀ ^ 2 + 2 * V.b₂ * x₀ + 2 * V.b₄ = 0 := by
      have key : V.c₄ ^ 2 * (12 * x₀ ^ 2 + 2 * V.b₂ * x₀ + 2 * V.b₄) =
          36 * (V.b₂ ^ 2 * (V.b₂ * V.b₆ - V.b₄ ^ 2) + 32 * V.b₄ ^ 3 + 108 * V.b₆ ^ 2 -
            36 * V.b₂ * V.b₄ * V.b₆) := by
        rw [hx₀]; field_simp; rw [hc4]; ring
      rw [hD, mul_zero] at key
      exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 hc)
    refine ⟨x₀, -(V.a₁ * x₀ + V.a₃) / 2, ?_, ?_, ?_⟩
    · rw [Affine.equation_iff']
      have : (-(V.a₁ * x₀ + V.a₃) / 2) ^ 2 + V.a₁ * x₀ * (-(V.a₁ * x₀ + V.a₃) / 2) +
          V.a₃ * (-(V.a₁ * x₀ + V.a₃) / 2) - (x₀ ^ 3 + V.a₂ * x₀ ^ 2 + V.a₄ * x₀ + V.a₆) =
          -(4 * x₀ ^ 3 + V.b₂ * x₀ ^ 2 + 2 * V.b₄ * x₀ + V.b₆) / 4 := by
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        field_simp; ring
      rw [this, hf]; simp
    · have : V.a₁ * (-(V.a₁ * x₀ + V.a₃) / 2) - (3 * x₀ ^ 2 + 2 * V.a₂ * x₀ + V.a₄) =
          -(12 * x₀ ^ 2 + 2 * V.b₂ * x₀ + 2 * V.b₄) / 4 := by
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        field_simp; ring
      rw [this, hf']; simp
    · field_simp; ring
end GroundTheory.Arith.Abelian
