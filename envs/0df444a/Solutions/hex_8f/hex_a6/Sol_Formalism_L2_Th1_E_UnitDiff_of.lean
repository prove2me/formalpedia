-- Prove2me | solution 1 for Formalism.L2.Th1.E.UnitDiff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:14:56.799149+00:00
-- url     : https://prove2.me/submissions/ed564b03-6838-494b-a225-0d87f0899e5b

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Theorems.hex_e6.hex_3d.Thm_Formalism_L2_Th1_E_unitAtAlt_s_mul
import Theorems.hex_0d.hex_d1.Thm_Formalism_L2_Th1_E_unitAtAlt_i_of_quadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open unitAtAlt WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
namespace Formalism.L2.Th1.E
theorem _root_.solution (hN : NonsingNorm) : UnitDiff := by
  intro K _ _ _ W hW P Q hP hQ hPQ hPmQ hxP hyP hxQ hyQ hxs hxd
  cases P with
  | zero => exact absurd rfl hP
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x₂ y₂ h₂ =>
      have hW' := hW
      obtain ⟨ha1, ha2, ha3, ha4, ha6, hΔ⟩ := hW'
      have hx1 : ‖x₁‖ ≤ 1 := hxP
      have hy1 : ‖y₁‖ ≤ 1 := hyP
      have hx2 : ‖x₂‖ ≤ 1 := hxQ
      have hy2 : ‖y₂‖ ≤ 1 := hyQ
      have e₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ := by
        have h0 := h₁.1
        rw [equation_iff] at h0
        exact h0
      have e₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ := by
        have h0 := h₂.1
        rw [equation_iff] at h0
        exact h0
      have hx12 : x₁ ≠ x₂ := by
        intro hxx
        have hprod : (y₁ - y₂) * (y₁ - W.toAffine.negY x₂ y₂) = 0 := by
          simp only [negY]
          rw [← hxx] at e₂ ⊢
          linear_combination e₁ - e₂
        rcases mul_eq_zero.mp hprod with hyy | hyy
        · have hyy' : y₁ = y₂ := sub_eq_zero.mp hyy
          subst hxx
          subst hyy'
          exact hPmQ (sub_self _)
        · have hy : y₁ = W.toAffine.negY x₂ y₂ := sub_eq_zero.mp hyy
          apply hPQ
          first
          | exact add_of_Y_eq hxx hy
          | (subst hxx; rw [add_eq_zero_iff_eq_neg, neg_some]; subst hy; rfl)
      have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
      rw [add_of_X_ne hx12] at hxs
      have es : ‖W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)‖ ≤ 1 := hxs
      rw [slope_of_X_ne hx12] at es
      rw [sub_eq_add_neg, neg_some, add_of_X_ne hx12] at hxd
      have ed : ‖W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))‖ ≤ 1 := hxd
      rw [slope_of_X_ne hx12] at ed
      obtain ⟨Lp, hLpdef⟩ : ∃ L, L = (y₁ - y₂) / (x₁ - x₂) := ⟨_, rfl⟩
      obtain ⟨Lm, hLmdef⟩ : ∃ L, L = (y₁ - W.toAffine.negY x₂ y₂) / (x₁ - x₂) := ⟨_, rfl⟩
      rw [← hLpdef] at es
      rw [← hLmdef] at ed
      have hLp : Lp * (x₁ - x₂) = y₁ - y₂ := by
        rw [hLpdef]
        exact div_mul_cancel₀ _ hd
      have hLm : Lm * (x₁ - x₂) = y₁ + y₂ + W.a₁ * x₂ + W.a₃ := by
        rw [hLmdef, div_mul_cancel₀ _ hd]
        simp only [negY]
        ring
      have hLpi : ‖Lp‖ ≤ 1 := i_of_quadratic (b := W.a₁) (c := W.toAffine.addX x₁ x₂ Lp + W.a₂ + x₁ + x₂) ha1
        (i_add (i_add (i_add es ha2) hx1) hx2) (by simp only [addX]; ring)
      have hLmi : ‖Lm‖ ≤ 1 := i_of_quadratic (b := W.a₁) (c := W.toAffine.addX x₁ x₂ Lm + W.a₂ + x₁ + x₂) ha1
        (i_add (i_add (i_add ed ha2) hx1) hx2) (by simp only [addX]; ring)
      have hAB : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) =
          (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) := by
        linear_combination e₁ - e₂
      have hprod : Lp * Lm * (x₁ - x₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁ := by
        apply mul_right_cancel₀ hd
        linear_combination (Lm * (x₁ - x₂)) * hLp + (y₁ - y₂) * hLm + hAB
      have hpsi : 2 * y₁ + W.a₁ * x₁ + W.a₃ = (x₁ - x₂) * (Lp + Lm + W.a₁) := by
        linear_combination -hLp - hLm
      have hkap : 3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ = (x₁ - x₂) * (Lp * Lm + 2 * x₁ + x₂ + W.a₂) := by
        linear_combination -hprod
      change ‖x₁ - x₂‖ = 1
      by_contra hne
      have hdlt : ‖x₁ - x₂‖ < 1 := lt_of_le_of_ne (i_sub hx1 hx2) hne
      rcases hN K W hW x₁ y₁ hx1 hy1 h₁.1 with h' | h'
      · rw [hpsi] at h'
        have hlt : ‖(x₁ - x₂) * (Lp + Lm + W.a₁)‖ < 1 := s_mul hdlt (by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow)))
        rw [h'] at hlt
        exact lt_irrefl _ hlt
      · rw [hkap] at h'
        have hlt : ‖(x₁ - x₂) * (Lp * Lm + 2 * x₁ + x₂ + W.a₂)‖ < 1 := s_mul hdlt (by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow)))
        rw [h'] at hlt
        exact lt_irrefl _ hlt
end Formalism.L2.Th1.E
