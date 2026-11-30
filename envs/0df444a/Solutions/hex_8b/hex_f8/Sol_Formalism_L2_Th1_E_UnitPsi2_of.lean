-- Prove2me | solution 1 for Formalism.L2.Th1.E.UnitPsi2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:24.471737+00:00
-- url     : https://prove2.me/submissions/a7fd7a3d-0eab-4d0c-8811-228b48b6367f

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Theorems.hex_34.hex_5f.Thm_P2M_Formalism_L2_Th1_E_unitAtAlt_s_mul__84059f36f3d6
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
theorem _root_.solution (hN : NonsingNorm) : UnitPsi2 := by
  intro K _ _ _ W hW P hP hPP hx hy h2x
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hW' := hW
    obtain ⟨h1, h2, h3, h4, h6, hΔ⟩ := hW'
    have hxi : ‖x‖ ≤ 1 := hx
    have hyi : ‖y‖ ≤ 1 := hy
    have hyne : y ≠ W.toAffine.negY x y := by
      intro hyeq
      apply hPP
      first
      | exact add_self_of_Y_eq hyeq
      | exact add_of_Y_eq rfl hyeq
    have hpsi_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      apply hyne
      simp only [negY]
      linear_combination h0
    rw [add_self_of_Y_ne hyne] at h2x
    have e2 : ‖W.toAffine.addX x x (W.toAffine.slope x x y y)‖ ≤ 1 := h2x
    have hL : W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      rw [slope_of_Y_ne rfl hyne]
      have hd : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
        simp only [negY]
        ring
      rw [hd]
      first
      | exact div_mul_cancel₀ _ hpsi_ne
      | field_simp
    obtain ⟨L, hLdef⟩ : ∃ L, L = W.toAffine.slope x x y y := ⟨_, rfl⟩
    rw [← hLdef] at hL e2
    have hLi : ‖L‖ ≤ 1 := i_of_quadratic (b := W.a₁) (c := W.toAffine.addX x x L + W.a₂ + x + x) h1
      (i_add (i_add (i_add e2 h2) hxi) hxi) (by simp only [addX]; ring)
    change ‖2 * y + W.a₁ * x + W.a₃‖ = 1
    by_contra hne
    have hpsi_lt : ‖2 * y + W.a₁ * x + W.a₃‖ < 1 := lt_of_le_of_ne (by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow))) hne
    have hk : ‖3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y‖ = 1 := by
      rcases hN K W hW x y hxi hyi h.1 with h' | h'
      · exact absurd h' hne
      · exact h'
    have hlt : ‖L * (2 * y + W.a₁ * x + W.a₃)‖ < 1 := s_mul' hLi hpsi_lt
    rw [hL, hk] at hlt
    exact lt_irrefl _ hlt
end Formalism.L2.Th1.E
