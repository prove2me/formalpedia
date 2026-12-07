-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_norm_error_of_projected
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T18:03:13.228607+00:00
-- url     : https://prove2.me/submissions/24f257a5-dd1d-4097-8ce6-c1045a455bde

import Mathlib
open scoped InnerProductSpace
set_option autoImplicit false

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (actual target projected : E) (hn : ‖actual‖ = ‖target‖)
    (hp : ⟪target, actual - projected⟫_ℂ = 0) :
    ‖actual - target‖^2 ≤ 2*‖target‖*‖projected - target‖ := by
  have he : ⟪target, actual⟫_ℂ = ⟪target, projected⟫_ℂ := by
    exact sub_eq_zero.mp (by simpa only [inner_sub_right] using hp)
  have hc : (⟪target, target-projected⟫_ℂ).re ≤ ‖target‖ * ‖target-projected‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [norm_sub_rev target projected] at hc
  have hs : (⟪target, target⟫_ℂ).re = ‖target‖^2 :=
    @inner_self_eq_norm_sq ℂ _ _ _ _ target
  rw [inner_sub_right,Complex.sub_re,hs] at hc
  rw [norm_sub_rev actual target, @norm_sub_sq ℂ, hn, he]
  change ‖target‖^2 - 2*(⟪target, projected⟫_ℂ).re + ‖target‖^2 ≤ _
  linarith
