-- Prove2me | solution 1 for GlobalTheory.Lin.PsiRel.etaChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:10.543763+00:00
-- url     : https://prove2.me/submissions/7b99325c-c299-497f-a09d-83454eddac6a

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
import Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.PsiRel
namespace GlobalTheory.Lin.PsiRel
theorem _root_.solution (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ c' K R₁ : ℝ, 0 < c' ∧ c' ≤ c / 2 ∧ 1 ≤ K ∧ ∀ δ R : ℝ, 0 < δ → 0 ≤ R → R₁ ≤ R → ∃ a : ℝ, 0 ≤ a ∧
      (a = c ∨ a = d * Real.log (d / δ)) ∧
      Real.exp (-(a * R / 2)) ≤ K * min 1 δ * Real.exp (-(c' * R)) := by
  set d₀ := min 1 (d / Real.exp 1) with hd₀
  have h0 : 0 < d₀ := by positivity
  have h1 : d₀ ≤ 1 := min_le_left _ _
  have h2 : d₀ * Real.exp 1 ≤ d := by
    have : d₀ ≤ d / Real.exp 1 := min_le_right _ _
    rwa [le_div_iff₀ (Real.exp_pos 1)] at this
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have ha : min (c / 2) (d / 4) ≤ c / 2 := min_le_left _ _
  have hb : min (c / 2) (d / 4) ≤ d / 4 := min_le_right _ _
  refine ⟨min (c / 2) (d / 4), 1 / d₀, 4 / d, by positivity, ha, by rwa [le_div_iff₀ h0, one_mul],
    fun δ R hδ hR0 hR => ?_⟩
  rcases le_total d₀ δ with h | h
  · refine ⟨c, hc.le, Or.inl rfl, ?_⟩
    have h3 : 1 ≤ 1 / d₀ * min 1 δ := by
      rw [one_div_mul_eq_div, le_div_iff₀ h0, one_mul]; exact le_min h1 h
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le h3)
    apply Real.exp_le_exp.2
    nlinarith
  · have hl : 1 ≤ Real.log (d / δ) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hδ]; nlinarith
    refine ⟨d * Real.log (d / δ), by positivity, Or.inr rfl, ?_⟩
    have h4 : 4 ≤ d * R := by rw [div_le_iff₀ hd] at hR; linarith
    rw [min_eq_right (h.trans h1)]
    have h5 : Real.exp (-Real.log (d / δ)) ≤ 1 / d₀ * δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, one_div_mul_eq_div]
      gcongr; nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hb hR0
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hl)]
end GlobalTheory.Lin.PsiRel
