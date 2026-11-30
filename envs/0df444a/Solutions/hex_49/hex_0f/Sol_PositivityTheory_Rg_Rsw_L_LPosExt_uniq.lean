-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LPosExt.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:26.700615+00:00
-- url     : https://prove2.me/submissions/c7237b21-2ebe-4597-8016-bded1e1a0d08

import Definitions.hex_13.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtA
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_a7.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LPosExtB
import Theorems.hex_65.hex_39.Thm_PositivityTheory_Rg_Rsw_L_LPosExt_est
import Theorems.hex_13.hex_85.Thm_PositivityTheory_Rg_Rsw_L_LPosExt_approx
import Theorems.hex_5b.hex_0d.Thm_PositivityTheory_Rg_Rsw_L_LPosExt_zero_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory CompactlySupported
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPosExt
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
variable [BorelSpace X]
namespace PositivityTheory.Rg.Rsw.L.LPosExt
theorem _root_.solution (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, Continuous f ∧ HasCompactSupport f)
    (hmul : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) (hstar : ∀ f ∈ A, star f ∈ A)
    (hsep : ∀ x y, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (hbump : ∀ C, IsCompact C → ∃ f ∈ A, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) ∧ ∀ x ∈ C, f x = 1)
    (ν ν' : Measure X) [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts ν']
    (heq : ∀ f ∈ A, ∫ x, f x ∂ν = ∫ x, f x ∂ν') (g : C_c(X, ℝ)) : ∫ x, g x ∂ν = ∫ x, g x ∂ν' := by
  obtain ⟨b, hbA, -, hb1⟩ := hbump (tsupport g) g.hasCompactSupport
  obtain ⟨B, hB⟩ := (hA b hbA).1.bounded_above_of_compact_support (hA b hbA).2
  have hK : IsCompact (tsupport b) := (hA b hbA).2
  have hbK : ∀ x ∉ tsupport b, b x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  let G : X → ℂ := fun x => (g x : ℂ)
  have hG : Continuous G := Complex.continuous_ofReal.comp g.continuous
  have hGc : HasCompactSupport G := g.hasCompactSupport.comp_left Complex.ofReal_zero
  have hGb : ∀ x, G x ≠ 0 → b x = 1 := fun x hx =>
    hb1 x (subset_tsupport _ (by simpa [G, Function.mem_support] using hx))
  have hGK : ∀ x ∉ tsupport b, G x = 0 := by
    intro x hx
    by_contra h0
    have := hGb x h0
    rw [hbK x hx] at this
    exact zero_ne_one this
  have key : ∫ x, G x ∂ν - ∫ x, G x ∂ν' = 0 := by
    apply zero_of_le _ (B * (ν.real (tsupport b) + ν'.real (tsupport b)))
    intro ε hε
    obtain ⟨h, hhA, hh⟩ := approx A (fun f hf => (hA f hf).1) hmul hstar hsep hK hbA hbK hG hGb hε
    have hoff : ∀ x ∉ tsupport b, G x - h x = 0 := by
      intro x hx
      have := hh x
      rw [hbK x hx, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
      rw [this, sub_self]
    have hon : ∀ x ∈ tsupport b, ‖G x - h x‖ ≤ ε * B := by
      intro x _
      rw [norm_sub_rev]
      exact (hh x).trans (mul_le_mul_of_nonneg_left (hB x) hε.le)
    have hGi : ∀ μ : Measure X, IsFiniteMeasureOnCompacts μ → Integrable G μ :=
      fun μ _ => hG.integrable_of_hasCompactSupport hGc
    have hhi : ∀ μ : Measure X, IsFiniteMeasureOnCompacts μ → Integrable h μ :=
      fun μ _ => (hA h hhA).1.integrable_of_hasCompactSupport (hA h hhA).2
    have e1 := est hK (hGi ν inferInstance) (hhi ν inferInstance) hoff hon
    have e2 := est hK (hGi ν' inferInstance) (hhi ν' inferInstance) hoff hon
    have : ∫ x, G x ∂ν - ∫ x, G x ∂ν' = (∫ x, G x ∂ν - ∫ x, h x ∂ν) - (∫ x, G x ∂ν' - ∫ x, h x ∂ν') := by
      rw [heq h hhA]; ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [e1, e2]
  have h2 : ((∫ x, g x ∂ν : ℝ) : ℂ) = ((∫ x, g x ∂ν' : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact sub_eq_zero.mp key
  exact_mod_cast h2
end PositivityTheory.Rg.Rsw.L.LPosExt
