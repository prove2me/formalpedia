-- Prove2me | solution 1 for UnitaryProducts.Prose.extreme_pair_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:30.094869+00:00
-- url     : https://prove2.me/submissions/379f7867-48ab-4e9c-9cab-78b9a192333a

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Theorems.hex_c0.hex_2c.Thm_UnitaryProducts_Prose_band_pair_gap_display
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_b5.hex_2a.Thm_UnitaryProducts_Prose_spectral_extrema_straddle_cut
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A U : 𝕄} (hA : A.IsHermitian) (he : evol A 1 = U)
    {α β ϑ : ℝ} (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π))
    (hβ : β < α + 2 * π)
    (hband : ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hcomp : ∃ θ ∈ Ioo β (α + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hϑ : ϑ ≤ Paper.circularGap U α β) :
    (-spectralBottom (-A)) - spectralBottom A ≤ 2 * π - Paper.circularGap U α β ∧
    2 * π - Paper.circularGap U α β ≤ 2 * π - ϑ := by
  have hl := isLeast_spectralBottom hA
  have hr := isGreatest_spectralTop hA
  have himg : ∀ x ∈ spectrum ℝ A,
      Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U := by
    intro x hx
    rw [← he, spectrum_evol_image hA]
    exact ⟨x, hx, rfl⟩
  have hstraddle := spectral_extrema_straddle_cut hA
    (by rw [← he, spectrum_evol_image hA]) hopen hβ hband hcomp
  have hdisplay := band_pair_gap_display
    ⟨(hopen _ hl.1).1, hstraddle.1⟩ ⟨hstraddle.2, (hopen _ hr.1).2⟩
    (himg _ hl.1) (himg _ hr.1)
  have hgap := (hdisplay.1.trans hdisplay.2).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩
end UnitaryProducts.Prose
