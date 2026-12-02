-- Prove2me | solution 1 for UnitaryProducts.Prose.spectral_extrema_straddle_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:03.426138+00:00
-- url     : https://prove2.me/submissions/b9120ab0-303c-42f8-8d62-64eb7031e683

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A U : 𝕄} (hA : A.IsHermitian) {α β : ℝ}
    (hU : spectrum ℂ U = (fun θ : ℝ ↦ Complex.exp (-I * (θ : ℂ))) '' spectrum ℝ A)
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π)) (hβ : β < α + 2 * π)
    (hband : ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hcomp : ∃ θ ∈ Ioo β (α + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U) :
    spectralBottom A < β ∧ β < -spectralBottom (-A) := by
  obtain ⟨b, hb, hbs⟩ := hband
  obtain ⟨c, hc, hcs⟩ := hcomp
  have hphase : ∀ θ ∈ Ioo α (α + 2 * π),
      Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U → θ ∈ spectrum ℝ A := by
    intro θ hθ hs
    rw [hU] at hs
    obtain ⟨x, hx, hex⟩ := hs
    exact (Paper.phase_inj (hopen x hx) hθ hex) ▸ hx
  exact ⟨((isLeast_spectralBottom hA).2
    (hphase b ⟨hb.1, hb.2.trans hβ⟩ hbs)).trans_lt hb.2,
    hc.1.trans_le ((isGreatest_spectralTop hA).2
      (hphase c ⟨hb.1.trans (hb.2.trans hc.1), hc.2⟩ hcs))⟩
end UnitaryProducts.Prose
