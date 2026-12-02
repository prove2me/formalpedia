-- Prove2me | solution 1 for UnitaryProducts.PaperProof.internal_phase_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:26.035687+00:00
-- url     : https://prove2.me/submissions/cb413676-cbaa-412a-b8e0-c06e1dce5e75

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_ef.hex_47.Thm_UnitaryProducts_PaperProof_phase_spectrum_in_span
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {w x y : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w)
    (hx : x ∈ spectrum ℝ H) (hy : y ∈ spectrum ℝ H) :
    (∀ θ ∈ Ioo x y, Complex.exp (-I * (θ : ℂ)) ∉ spectrum ℂ (evol H 1)) ↔
      ∀ θ ∈ Ioo x y, θ ∉ spectrum ℝ H := by
  have hlocal (θ : ℝ) (hθ : θ ∈ Ioo x y) := phase_spectrum_in_span hH hw hwidth
    (show θ ∈ Icc (spectralBottom H) ((-spectralBottom (-H))) from
      ⟨((isLeast_spectralBottom hH).2 hx).trans hθ.1.le,
        hθ.2.le.trans ((isGreatest_spectralTop hH).2 hy)⟩)
  exact ⟨fun h θ hθ ↦ (hlocal θ hθ).not.mp (h θ hθ),
    fun h θ hθ ↦ (hlocal θ hθ).not.mpr (h θ hθ)⟩
end UnitaryProducts.PaperProof
