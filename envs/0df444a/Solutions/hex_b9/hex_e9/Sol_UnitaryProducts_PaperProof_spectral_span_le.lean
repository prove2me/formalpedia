-- Prove2me | solution 1 for UnitaryProducts.PaperProof.spectral_span_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:25:15.496771+00:00
-- url     : https://prove2.me/submissions/6581f48f-ee45-4c7d-a347-301bc16aaebf

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w) :
    (-spectralBottom (-H)) - spectralBottom H ≤ w := by
  obtain ⟨i, hi⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ (isGreatest_spectralTop hH).1
  obtain ⟨j, hj⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ (isLeast_spectralBottom hH).1
  have h := (abs_le.mp (hwidth i j)).2
  simpa only [hi, hj] using h
end UnitaryProducts.PaperProof
