-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_log_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:17.687312+00:00
-- url     : https://prove2.me/submissions/27a516b1-9b2e-45f1-92f4-ba1d4e831edd

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_ea.hex_fb.Thm_UnitaryProducts_PaperProof_cut_log_eq_principal
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image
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
    (hw : w < 2 * π) (hn : ‖H‖ ≤ w / 2) :
    H = I • cfc Complex.log (evol H 1) ∧
      ∀ z ∈ spectrum ℂ (evol H 1),
        ∃ θ ∈ Icc (-w / 2) (-w / 2 + w), z = Complex.exp (-I * (θ : ℂ)) := by
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ H) : |x| ≤ w / 2 := by
    exact (spectrum.norm_le_norm_of_mem hx).trans hn
  have hopen : ∀ x ∈ spectrum ℝ H, x ∈ Ioo (-π) (-π + 2 * π) := by
    intro x hx
    have h := abs_le.mp (hspec x hx)
    constructor <;> linarith [h.1, h.2]
  have hprincipal := (cut_log_eq_principal hH rfl hopen).2
  constructor
  · simpa using hprincipal
  · intro z hz
    rw [spectrum_evol_image hH] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have h := abs_le.mp (hspec x hx)
    exact ⟨x, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩
end UnitaryProducts.PaperProof
