-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cut_log_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:50.72056+00:00
-- url     : https://prove2.me/submissions/689f4614-18ab-46cd-a7bd-e5c6339ffff8

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_c0.hex_2c.Thm_UnitaryProducts_Prose_band_pair_gap_display
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image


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
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A U : 𝕄} (hA : A.IsHermitian) {α β : ℝ}
    (he : evol A 1 = U)
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π))
    (hβ2 : β < α + 2 * π)
    (hβ : Complex.exp (-I * (β : ℂ)) ∉ spectrum ℂ U) :
    α ∉ spectrum ℝ A ∧ β ∉ spectrum ℝ A ∧
      (∀ i j, hA.eigenvalues i ∈ Ioo α β → hA.eigenvalues j ∉ Ioo α β →
        circularGap U α β ≤ |hA.eigenvalues i - hA.eigenvalues j|) ∧
      (∀ i, hA.eigenvalues i ∈ Ioo α β ↔
        ∃ θ ∈ Ioo α β, Complex.exp (-I * (θ : ℂ)) =
          Complex.exp (-I * (hA.eigenvalues i : ℂ))) := by
  have himg : ∀ x ∈ spectrum ℝ A, Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U := by
    intro x hx
    rw [← he, spectrum_evol_image hA]
    exact ⟨x, hx, rfl⟩
  have hβs : β ∉ spectrum ℝ A := fun h ↦ hβ (himg β h)
  refine ⟨fun h ↦ lt_irrefl α (hopen α h).1, hβs, ?_, ?_⟩
  · intro i j hi hj
    have hjs := hA.eigenvalues_mem_spectrum_real j
    have hj' : hA.eigenvalues j ∈ Ioo β (α + 2 * π) := by
      refine ⟨?_, (hopen _ hjs).2⟩
      apply lt_of_le_of_ne
      · exact le_of_not_gt fun h ↦ hj ⟨(hopen _ hjs).1, h⟩
      · exact fun h ↦ hβs (h.symm ▸ hjs)
    have hdisplay := band_pair_gap_display hi hj' (himg _ (hA.eigenvalues_mem_spectrum_real i))
      (himg _ hjs)
    have hfirst := (hdisplay.1.trans hdisplay.2).trans (min_le_left _ _)
    rw [abs_sub_comm, abs_of_pos (by linarith [hi.2, hj'.1])]
    exact hfirst
  · intro i
    constructor
    · intro hi
      exact ⟨_, hi, rfl⟩
    · rintro ⟨θ, hθ, hphase⟩
      have heq := phase_inj ⟨hθ.1, hθ.2.trans hβ2⟩
        (hopen _ (hA.eigenvalues_mem_spectrum_real i)) hphase
      exact heq ▸ hθ
end UnitaryProducts.PaperProof
