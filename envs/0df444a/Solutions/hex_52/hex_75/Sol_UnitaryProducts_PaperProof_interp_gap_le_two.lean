-- Prove2me | solution 1 for UnitaryProducts.PaperProof.interp_gap_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:14.177889+00:00
-- url     : https://prove2.me/submissions/3a01a4d0-7f75-44b2-9b54-fabf7f7155aa

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_33.hex_5b.Thm_UnitaryProducts_PaperProof_gapInterp_width
public import Theorems.hex_41.hex_c4.Thm_UnitaryProducts_eigenvalues_sortIdx
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H₀ H₁ : 𝕄} (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (hn₀ : ‖H₀‖ ≤ 1) (hn₁ : ‖H₁‖ ≤ 1) {x Γ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hΓ : IsLeastGap H₀ H₁ h₀ h₁ x Γ) : Γ ≤ 2 := by
  obtain ⟨k, hk, rfl⟩ := hΓ.1
  have hw := gapInterp_width h₀ h₁ hn₀ hn₁ hx
    (sortIdx (d + 1) ⟨k, by simpa using k.isLt⟩)
    (sortIdx (d + 1) ⟨Fin.last d, by simp⟩)
  rw [eigenvalues_sortIdx, eigenvalues_sortIdx] at hw
  exact (le_abs_self _).trans hw
end UnitaryProducts.PaperProof
