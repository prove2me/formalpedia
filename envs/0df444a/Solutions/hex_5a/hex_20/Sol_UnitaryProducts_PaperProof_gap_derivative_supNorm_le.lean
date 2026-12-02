-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_derivative_supNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:18:48.758163+00:00
-- url     : https://prove2.me/submissions/333847cb-8c4a-4036-8efa-6c55cf6832d1

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_ff.hex_5b.Thm_UnitaryProducts_PaperProof_gap_derivative_norm_le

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
theorem _root_.solution (D : 𝕄) {Γ u : ℝ → ℝ} {p cp : ℝ}
    (hp : 0 ≤ p) (hcp : 0 ≤ cp)
    (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, Γ x ∈ Icc (0 : ℝ) 2)
    (hurange : MapsTo u (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    unitSupNorm (fun s ↦ (cp * Γ (u s) ^ p) • D) ≤ 2 ^ p * cp * ‖D‖ := by
  unfold unitSupNorm
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, by norm_num, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact gap_derivative_norm_le D hp hcp hΓ hurange hs
end UnitaryProducts.PaperProof
