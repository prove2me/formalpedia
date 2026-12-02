-- Prove2me | solution 1 for UnitaryProducts.PaperProof.fact_arc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:34:26.979371+00:00
-- url     : https://prove2.me/submissions/6c4a75b4-19c2-4459-bc00-8a56ffbda318

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_72.hex_42.Thm_UnitaryProducts_PaperProof_cellConstant_walk_endpoint_equivalent
public import Theorems.hex_a9.hex_19.Thm_UnitaryProducts_PaperProof_paperWalkSquare_eq_series
public import Theorems.hex_e3.hex_42.Thm_UnitaryProducts_PaperProof_paper_walk_coefficients_isBigO
public import Theorems.hex_d6.hex_ee.Thm_UnitaryProducts_PaperProof_walk_coefficient_equivalents
public import Theorems.hex_e2.hex_e5.Thm_UnitaryProducts_PaperProof_walk_leading_equivalents
public import Theorems.hex_b0.hex_23.Thm_UnitaryProducts_Paper_paperFrameMult_eq_series


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun δ ↦ cellConstant (2 * π - δ) * walkLogSlope (2 * π - δ)) (fun δ ↦ 1 / δ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun δ ↦ (1 / 24 + frameMult (2 * π - δ)) * walkLogSlope (2 * π - δ))
      (fun δ ↦ 1 / δ ^ 2) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun δ ↦ paperWalkSquare (2 * π - δ))
      (fun δ ↦ (8 / π + 5 * π / 2 + 2) / δ ^ 3) ∧
    (let κ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2);
      HasInverseCubeGrowth (fun x ↦ cellConstant x * κ x) ∧
      HasInverseCubeGrowth (fun x ↦ (1 / 24 + frameMult x) * κ x) ∧
      HasInverseCubeGrowth paperWalkSquare) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  refine ⟨cellConstant_walk_endpoint_equivalent, ?_, ?_, paper_walk_coefficients_isBigO⟩
  · apply walk_coefficient_equivalents.2.1.congr_left
    filter_upwards [hev] with δ hδ
    rw [paperFrameMult_eq_series (by linarith [hδ.2, pi_pos]) (by linarith [hδ.1])]
    rfl
  · apply (walk_leading_equivalents.1.trans walk_leading_equivalents.2).congr_left
    filter_upwards [hev] with δ hδ
    rw [paperWalkSquare_eq_series (by linarith [hδ.2, pi_pos]) (by linarith [hδ.1])]
end UnitaryProducts.PaperProof
