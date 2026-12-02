-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:04.334174+00:00
-- url     : https://prove2.me/submissions/8abb800d-e8eb-40b2-83fe-758d5dabd948

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_da.hex_3f.Thm_UnitaryProducts_PaperProof_frameOp_centered
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H D : ℝ → 𝕄) (T : ℕ) (b : ℝ) {w : ℝ}
    (hw : w < 2 * π)
    (hH : IsTimeDepHamiltonian H)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w) :
    (∑ j ∈ Finset.range T,
      ‖frameOp (H ((j + 1 : ℕ) / T) - (b * ((j + 1 : ℕ) / T)) • (1 : 𝕄))
          (D ((j + 1 : ℕ) / T) - b • (1 : 𝕄)) -
        frameOp (H ((j : ℝ) / T) - (b * ((j : ℝ) / T)) • (1 : 𝕄))
          (D ((j : ℝ) / T) - b • (1 : 𝕄))‖) =
      ∑ j ∈ Finset.range T,
        ‖frameOp (H ((j + 1 : ℕ) / T)) (D ((j + 1 : ℕ) / T)) -
          frameOp (H ((j : ℝ) / T)) (D ((j : ℝ) / T))‖ := by
  apply Finset.sum_congr rfl
  intro j hj
  have hjT : j < T := Finset.mem_range.mp hj
  rw [frameOp_centered (hH _ (walkCubic_sample (show j + 1 ≤ T by omega))) hw
    (hwidth _ (by omega)),
    frameOp_centered (hH _ (walkCubic_sample (show j ≤ T by omega))) hw
    (hwidth _ (by omega)), sub_sub_sub_cancel_right]
end UnitaryProducts.PaperProof
