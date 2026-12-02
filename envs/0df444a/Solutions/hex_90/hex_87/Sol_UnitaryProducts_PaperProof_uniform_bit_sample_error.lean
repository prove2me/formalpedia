-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_bit_sample_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:40.832913+00:00
-- url     : https://prove2.me/submissions/4bf4cb58-b6d2-49fa-b822-dabad86f7931

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Theorems.hex_83.hex_05.Thm_UnitaryProducts_PaperProof_ex_truncation_bits
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄} {N : ℕ}
    (hH : IsTimeDepHamiltonian H) (k σ : ℕ)
    (hs : ∀ j : Fin (N + 1), RowSparse σ
      (H ((j : ℝ) / N) - scalarEntryMap (truncBits k) (H ((j : ℝ) / N)))) :
    (⨆ j : Fin (N + 1),
      ‖H ((j : ℝ) / N) - scalarEntryMap (truncBits k) (H ((j : ℝ) / N))‖) ≤
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ := by
  apply ciSup_le
  intro j
  exact (ex_truncation_bits (d := d) k).2 _ σ
    (hH _ (walkCubic_sample (by omega))) (hs j)
end UnitaryProducts.PaperProof
