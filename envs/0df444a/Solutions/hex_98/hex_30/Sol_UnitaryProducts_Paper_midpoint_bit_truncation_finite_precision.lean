-- Prove2me | solution 1 for UnitaryProducts.Paper.midpoint_bit_truncation_finite_precision
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:58.726791+00:00
-- url     : https://prove2.me/submissions/4e373645-c2dd-48de-8291-8980583c6afd

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_60.hex_5e.Thm_UnitaryProducts_Paper_sampled_entry_map_finite_image

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (k n : ℕ)
    (s : ℕ → ℝ) (index : ℝ → Fin n) :
    let G := fun t ↦ truncHerm k (H ((s (index t) + s ((index t : ℕ) + 1)) / 2))
    Set.Finite (Set.range G) ∧
      ∀ t p q, ∃ a b : ℤ, (G t p q).re = (a : ℝ) / 2 ^ k ∧
        (G t p q).im = (b : ℝ) / 2 ^ k := by
  intro G
  refine ⟨sampled_entry_map_finite_image H (truncBits k) n
    (fun j ↦ (s j + s ((j : ℕ) + 1)) / 2) index, fun t p q ↦ ?_⟩
  exact ⟨level k (H ((s (index t) + s ((index t : ℕ) + 1)) / 2) p q).re,
    level k (H ((s (index t) + s ((index t : ℕ) + 1)) / 2) p q).im, rfl, rfl⟩
end UnitaryProducts.Paper
