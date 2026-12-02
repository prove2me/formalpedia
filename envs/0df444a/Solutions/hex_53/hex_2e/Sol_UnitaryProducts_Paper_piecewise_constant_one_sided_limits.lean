-- Prove2me | solution 1 for UnitaryProducts.Paper.piecewise_constant_one_sided_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:43.867395+00:00
-- url     : https://prove2.me/submissions/a855a91c-4590-4432-acf3-051918b51ee5

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated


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
theorem _root_.solution (H : ℝ → 𝕄) (a : ℕ → ℝ) (G : ℕ → 𝕄)
    (n : ℕ) (hc : ∀ j < n, ∀ x ∈ Ioo (a j) (a (j + 1)), H x = G j) :
    (∀ t ∈ Ico (a 0) (a n), ∃ L, Tendsto H (𝓝[>] t) (𝓝 L)) ∧
      (∀ t ∈ Ioc (a 0) (a n), ∃ L, Tendsto H (𝓝[<] t) (𝓝 L)) :=
  piecewise_regulated H a G n hc
end UnitaryProducts.Paper
