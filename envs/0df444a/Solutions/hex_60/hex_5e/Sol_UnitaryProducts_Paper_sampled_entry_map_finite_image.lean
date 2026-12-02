-- Prove2me | solution 1 for UnitaryProducts.Paper.sampled_entry_map_finite_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:44.258209+00:00
-- url     : https://prove2.me/submissions/ac9b41c6-de73-4d89-90a7-e29786798558

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction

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
theorem _root_.solution (H : ℝ → 𝕄) (F : ℝ → ℝ) (n : ℕ)
    (s : Fin n → ℝ) (index : ℝ → Fin n) :
    Set.Finite (Set.range (fun t ↦ scalarEntryMap F (H (s (index t))))) :=
  (Set.finite_range (fun j : Fin n ↦ scalarEntryMap F (H (s j)))).subset
    (Set.range_comp_subset_range index (fun j ↦ scalarEntryMap F (H (s j))))
end UnitaryProducts.Paper
