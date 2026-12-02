-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_sample_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:27:54.047757+00:00
-- url     : https://prove2.me/submissions/60d69f1c-5f59-422b-a1d8-c906a0125376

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
theorem _root_.solution {N : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) N) : (⌊t + 1 / 2⌋ : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
  have hq0 : (0 : ℤ) ≤ ⌊t + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith [ht.1])
  have hqN : ⌊t + 1 / 2⌋ ≤ (N : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith [ht.2])
  exact ⟨div_nonneg (by exact_mod_cast hq0) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (by exact_mod_cast hqN) (Nat.cast_nonneg N)⟩
end UnitaryProducts.Paper
