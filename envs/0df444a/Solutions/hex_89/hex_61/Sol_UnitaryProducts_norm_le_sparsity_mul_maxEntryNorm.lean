-- Prove2me | solution 1 for UnitaryProducts.norm_le_sparsity_mul_maxEntryNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:26.273537+00:00
-- url     : https://prove2.me/submissions/7628115c-9713-414d-8e80-e0941ff7bbf6

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_51.hex_28.Def_UnitaryProducts_Approximation_MaxEntryError
public import Theorems.hex_4c.hex_54.Thm_UnitaryProducts_norm_entry_le_maxEntryNorm
public import Theorems.hex_ea.hex_27.Thm_UnitaryProducts_norm_le_sparsity_mul_of_entry_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set WithLp
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian)
    {s : ℕ} (hs : RowSparse s A) : ‖A‖ ≤ s * (maxEntryNorm A : ℝ) :=
  norm_le_sparsity_mul_of_entry_le hA (maxEntryNorm A).coe_nonneg hs
    (norm_entry_le_maxEntryNorm A)
end UnitaryProducts
