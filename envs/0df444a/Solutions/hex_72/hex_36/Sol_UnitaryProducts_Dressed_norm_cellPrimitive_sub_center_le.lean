-- Prove2me | solution 1 for UnitaryProducts.Dressed.norm_cellPrimitive_sub_center_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:21:44.476366+00:00
-- url     : https://prove2.me/submissions/32860846-d3b9-486e-bdf1-d0d59342d241

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Theorems.hex_66.hex_31.Thm_UnitaryProducts_Dressed_norm_cellPrimitive_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Dressed
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D : 𝕄) (hh : h.IsHermitian) (s : ℝ) :
    ‖cellPrimitive h D s-cellPrimitive h D (1/2)‖ ≤ (s-1/2)^2/2*‖D‖ := by
  have hb := norm_cellPrimitive_sub_le h D hh (1/2) s
    (by simpa only [le_min_iff, max_le_iff, le_refl, true_and] using le_total (1/2 : ℝ) s)
  simpa only [sub_self, abs_zero, zero_add, ← sq, sq_abs] using hb
end UnitaryProducts.Dressed
