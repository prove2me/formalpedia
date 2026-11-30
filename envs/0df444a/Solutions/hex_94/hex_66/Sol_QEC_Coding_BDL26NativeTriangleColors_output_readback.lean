-- Prove2me | solution 1 for QEC.Coding.BDL26NativeTriangleColors.output_readback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T02:12:51.933188+00:00
-- url     : https://prove2.me/submissions/8d40005b-36aa-405e-b19e-be183b1b1d35

import Definitions.hex_11.hex_92.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeSupportMetadata
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
import Definitions.hex_92.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleColors
import Theorems.hex_a8.hex_91.Thm_QEC_Coding_BDL26NativeTriangleColors_colors_value
import Theorems.hex_00.hex_6b.Thm_QEC_Coding_BDL26NativeTriangleColors_row_actual
import Theorems.hex_44.hex_20.Thm_QEC_Coding_BDL26NativeTriangleKeys_triangle_readback


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleColors
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RandomPerturbation BDL26BoundedValence
open G
noncomputable section
open scoped Classical
namespace QEC.Coding.BDL26NativeTriangleColors
theorem _root_.solution (S : OddScale) (n : ℕ) (t : Triangle (P S n)) :
    (colorsQ S n).value[(BDL26NativeTriangleKeys.nativeTriangleIndex S n t).val]?=
      some (nativeRow S n t) := by
  rw [colors_value,List.getElem?_map,BDL26NativeTriangleKeys.triangle_readback,
    Option.map_some,row_actual]
end QEC.Coding.BDL26NativeTriangleColors
