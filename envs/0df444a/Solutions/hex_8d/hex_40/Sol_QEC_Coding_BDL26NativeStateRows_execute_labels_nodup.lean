-- Prove2me | solution 1 for QEC.Coding.BDL26NativeStateRows.execute_labels_nodup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T01:54:19.963462+00:00
-- url     : https://prove2.me/submissions/bd65dad0-bdb5-4459-8d10-f23c60afa6cc

import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Definitions.hex_48.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_VariableRelabeling
import Definitions.hex_76.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeStateRows
import Theorems.hex_be.hex_2b.Thm_QEC_Coding_BDL26NativeStateRows_indices_nodup
import Theorems.hex_c2.hex_f2.Thm_QEC_Coding_BDL26NativeStateRows_execute_order

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeStateRows
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace QEC.Coding.BDL26NativeStateRows
theorem _root_.solution (S : OddScale) (n : ℕ) (T : Samples (Index S n))
    (trace : List (List (Index S n))) :
    ((executeQ S n T trace).value.map Prod.fst).Nodup := by
  rw [execute_order]
  exact indices_nodup _
end QEC.Coding.BDL26NativeStateRows
