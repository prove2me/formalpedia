-- Prove2me | solution 1 for QEC.Coding.BDL26NativeTriangleColors.invalid_padding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T02:14:38.268089+00:00
-- url     : https://prove2.me/submissions/c2231938-8679-466d-83bc-bc002c80748b

import Definitions.hex_11.hex_92.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeSupportMetadata
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
import Definitions.hex_92.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleColors
import Theorems.hex_9d.hex_fb.Thm_QEC_Coding_BDL26NativeTriangleColors_lookup_failure_iff
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleColors
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RandomPerturbation BDL26BoundedValence
open G
noncomputable section
open scoped Classical
namespace QEC.Coding.BDL26NativeTriangleColors
theorem _root_.solution (S : OddScale) (n : ℕ) (c : Code) (hl : c.l≠0) :
    (colorOfCodeQ S n c).value=none := by
  apply (lookup_failure_iff S n c).mpr
  rintro ⟨t,ht⟩
  exact hl (congrArg (fun c : Code => c.l) ht).symm
end QEC.Coding.BDL26NativeTriangleColors
