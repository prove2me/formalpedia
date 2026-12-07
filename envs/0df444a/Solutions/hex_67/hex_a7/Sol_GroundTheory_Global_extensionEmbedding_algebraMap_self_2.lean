-- Prove2me | solution 2 for GroundTheory.Global.extensionEmbedding_algebraMap_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:13.015106+00:00
-- url     : https://prove2.me/submissions/3f3d5bef-023f-40e6-8f2f-f9eda7fc79e8

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {v : InfinitePlace K}
  (w : InfinitePlace L) [w.LiesOver v]
theorem solution (l : L) :
    extensionEmbedding w (algebraMap L w.Completion l) = w.embedding l := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
