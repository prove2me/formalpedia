-- Prove2me | solution 2 for Formalism.MainNotions.product_first_zeroth_parts.gMramI_fm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:34.766991+00:00
-- url     : https://prove2.me/submissions/023d3da7-1a02-4ee8-8fc4-88caeb507769

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable (D : D7) (u : D.what₂.Word)
theorem solution (i : ℕ) : gMramI (D.fm u) i = MramI D u i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
