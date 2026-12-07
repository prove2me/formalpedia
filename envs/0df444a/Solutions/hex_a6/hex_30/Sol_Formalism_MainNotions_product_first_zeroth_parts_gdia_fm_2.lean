-- Prove2me | solution 2 for Formalism.MainNotions.product_first_zeroth_parts.gdia_fm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:30.220889+00:00
-- url     : https://prove2.me/submissions/2194c58e-8aed-4943-ae2d-88eebfbcde17

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
theorem solution (i : ℕ) (v : (D.mem u).A.vT) (a) : gdia (D.fm u) i v a = dia D u i v a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
