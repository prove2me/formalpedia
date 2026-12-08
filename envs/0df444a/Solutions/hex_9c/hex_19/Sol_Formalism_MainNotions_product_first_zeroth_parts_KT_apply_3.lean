-- Prove2me | solution 3 for Formalism.MainNotions.product_first_zeroth_parts.KT_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:32:26.038339+00:00
-- url     : https://prove2.me/submissions/1bd48e33-489d-46c3-a6bb-1248b822f8cb

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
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
theorem solution (i : ℕ) (φ : Fn D u i) : KT D u i φ = (D.mem u).C.K i φ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold D.mem; try unfold C.K; first | rfl | simp_all | ring | omega | grind | aesop)
