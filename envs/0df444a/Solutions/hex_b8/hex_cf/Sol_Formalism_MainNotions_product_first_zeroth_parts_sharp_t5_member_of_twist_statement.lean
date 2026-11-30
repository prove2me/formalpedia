-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_member_of_twist_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:57:02.249297+00:00
-- url     : https://prove2.me/submissions/391931aa-62ae-4b48-b021-c64fe99e8557

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_4d.hex_3c.Thm_Formalism_MainNotions_product_first_zeroth_parts_twisted_conclusion_of_statement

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
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (C : ℝ) (h : TwistStatementAllTuples Dx T u C) :
    SharpT5TwistMember Dx T u :=
  fun hS hA => (twisted_conclusion_of_statement Dx T u C h hS hA).2.2.2.2
end Formalism.MainNotions.product_first_zeroth_parts
