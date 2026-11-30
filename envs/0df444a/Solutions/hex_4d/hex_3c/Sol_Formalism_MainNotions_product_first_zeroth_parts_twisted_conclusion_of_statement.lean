-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.twisted_conclusion_of_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:55.680798+00:00
-- url     : https://prove2.me/submissions/7a780618-5809-493e-afca-15d38a733ab9

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_33.hex_9f.Thm_Formalism_MainNotions_product_first_zeroth_parts_twistedBounds_of_twistedBoundsAt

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
theorem _root_.solution (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (C : ℝ) (h : TwistStatementAllTuples Dx T u C)
    (hS : HidaSetting D u) (hA : AdmTwAll Dx T u) : TwistedBounds Dx T u C :=
  twistedBounds_of_twistedBoundsAt Dx T u C fun μ hμ => h μ hS hA.1 hμ (hA.2 μ hμ)
end Formalism.MainNotions.product_first_zeroth_parts
