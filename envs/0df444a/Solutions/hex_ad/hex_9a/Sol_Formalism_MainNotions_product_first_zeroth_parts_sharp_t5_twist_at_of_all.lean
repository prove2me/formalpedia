-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_twist_at_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:22:57.802981+00:00
-- url     : https://prove2.me/submissions/796b561e-20f9-4ff0-9088-e2251914ba1e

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
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (h : TupleChainSharpColumnValuation Dx T u) (μ : D.what₂.Tup)
    (hμ : UnrT D Dx u μ) : SharpT5TwistColumnAt T u μ :=
  fun w hw x hx => h w hw μ (by rw [hw]; exact hμ) x hx
end Formalism.MainNotions.product_first_zeroth_parts
