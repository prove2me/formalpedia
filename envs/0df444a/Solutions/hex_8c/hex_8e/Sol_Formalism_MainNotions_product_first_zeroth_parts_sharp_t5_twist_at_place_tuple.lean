-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.sharp_t5_twist_at_place_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:08.744133+00:00
-- url     : https://prove2.me/submissions/e77853db-c25d-43bb-83cf-3b9460ed322f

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
open Formalism.BasicNotions.DV
variable {D : D7}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (h : TupleChainSharpColumnValuation Dx T u) (w : D.what₂.places.Pl)
    (hw : OverT D u w) : ∀ x ∈ Nlam D u w,
      Formalism.MainNotions.WeilJacquetShalikaLaw.ColGeTw T u (D.what₂.muAt w) w x (-((D.R.m : ℝ) * ET D u w)) :=
  fun x hx => h w hw _ (Dx.Qp_muAt w) x hx
end Formalism.MainNotions.product_first_zeroth_parts
