-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.unramified_at_reference_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:22:41.180622+00:00
-- url     : https://prove2.me/submissions/c17eec60-fb2a-4f46-9e6f-29024b8aa2b3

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
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (Dx : DivX D) (u : D.what₂.Word) : UnrT D Dx u D.what₂.mu0 := by
  unfold UnrT; rw [Dx.degreeZero_partial_set_empty]; exact Finset.notMem_empty _
end Formalism.MainNotions.product_first_zeroth_parts
