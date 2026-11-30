-- Prove2me | solution 1 for GlobalTheory.SeenHalf.ETpi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:04:23.11714+00:00
-- url     : https://prove2.me/submissions/a4d70ddb-cda4-44e7-9120-cd36161bb24d

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VAddNonnegOfIsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.SeenHalf
variable {D : D7}
namespace GlobalTheory.SeenHalf
theorem _root_.solution (D : D7) (u : D.what₂.Word) : 0 ≤ Formalism.MainNotions.product_first_zeroth_parts.ETpi D u := by
  unfold Formalism.MainNotions.product_first_zeroth_parts.ETpi
  positivity
end GlobalTheory.SeenHalf
