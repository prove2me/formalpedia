-- Prove2me | solution 1 for Formalism.MainNotions.J.kernels_rational_over_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:59:12.711255+00:00
-- url     : https://prove2.me/submissions/d968fc48-1700-4b4c-a70f-5920df1d19fb

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (hK : StandardLatticesGL3.kRat D) (h6 : ∀ u, product_first_zeroth_parts.Conclusion6 D u) : LocalQuadraticParts.KernelRationality D :=
  ⟨hK, fun u => by
    obtain ⟨_, _, _, ⟨h, _⟩, _⟩ := h6 u
    exact h⟩
end Formalism.MainNotions.J
