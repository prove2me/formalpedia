-- Prove2me | solution 1 for Formalism.L2.Pj.cuspFD_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:43:26.469301+00:00
-- url     : https://prove2.me/submissions/75d412ae-e7ef-4c71-8985-936e75decf22

import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_9b.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFDOf
import Theorems.hex_3d.hex_fe.Thm_Formalism_L2_Pj_goodEmb_val
import Theorems.hex_00.hex_89.Thm_Formalism_L2_Pj_cuspFD_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
namespace Formalism.L2.Pj
theorem _root_.solution (hI : RdIndep Xo c U c.F.val.toRingHom) (hF : HolFD Xo c U c.F.val.toRingHom) :
    CuspFD Xo c U :=
  cuspFD_of Xo c U _ (goodEmb_val c) hI hF
end Formalism.L2.Pj
