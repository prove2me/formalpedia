-- Prove2me | solution 1 for Formalism.L2.Col.mti_rhoK_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:35.235128+00:00
-- url     : https://prove2.me/submissions/1105c3ad-f19c-4064-a32f-18dc1d826cbb

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
import Theorems.hex_b0.hex_48.Thm_Formalism_L2_Col_mti_map_actP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) (F : VV K lam) :
    mtiMapVV s lam (rhoK lam g F) = rhoK lam (fun τ => Matrix.GeneralLinearGroup.map s (g τ)) (mtiMapVV s lam F) :=
  Subtype.ext (mti_map_actP s lam g F.1)
end Formalism.L2.Col
