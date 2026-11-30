-- Prove2me | solution 1 for Formalism.L2.Col.mti_map_detTwK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:01:56.941793+00:00
-- url     : https://prove2.me/submissions/43ecd07b-aecc-46f8-a40f-aaa2692bf614

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
import Theorems.hex_90.hex_95.Thm_Formalism_L2_Col_mti_map_detPow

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
theorem _root_.solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) :
    s (detTwK lam g) = detTwK lam (fun τ => Matrix.GeneralLinearGroup.map s (g τ)) := by
  unfold detTwK
  rw [map_prod]
  exact Finset.prod_congr rfl fun τ _ => mti_map_detPow s (g τ) _
end Formalism.L2.Col
