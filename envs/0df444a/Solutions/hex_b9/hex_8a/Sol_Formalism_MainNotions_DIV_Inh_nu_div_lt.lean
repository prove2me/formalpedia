-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nu_div_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:33:57.829122+00:00
-- url     : https://prove2.me/submissions/fa0f5062-5502-42ea-9ddc-2e017f85f91a

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (i r : ℕ) (hrN : r < D.R.N i) : (r - D.R.k) / (D.R.t + 1) < i ∨ r < D.R.k := by
  by_cases hk : r < D.R.k
  · exact Or.inr hk
  · left
    rw [Nat.div_lt_iff_lt_mul (show 0 < D.R.t + 1 by omega)]
    unfold Ranks.N at hrN
    omega
end Formalism.MainNotions.DIV.Inh
