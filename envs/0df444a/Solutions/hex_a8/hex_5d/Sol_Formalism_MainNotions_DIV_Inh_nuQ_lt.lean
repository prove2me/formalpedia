-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nuQ_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:12:23.369718+00:00
-- url     : https://prove2.me/submissions/18fc9061-0acf-4ea8-80d4-3f8f19f01d4e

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
theorem _root_.solution (i r : ℕ) (hr : r < D.R.k) :
    nuQ D u τ i r = (D.hcW u τ).u ⟨r, hr⟩ + nuE D τ i - (D.R.k : ℚ) - (2 * (i : ℚ) + 1) * ((D.R.t : ℚ) + 1) / 2 + 1 / 2 + r := by
  unfold nuQ DV.srcPar Ranks.N
  rw [dif_pos hr]
  push_cast
  ring
end Formalism.MainNotions.DIV.Inh
