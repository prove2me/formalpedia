-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.wave_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:57:39.918803+00:00
-- url     : https://prove2.me/submissions/889a70c7-5926-4e19-b847-1502f698d18b

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_da.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdBelowOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Jx11
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : WaveLetters := by
  intro hPW hC R M _ _ _ _ _ _ Ξ n L f pl dat α β X X' κ len Mx lv be hn hκ hlen hbt hsh hs hF
  have hlt : ∀ a, α a < β a := fun a => by have := hbt a; linarith
  have h1 := hPW R M Ξ n L dat α β X X' _ hn hlt hsh hF
  exact hC L f (2 * n) pl (fun a => ‖(dat a).s‖) α β κ len lv be _ _ Mx hκ hlen hbt hs h1 le_rfl
end Formalism.FourierDecayAlt.P
