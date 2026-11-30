-- Prove2me | solution 1 for P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:11:12.18997+00:00
-- url     : https://prove2.me/submissions/9ba679b0-53b6-4ab1-a750-977f88b52543

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_23.hex_64.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__ge_one_44977f2312f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : L.sc.w'' D.R.n ≤ L.sc.b' := by
  have hx := L.sc.one_lt_alt
  have hn : (1 : ℝ) ≤ D.R.n := n_ge_one D
  have hb' := b'_ge_one L
  show L.sc.b' / (L.sc.x * D.R.n) ≤ L.sc.b'
  exact div_le_self (by linarith) (by nlinarith)
end Formalism.MainNotions.TwistedPlaces
