-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.binK_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:19:58.112219+00:00
-- url     : https://prove2.me/submissions/963b3dda-1d0a-4f3a-bfdc-1774ab90c34d

import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Polynomial Finset Formalism.GM
variable (K : Type) [Field K] [CharZero K]
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (k : ℕ) : (binK K k).natDegree = k := by
  unfold binK
  have h : ((k.factorial : K))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast k.factorial_ne_zero)
  rw [natDegree_C_mul h, descPochhammer_natDegree]
end Formalism.MainNotions.G.GramWindowAlt
