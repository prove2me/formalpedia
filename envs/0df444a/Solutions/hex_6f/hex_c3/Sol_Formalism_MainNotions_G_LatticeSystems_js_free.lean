-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.js_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:46:45.229979+00:00
-- url     : https://prove2.me/submissions/f849a30c-08f5-4ca8-aea5-86477aedf0cf

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_3f.hex_68.Thm_Formalism_MainNotions_G_LatticeSystems_js_smul_mul
import Theorems.hex_10.hex_51.Thm_Formalism_MainNotions_G_LatticeSystems_js_smul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (h1 : G.TrivStab) (i : G.comp) (a b : (G.lev i).Γ) (L : G.P.Tup)
    (hL : G.P.IsLatTup L) (h : (G.lev i).smul a L = (G.lev i).smul b L) : a = b := by
  have h2 : (G.lev i).smul (b⁻¹ * a) L = L := by
    rw [js_smul_mul, h, ← js_smul_mul, inv_mul_cancel, js_smul_one]
  have := h1 i _ L hL h2
  exact (inv_mul_eq_one.1 this).symm
end Formalism.MainNotions.G.LatticeSystems
