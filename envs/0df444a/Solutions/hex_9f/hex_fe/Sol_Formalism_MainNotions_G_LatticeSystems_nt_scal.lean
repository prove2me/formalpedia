-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:09.391295+00:00
-- url     : https://prove2.me/submissions/31b25725-ee24-4cd9-ab3e-92095b949ea7

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_79.hex_77.Thm_Formalism_MainNotions_G_LatticeSystems_nt_p_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : ℤ) :
    algebraMap G.O G.Kf G.P.w ^ (-A) * ((p : G.Kf) ^ A * algebraMap G.O G.Kf G.P.w ^ (-A)) = 1 := by
  have ha := ch_w_ne_zero G v
  rw [nt_p_eq G v, ← zpow_natCast (algebraMap G.O G.Kf G.P.w) 2, ← zpow_mul, ← zpow_add₀ ha, ← zpow_add₀ ha]
  have : -A + (((2 : ℕ) : ℤ) * A + -A) = 0 := by push_cast; ring
  rw [this, zpow_zero]
end Formalism.MainNotions.G.LatticeSystems
