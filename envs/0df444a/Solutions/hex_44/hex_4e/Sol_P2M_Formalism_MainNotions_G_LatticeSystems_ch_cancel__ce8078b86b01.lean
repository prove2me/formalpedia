-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:06:47.253989+00:00
-- url     : https://prove2.me/submissions/70bb813f-ab6f-4b2f-af59-dea85bc423bf

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) {X : Type*} [AddCommGroup X] [Module G.Kf X] (t : ℕ) (x : X) :
    (algebraMap G.O G.Kf G.P.w ^ (-(t : ℤ))) • (algebraMap G.O G.Kf G.P.w ^ (t : ℤ)) • x = x := by
  rw [smul_smul, ← zpow_add₀ (ch_w_ne_zero G v), neg_add_cancel, zpow_zero, one_smul]
end Formalism.MainNotions.G.LatticeSystems
