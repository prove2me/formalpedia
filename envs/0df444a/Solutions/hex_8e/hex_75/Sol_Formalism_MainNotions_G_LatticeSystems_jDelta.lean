-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jDelta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:50.502472+00:00
-- url     : https://prove2.me/submissions/e6428a03-ccd8-4d14-96d3-8cd32409e3c9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_49.hex_1b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_add
import Theorems.hex_80.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul
import Theorems.hex_b2.hex_1b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_zero
import Theorems.hex_65.hex_09.Thm_Formalism_MainNotions_G_LatticeSystems_jd_apply
import Theorems.hex_eb.hex_5c.Thm_Formalism_MainNotions_G_LatticeSystems_jd_self
import Theorems.hex_8d.hex_2d.Thm_Formalism_MainNotions_G_LatticeSystems_jd_mem
import Theorems.hex_fb.hex_90.Thm_Formalism_MainNotions_G_LatticeSystems_jd_reps
import Theorems.hex_ed.hex_9c.Thm_Formalism_MainNotions_G_LatticeSystems_jd_decomp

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
theorem _root_.solution (G : GAtP p) (h1 : G.TrivStab) (h2 : G.FinClasses) : JDelta G :=
  ⟨jd_add G, jd_smul G, fun Hv hE i L0 hL0 ξ hξ => jd_mem G h1 Hv hE i L0 hL0 ξ hξ,
    fun i L0 γ ξ hL0 => jd_apply G h1 i L0 γ ξ hL0, fun i L0 ξ hL0 => jd_self G h1 i L0 ξ hL0,
    fun i L0 ξ i' L h => jd_zero G i L0 ξ i' L h, jd_reps G h2,
    fun reps hR Hv F hF => jd_decomp G h1 reps hR Hv F hF⟩
end Formalism.MainNotions.G.LatticeSystems
