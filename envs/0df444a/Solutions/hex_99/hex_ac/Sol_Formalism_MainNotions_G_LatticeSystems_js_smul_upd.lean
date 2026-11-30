-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.js_smul_upd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:33:53.136327+00:00
-- url     : https://prove2.me/submissions/c55072c1-8778-4207-ba01-52bae536f34e

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_ef.hex_6e.Thm_Formalism_MainNotions_G_LatticeSystems_nt_smul_update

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
theorem _root_.solution (G : GAtP p) (i : G.comp) (γ : (G.lev i).Γ) (v : Fin G.P.nV) (L : G.P.Tup) (A : Lat G v) :
    (G.lev i).smul γ (upd G L v A) =
      upd G ((G.lev i).smul γ L) v (A.map (nt_phi (G.P.W v) ((G.lev i).act v γ))) :=
  nt_smul_update G i γ v L A
end Formalism.MainNotions.G.LatticeSystems
