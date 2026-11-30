-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.restWalk_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:49.696289+00:00
-- url     : https://prove2.me/submissions/171d9ddc-9ecb-460b-b4cc-88b3ff7854c7

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_68.hex_41.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_restWalk_of_concrete__b8d512f73158
import Theorems.hex_cf.hex_22.Thm_Formalism_MainNotions_G_LatticeSystems_local_lattice_chain_of_local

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
theorem _root_.solution (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ) (Dd : ℕ)
    (κ : Fin G.P.nV → ℝ) (h1 : ∀ v ∈ VV, RestLocD G v) (h2 : RestNat G VV t)
    (h3 : RestJ G VV t Dd κ) : RestWalk G VV t Dd κ :=
  restWalk_of_concrete' G VV t Dd κ (fun v hv => local_lattice_chain_of_local G v (t v) (h1 v hv)) h2 h3
end Formalism.MainNotions.G.LatticeSystems
