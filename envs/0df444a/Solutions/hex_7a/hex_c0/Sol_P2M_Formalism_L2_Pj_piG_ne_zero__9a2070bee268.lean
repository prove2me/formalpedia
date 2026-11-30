-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_piG_ne_zero__9a2070bee268
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:08:55.719198+00:00
-- url     : https://prove2.me/submissions/0801ff05-579d-41c9-a72c-956a5f3a8aa5

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (EX : ErrX D) (i : Fin 2) : ((EX.piG i : 𝓞 D.host.E) : D.host.E) ≠ 0 := by
  intro h0
  have h2 := EX.piG_norm i
  rw [h0, zero_mul] at h2
  exact (D.host.g_prime i).ne_zero (by exact_mod_cast h2.symm)
end Formalism.L2.Pj
