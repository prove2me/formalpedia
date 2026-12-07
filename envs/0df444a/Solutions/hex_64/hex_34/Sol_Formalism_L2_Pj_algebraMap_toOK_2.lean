-- Prove2me | solution 2 for Formalism.L2.Pj.algebraMap_toOK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:46:45.183038+00:00
-- url     : https://prove2.me/submissions/4f71da2a-82be-41ff-a379-cad8e6b6a58f

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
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
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
theorem solution (x : 𝓞 D.host.E) (hx : (x : D.host.E) ∈ D.host.K) :
    algebraMap (𝓞 D.host.K) (𝓞 D.host.E) (toOK x hx) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
