-- Prove2me | solution 1 for Formalism.L2.Pj.algebraMap_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:55:34.809055+00:00
-- url     : https://prove2.me/submissions/608129a2-6ad5-4c4c-8ab1-cfc2ce615db9

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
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
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarUnitaryHost
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (σ : D.host.E ≃ₐ[ℚ] D.host.E) (z : 𝓞 D.host.E) :
    algebraMap (𝓞 D.host.E) D.host.E (σ • z) = σ (algebraMap (𝓞 D.host.E) D.host.E z) := rfl
end Formalism.L2.Pj
