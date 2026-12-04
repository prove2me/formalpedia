-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.harishChandraHom_mem_symmetricSubalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:08.593483+00:00
-- url     : https://prove2.me/submissions/59285e6e-da19-4440-8ada-4d563f38776c

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_5f.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Injective
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Definitions.hex_16.hex_6d.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_LeadingTerm
import Definitions.hex_26.hex_e6.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Symmetric
import Definitions.hex_ec.hex_fa.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Capelli
import Definitions.hex_3e.hex_a4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Consequences
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Theorems.hex_d2.hex_f4.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraHom_isSymmetric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution (z : Subalgebra.center ℂ (U n)) :
    harishChandraHom z ∈ symmetricSubalgebra (Fin n) ℂ :=
  harishChandraHom_isSymmetric z
end GroundTheory.Automorphic.HarishChandra
