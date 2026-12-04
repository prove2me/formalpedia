-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:04.977906+00:00
-- url     : https://prove2.me/submissions/6da03b35-becc-4f3a-aacf-b9c0bde53fc2

import Definitions.hex_7f.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalLattice
import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_a2.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalBasis
import Theorems.hex_d8.hex_3c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_orthogonal_lattice
import Theorems.hex_88.hex_ec.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_orthLat_of__c25216a370fe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB : OrthBasisLat) (hG : GoodLeSmall) (h : SymmetryWindowOnAdmissible D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  closed_of_orthogonal_lattice D (orthLat_of' hB hG) h
end Formalism.MainNotions.G.SymmetricFormBlocks
