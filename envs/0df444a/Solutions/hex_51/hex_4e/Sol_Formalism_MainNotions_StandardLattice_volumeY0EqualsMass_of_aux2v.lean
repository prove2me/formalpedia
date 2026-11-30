-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.volumeY0EqualsMass_of_aux2v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:36.07104+00:00
-- url     : https://prove2.me/submissions/1ea2996d-e68a-4f7c-bea1-cc1c74c271cb

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Theorems.hex_a8.hex_c3.Thm_Formalism_MainNotions_StandardLattice_volume_eq_mass_at_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (h2v : VolumeEqMass₂ D) : BaseVolumeEqualsMass D := volume_eq_mass_at_rank D h2v
end Formalism.MainNotions.StandardLattice
