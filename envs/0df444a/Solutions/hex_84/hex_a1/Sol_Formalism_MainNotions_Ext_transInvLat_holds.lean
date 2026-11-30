-- Prove2me | solution 1 for Formalism.MainNotions.Ext.transInvLat_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:14:46.431696+00:00
-- url     : https://prove2.me/submissions/584af9dc-b858-4975-bd8a-d854fad0a3da

import Definitions.hex_a9.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SigmaStarUniq
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_6f.hex_18.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransInvLat
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_11.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiscrNe
import Definitions.hex_06.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarEx
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
import Theorems.hex_a1.hex_f8.Thm_translation_invariant_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : TransInvLat := translation_invariant_lattice
end Formalism.MainNotions.Ext
