-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.satAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:47:23.699163+00:00
-- url     : https://prove2.me/submissions/c5d1d911-5af9-4f18-b5fd-8d8e4702d556

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt
import Definitions.hex_bf.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SatBlock
import Theorems.hex_0c.hex_3d.Thm_Formalism_MainNotions_ColumnSystems_Pf_sat_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : SatAt := fun _ _ _ _ _ _ _ D x hx hi => sat_block D x hx hi
end Formalism.MainNotions.ColumnSystems.Pf
