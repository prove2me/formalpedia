-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.key3At
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:03:32.874209+00:00
-- url     : https://prove2.me/submissions/c2ef2ddf-bf4b-4f3f-8730-a1af2eb991fb

import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_ColumnSystems_Pf_key3Ord
import Theorems.hex_8a.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Pf_third_key_of_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : CoarseMultiplicityBoundAtIdentity := third_key_of_order key3Ord
end Formalism.MainNotions.ColumnSystems.Pf
