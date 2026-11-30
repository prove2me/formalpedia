-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:04.325199+00:00
-- url     : https://prove2.me/submissions/e8ca0f42-3ff8-4558-a511-5f4599862fed

import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Theorems.hex_6c.hex_c5.Thm_Formalism_MainNotions_G_ColumnFamilies_restOne_of
import Theorems.hex_a3.hex_1e.Thm_Formalism_MainNotions_G_ColumnFamilies_restSplit
import Theorems.hex_4a.hex_d5.Thm_Formalism_MainNotions_G_ColumnFamilies_restTop
import Theorems.hex_44.hex_e4.Thm_Formalism_MainNotions_G_ColumnFamilies_restWord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestOne := restOne_of restWord restTop restSplit
end Formalism.MainNotions.G.ColumnFamilies
