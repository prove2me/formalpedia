-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.exponent_recursion_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:31:12.810134+00:00
-- url     : https://prove2.me/submissions/ca4ffb79-dba8-4313-8f28-f29c08262397

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_49.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExponentRecursionOfDimension
import Definitions.hex_22.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExponentRecursionHolds
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ea.hex_51.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_exponent_recursion_of_dimension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : ExpansionFormHypothesis := fun D HW F Cm _ _ _ hA hd hr =>
  CrystallineExponents.exponent_recursion_of_dimension D HW F Cm hA.1 hA.2.2.2.2.2.2.2.2.2.2.1 fun l _ K LL hG T hT c τ =>
    ((hr l K LL hG T hT c).trans (hd l K LL ⟨1, hG⟩ T hT τ).symm).le
end Formalism.MainNotions.N.Ln34
