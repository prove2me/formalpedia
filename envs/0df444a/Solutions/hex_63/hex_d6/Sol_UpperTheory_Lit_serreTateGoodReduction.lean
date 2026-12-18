-- Prove2me | solution 1 for UpperTheory.Lit.serreTateGoodReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:40:05.458418+00:00
-- url     : https://prove2.me/submissions/32530232-f3ea-4783-b9e4-b3f2d950c3c0

import Mathlib
import Definitions.hex_84.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_NeronOggShafarevich
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_CMGood
import Definitions.hex_5e.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_SerreTate
import Theorems.hex_84.hex_8b.Thm_UpperTheory_Lit_neronOggShafarevich
import Theorems.hex_07.hex_24.Thm_UpperTheory_Lit_potentialGoodReduction
import Theorems.hex_42.hex_70.Thm_UpperTheory_Lit_cmPotentialGoodReduction
import Theorems.hex_91.hex_53.Thm_UpperTheory_Lit_Nos_Nos_neronOggShafarevich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Published.SerreTateGoodReductionSt :=
  ⟨neronOggShafarevich, potentialGoodReduction, cmPotentialGoodReduction⟩
end UpperTheory.Lit
