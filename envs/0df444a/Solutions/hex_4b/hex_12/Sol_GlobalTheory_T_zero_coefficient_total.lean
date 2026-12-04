-- Prove2me | solution 1 for GlobalTheory.T.zero_coefficient_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:07:02.433628+00:00
-- url     : https://prove2.me/submissions/b16020a9-9ed3-4f15-aa66-9c2c69fbebcf

import Mathlib
import Definitions.hex_14.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroCoefficientTotal
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_14.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroCoefficientTotalStatement
import Theorems.hex_7b.hex_b9.Thm_GlobalTheory_CompanionTheory_ThTot_zeroTotal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ZeroTotal := by
  first | exact @GlobalTheory.CompanionTheory.ThTot.zeroTotal | exact GlobalTheory.CompanionTheory.ThTot.zeroTotal | (intros; apply GlobalTheory.CompanionTheory.ThTot.zeroTotal <;> assumption)
end _root_.GlobalTheory.T
