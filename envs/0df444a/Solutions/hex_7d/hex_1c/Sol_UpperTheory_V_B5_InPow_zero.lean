-- Prove2me | solution 1 for UpperTheory.V.B5.InPow.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:20:16.280912+00:00
-- url     : https://prove2.me/submissions/c6ec3fda-013c-457c-b4a7-f844d289f19d

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.B5.dirOf_unit

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
namespace UpperTheory.V.B5
namespace InPow
theorem _root_.solution (l : ℕ) [Fact l.Prime] (t : ℕ) : InPow l t 0 := by
  simp [InPow]
end InPow
end UpperTheory.V.B5
