-- Prove2me | solution 1 for GlobalTheory.PlaceProj.mm_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:43.862252+00:00
-- url     : https://prove2.me/submissions/34dcf969-156a-409c-82fd-f34b2a567c13

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_08.hex_69.Thm_GlobalTheory_PlaceProj_mm_of_ge_one
import Theorems.hex_68.hex_77.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.PlaceProj
theorem _root_.solution : V.MM (V.l : C) := mm_of_ge_one VF.ge_l
end GlobalTheory.PlaceProj
