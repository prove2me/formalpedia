-- Prove2me | solution 1 for GlobalTheory.RowLev.ES_mem_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:37.144182+00:00
-- url     : https://prove2.me/submissions/15f0ff9e-a267-49a1-b944-d221f84a98d5

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_RowLev_ES_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
attribute [local instance] GlobalTheory.RowLev.factTypePrime
attribute [local instance] GlobalTheory.RowLev.neZeroTypePrime
variable {D}
namespace GlobalTheory.RowLev
theorem _root_.solution (S : Set (Tup2 D)) : ES D S ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) :=
  Subalgebra.mem_center_iff.2 fun a => (ES_comm S a).symm
end GlobalTheory.RowLev
