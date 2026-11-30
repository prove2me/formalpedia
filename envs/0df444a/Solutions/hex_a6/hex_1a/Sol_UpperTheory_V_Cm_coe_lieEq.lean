-- Prove2me | solution 1 for UpperTheory.V.Cm.coe_lieEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:17:50.710956+00:00
-- url     : https://prove2.me/submissions/21b59ecf-7879-4aa3-b0a9-0bfcf9acba04

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Cm
theorem _root_.solution (X : Lie E a) : (lieEq E a X : ArchMatrix E a) = matEq E a (Matrix.of X) := rfl
end UpperTheory.V.Cm
