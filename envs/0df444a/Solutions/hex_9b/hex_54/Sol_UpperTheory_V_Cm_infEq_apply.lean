-- Prove2me | solution 1 for UpperTheory.V.Cm.infEq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:04:13.334875+00:00
-- url     : https://prove2.me/submissions/80a24342-da43-46e5-ac5b-cc3740ccb403

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
variable {E}
omit [NumberField E]
namespace UpperTheory.V.Cm
theorem _root_.solution (x : Cinf E) (w : InfinitePlace E) :
    infEq E x w = (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (x w) := rfl
end UpperTheory.V.Cm
