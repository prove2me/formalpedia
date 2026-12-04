-- Prove2me | solution 1 for GlobalTheory.TwistChoice.tied_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:17.999502+00:00
-- url     : https://prove2.me/submissions/aea87a7c-8930-4e49-b6e5-97d2ba46024c

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {C C' : NChoice D} (h : NChTie D C) (h' : NChTie D C') (a : D.nd.Loc) :
    C.twI (D.nd.w a) = C'.twI (D.nd.w a) ∧ C.sd (D.nd.w a) = C'.sd (D.nd.w a) ∧ C.Q (D.nd.w a) = C'.Q (D.nd.w a) :=
  ⟨(h.twOf_eq a).symm.trans (h'.twOf_eq a), (h.twSide_eq a).symm.trans (h'.twSide_eq a), (h.Q_eq a).symm.trans (h'.Q_eq a)⟩
end GlobalTheory.TwistChoice
