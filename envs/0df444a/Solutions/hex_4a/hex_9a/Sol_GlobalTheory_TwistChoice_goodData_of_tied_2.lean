-- Prove2me | solution 2 for GlobalTheory.TwistChoice.goodData_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:12.574768+00:00
-- url     : https://prove2.me/submissions/59eb02f9-4716-4f5b-912c-fa5c9951e94e

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_52.hex_07.Thm_GlobalTheory_TwistChoice_readsAt_of_tie
import Theorems.hex_71.hex_3c.Thm_GlobalTheory_TwistChoice_readElsewhere_of_tie
import Theorems.hex_16.hex_c7.Thm_GlobalTheory_TwistChoice_rankTie_of_choice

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
theorem _root_.solution {C : NChoice D} {I : TwIn D} (ht : NChTie D C) (h : TwConjAt D C) (h' : TwGoodAt D C I) :
    GoodData I (fun w => NChoicePack C w.1) C.sd ∧ Records C (fun w => NChoicePack C w.1) C.sd ∧ ReadElsewhere D ∧
      ∀ w : TwPl D, RankTie (NChoicePack C w.1) (C.sd w.1) w.1 :=
  ⟨fun w => ⟨readsAt_of_tie ht w.1, (h w.1 w.2).1, (h w.1 w.2).2, h' w.1 w.2⟩, fun _ => ⟨rfl, rfl⟩,
    readElsewhere_of_tie ht, rankTie_of_choice C⟩
end GlobalTheory.TwistChoice
