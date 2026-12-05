-- Prove2me | solution 1 for GlobalTheory.TwistChoice.readElsewhere_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:41:54.157524+00:00
-- url     : https://prove2.me/submissions/cc88d78a-4017-452a-8eb2-f8f831e26278

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_52.hex_07.Thm_GlobalTheory_TwistChoice_readsAt_of_tie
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
theorem solution {C : NChoice D} (h : NChTie D C) : ReadElsewhere D := by
  exact fun w _ => ⟨_, _, readsAt_of_tie h w⟩
