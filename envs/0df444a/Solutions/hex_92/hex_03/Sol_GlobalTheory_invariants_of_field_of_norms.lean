-- Prove2me | solution 1 for GlobalTheory.invariants_of_field_of_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:59:55.268501+00:00
-- url     : https://prove2.me/submissions/e8737abc-6822-450f-8429-d70b81f2784d

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_FixedByDense_genFix_sit
import Theorems.hex_0b.hex_69.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_invariants_iso_of_generators
import Theorems.hex_9c.hex_0c.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_oneInj_sit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.InvariantsGenerators.H0InvariantsTheorem D HW F :=
  fun D HW F => Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.invariants_iso_of_generators D HW F
    (fun l _ K LL hA => Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.oneInj_sit D.loc HW (D.locA l) K 1 LL hA.2.2)
    (fun l _ K LL hA => FixedByDense.genFix_sit D.loc HW (D.locA l) K LL hA.2.1 hA.2.2)
end GlobalTheory
