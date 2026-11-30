-- Prove2me | solution 1 for GlobalTheory.ExtDict.extension_rule_stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:08:18.598695+00:00
-- url     : https://prove2.me/submissions/18d526a0-c316-450a-90c4-55d7d1e972e1

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_d2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DictKFree
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionRuleStmt
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_ExtDict_extension_rule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
namespace GlobalTheory.ExtDict
theorem _root_.solution :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), InvariantsGenerators.HerrExtensionEtaleTheorem D HW F :=
  fun D HW F _ => extension_rule D HW F
end GlobalTheory.ExtDict
