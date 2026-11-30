-- Prove2me | solution 1 for Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.oneInj_sit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:22:14.281797+00:00
-- url     : https://prove2.me/submissions/b126943d-61c0-4d87-9c5b-e71b3936f1ed

import Mathlib
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Theorems.hex_31.hex_f7.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_oneT_inj_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
theorem _root_.solution (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) : OneInj (sit LT HW l AI K s LL h) :=
  fun T => oneT_inj_gen (G := ↥(GK K)) LL T
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
