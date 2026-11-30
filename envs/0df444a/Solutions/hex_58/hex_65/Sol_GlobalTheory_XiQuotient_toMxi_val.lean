-- Prove2me | solution 1 for GlobalTheory.XiQuotient.toMxi_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:54:18.341793+00:00
-- url     : https://prove2.me/submissions/9e1ea6b2-6434-4cc5-9e8c-90c6d55fff7d

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.XiQuotient
theorem _root_.solution (a : ℤ) (x : Ainf l) :
    (toMxi AI a x : WCb l) = ((xiU AI ^ a : (WCb l)ˣ) : WCb l) * inclW l x := rfl
end GlobalTheory.XiQuotient
