-- Prove2me | solution 2 for GlobalTheory.T.nonempty_groupAlgebraCentreLatticeAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:09:26.039371+00:00
-- url     : https://prove2.me/submissions/b70cd8de-5e96-47ff-916f-3a119dd1dace

import Mathlib
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeAction
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_dc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyGroupAlgebraCentreLatticeActionStatement
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_CenOAct_cenO_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, (∀ i, Nonempty (Sec D i)) → ZLStable D → CenInt D → OnMtPreservesTypeV D → Nonempty (CenO D) := by
  first | exact @GlobalTheory.CenOAct.cenO_nonempty | exact GlobalTheory.CenOAct.cenO_nonempty | (intros; apply GlobalTheory.CenOAct.cenO_nonempty <;> assumption)
end _root_.GlobalTheory.T
