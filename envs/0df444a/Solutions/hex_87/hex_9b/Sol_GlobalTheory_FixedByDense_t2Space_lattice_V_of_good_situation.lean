-- Prove2me | solution 1 for GlobalTheory.FixedByDense.t2Space_lattice_V_of_good_situation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:42.105284+00:00
-- url     : https://prove2.me/submissions/85b740ed-0cbc-4a63-b447-b58b82c939c8

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_0f.hex_c6.Thm_P2M_GlobalTheory_FixedByDense_t2Space_locLat_V__78f804826921

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]
attribute [local instance] GlobalTheory.FixedByDense.contMulLL
attribute [local instance] GlobalTheory.FixedByDense.contAddLL
namespace GlobalTheory.FixedByDense
theorem _root_.solution (LT : LocTheory) (HW : HWOf LT) (AI : LocAinf l (LT l)) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (T : LocLat (sit LT HW l AI K s LL h).G (sit LT HW l AI K s LL h).Qp
      (sit LT HW l AI K s LL h).LL (sit LT HW l AI K s LL h).O) : T2Space T.V :=
  t2Space_locLat_V' (G := ↥(GK K)) LL T
end GlobalTheory.FixedByDense
