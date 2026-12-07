-- Prove2me | solution 1 for GlobalTheory.T.fundamentalLemmaLattice_degreeOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:26:02.671037+00:00
-- url     : https://prove2.me/submissions/adb60080-4853-4dcb-a1ce-d9dde4ff908a

import Mathlib
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeDegreeOne
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_29.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeDegreeOneStatement
import Theorems.hex_e0.hex_6d.Thm_GlobalTheory_PMon_FLOne_flAt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FLAt 1 := by
  first | exact @GlobalTheory.PMon.FLOne.flAt_one | exact GlobalTheory.PMon.FLOne.flAt_one | (intros; apply GlobalTheory.PMon.FLOne.flAt_one <;> assumption)
end _root_.GlobalTheory.T
