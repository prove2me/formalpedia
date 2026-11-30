-- Prove2me | solution 1 for GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_lowest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:18:10.16178+00:00
-- url     : https://prove2.me/submissions/c5392797-8ba5-4fc8-9fda-c56b2dd46e61

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfOfIsDS
import Definitions.hex_94.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfLowest
import Theorems.hex_a8.hex_f7.Thm_GlobalTheory_LowestVectorDegree_isFdeg_fdegOf_of_isDS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.LowestVectorDegree
namespace GlobalTheory.LowestVectorDegree
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (v : InfinitePlace X.B.I.F),
    IsFdeg (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v)
      (fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v)) :=
  fun _ X v => isFdeg_fdegOf_of_isDS (X.ds v) (X.low v).1
end GlobalTheory.LowestVectorDegree
