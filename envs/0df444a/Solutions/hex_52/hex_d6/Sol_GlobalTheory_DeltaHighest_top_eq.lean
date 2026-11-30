-- Prove2me | solution 1 for GlobalTheory.DeltaHighest.top_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:57.583616+00:00
-- url     : https://prove2.me/submissions/db5bfedc-d787-4e09-9237-fa1ecebb4199

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_e8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaMemHighestWeightSecond
import Theorems.hex_e7.hex_40.Thm_GlobalTheory_DeltaHighest_partition_row_difference_eq_extendByZero_difference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
open GlobalTheory GlobalTheory.DeltaHighest
variable (p q n : ℕ)
namespace GlobalTheory.DeltaHighest
theorem _root_.solution (h : p ≤ n) (a : Fin p → ℕ) :
    minorProd a (zPlus p q n) (topRows h) = leadProd h a (vp p q n) := by
  unfold minorProd leadProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [partition_row_difference_eq_extendByZero_difference]
  rfl
end GlobalTheory.DeltaHighest
