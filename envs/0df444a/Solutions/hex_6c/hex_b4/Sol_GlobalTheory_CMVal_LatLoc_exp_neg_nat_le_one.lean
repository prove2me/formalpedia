-- Prove2me | solution 1 for GlobalTheory.CMVal.LatLoc.exp_neg_nat_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:23:59.809667+00:00
-- url     : https://prove2.me/submissions/eb301d28-0ea7-47ec-867a-d654836f3a4b

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatLoc
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.LatLoc
theorem _root_.solution (k : ℕ) : WithZero.exp (-(k : ℤ)) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
end GlobalTheory.CMVal.LatLoc
