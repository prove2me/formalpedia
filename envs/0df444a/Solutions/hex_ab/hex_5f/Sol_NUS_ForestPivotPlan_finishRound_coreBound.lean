-- Prove2me | solution 1 for NUS.ForestPivotPlan.finishRound_coreBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:56.451785+00:00
-- url     : https://prove2.me/submissions/3a3092b6-8906-4f07-82c8-81098d9b4c05

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_10.hex_27.Thm_NUS_CompressionState_promote_coreBound

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) (L : ℕ) {M : ℤ}
    (hM : plan.contract.CoreBound M) : plan.finishRound L |>.CoreBound (M + 1) := by
  exact plan.contract.promote_coreBound _ hM
end NUS.ForestPivotPlan
