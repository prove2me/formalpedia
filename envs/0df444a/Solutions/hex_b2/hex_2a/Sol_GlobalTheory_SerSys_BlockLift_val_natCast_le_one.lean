-- Prove2me | solution 1 for GlobalTheory.SerSys.BlockLift.val_natCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:49:41.573422+00:00
-- url     : https://prove2.me/submissions/2ba52f90-a603-47ef-b664-b8c881351a19

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockLiftActionOnPrincipalCongruenceFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.BlockLift
open ValuativeRel Formalism.MainNotions.ArithmeticCylinders
variable {g : ℕ} [Fact g.Prime] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
theorem solution (c : ℕ) : valuation F (c : F) ≤ 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    push_cast
    exact (valuation F).map_add_le ih (by simp)
