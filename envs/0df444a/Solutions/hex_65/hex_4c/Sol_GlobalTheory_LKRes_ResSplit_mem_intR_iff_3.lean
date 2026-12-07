-- Prove2me | solution 3 for GlobalTheory.LKRes.ResSplit.mem_intR_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:11:41.312627+00:00
-- url     : https://prove2.me/submissions/96d16839-2eff-4c25-9949-a3d84a3cdf23

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Definitions.hex_ef.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasisStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcdStatement
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsBoundedRootsUnityStatement
import Definitions.hex_47.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcdStatement
import Definitions.hex_a9.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
theorem solution (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ)
    (x : Kn p K n) : x ∈ GlobalTheory.LKLoc.intR p K n ↔ ‖(x : PadicAlgCl p)‖ ≤ 1 := by 
  exact Iff.rfl
