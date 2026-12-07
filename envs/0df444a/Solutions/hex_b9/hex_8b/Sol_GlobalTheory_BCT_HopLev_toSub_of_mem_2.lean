-- Prove2me | solution 2 for GlobalTheory.BCT.HopLev.toSub_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:54:54.676145+00:00
-- url     : https://prove2.me/submissions/89e19b69-1ec5-4082-b2a6-9221e412c270

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_c5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteAdelicUnitaryComponentMemIntegra
import Definitions.hex_9a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeOperatorLevelIndicatorEqInvIndex
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a1.hex_e8.Thm_GlobalTheory_BCT_SplitLevels_toSub_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.HopLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution {G : Type} [Group G] (H : Subgroup G) {g : G} (h : g ∈ H) : toSub H g = ⟨g, h⟩ := by
  first
  | exact (GlobalTheory.BCT.SplitLevels.toSub_of_mem H g h)
  | (intros; exact (GlobalTheory.BCT.SplitLevels.toSub_of_mem H g h))
  | (apply GlobalTheory.BCT.SplitLevels.toSub_of_mem <;> first | assumption | infer_instance)
