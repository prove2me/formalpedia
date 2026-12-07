-- Prove2me | solution 2 for GlobalTheory.GeoActCompare.resS_eq_resI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:34.906918+00:00
-- url     : https://prove2.me/submissions/1df76ffb-024b-4036-b336-ee6f0a9b9fb7

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}
theorem solution (w : Pl E) : resS F w = resI F w.asIdeal w.ne_bot := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
