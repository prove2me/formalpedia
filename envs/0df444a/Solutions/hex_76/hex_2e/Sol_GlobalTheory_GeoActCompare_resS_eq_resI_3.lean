-- Prove2me | solution 3 for GlobalTheory.GeoActCompare.resS_eq_resI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:14.546485+00:00
-- url     : https://prove2.me/submissions/0f555574-a593-4f7b-a3e5-05888b0a47c5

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold resS; try unfold resI; try unfold w.asIdeal; first | rfl | ring | abel | norm_num | simp_all | grind)
