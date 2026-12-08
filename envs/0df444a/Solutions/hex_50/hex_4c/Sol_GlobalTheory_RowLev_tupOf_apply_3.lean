-- Prove2me | solution 3 for GlobalTheory.RowLev.tupOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:56.2965+00:00
-- url     : https://prove2.me/submissions/a771ad84-ed02-459d-95e0-42bba0753e00

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
attribute [local instance] GlobalTheory.RowLev.factTypePrime
attribute [local instance] GlobalTheory.RowLev.neZeroTypePrime
variable {D}
theorem solution (a : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), (Fin D.R.r → ZMod (D.host.g kv.1))) (k : Fin 2)
    (v : D.nd.PlG k) : tupOf D a k v = Formalism.CyclotomicNorms.monicOf (a ⟨k, v⟩) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold tupOf; try unfold Formalism.CyclotomicNorms.monicOf; first | rfl | simp_all | ring | omega | grind | aesop)
