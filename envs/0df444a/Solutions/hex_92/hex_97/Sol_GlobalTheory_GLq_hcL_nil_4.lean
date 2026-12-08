-- Prove2me | solution 4 for GlobalTheory.GLq.hcL_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:43.078168+00:00
-- url     : https://prove2.me/submissions/aacb414b-0957-4b91-b9f0-4c67fc110d8d

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq
open Polynomial Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem solution (n : ℕ) : hcL ([] : List (Pc g)) n = fun _ => 1 := by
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
