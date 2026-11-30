-- Prove2me | solution 1 for GlobalTheory.T.parameter_function_eq_zero_of_composable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:34:23.930519+00:00
-- url     : https://prove2.me/submissions/13d8d520-b897-4ebe-a05e-835fc419b1c4

import Mathlib
import Definitions.hex_2e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterFunctionEqZeroOfComposable
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_98.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterFunctionEqZeroOfComposableStatement
import Theorems.hex_fe.hex_cf.Thm_GlobalTheory_AnPer_Charts_eq_zero_of_cst_composable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → ∀ (l m : Λ) (p : Hol F.V), (∀ (k k' k'' : K.K), K.le l k' k → K.le m k'' k' → K.cst k'' p = 0) → p = 0 := by
  first | exact @GlobalTheory.AnPer.Charts.eq_zero_of_cst_composable | exact GlobalTheory.AnPer.Charts.eq_zero_of_cst_composable | (intros; apply GlobalTheory.AnPer.Charts.eq_zero_of_cst_composable <;> assumption)
end _root_.GlobalTheory.T
