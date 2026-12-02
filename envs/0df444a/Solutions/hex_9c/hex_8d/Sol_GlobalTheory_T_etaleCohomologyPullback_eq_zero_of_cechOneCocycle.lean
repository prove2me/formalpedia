-- Prove2me | solution 1 for GlobalTheory.T.etaleCohomologyPullback_eq_zero_of_cechOneCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:07:12.156473+00:00
-- url     : https://prove2.me/submissions/b0f8c282-b957-49dd-9685-c4a929b4147f

import Mathlib
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_a5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycleStatement
import Theorems.hex_50.hex_85.Thm_GlobalTheory_CechOne_pull_sch_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) {Y X : Scheme.{0}} (f : Y ⟶ X) (s : (free R).obj ((cech f).obj (op ⦋1⦌)) ⟶ F), cobd s = 0 → ∀ x : H R (sch.obj X) F ((1 : ℕ) : ℤ), IsCls s (pull R (cechAug f) F ((1 : ℕ) : ℤ) x) → pull R (sch.map f) F ((1 : ℕ) : ℤ) x = 0 := by
  first | (exact @GlobalTheory.CechOne.pull_sch_eq_zero) | (exact GlobalTheory.CechOne.pull_sch_eq_zero) | (intros; apply GlobalTheory.CechOne.pull_sch_eq_zero  <;> assumption)
end _root_.GlobalTheory.T
