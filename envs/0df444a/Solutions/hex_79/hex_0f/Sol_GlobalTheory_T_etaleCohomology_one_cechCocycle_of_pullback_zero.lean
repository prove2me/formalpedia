-- Prove2me | solution 1 for GlobalTheory.T.etaleCohomology_one_cechCocycle_of_pullback_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:43:01.385353+00:00
-- url     : https://prove2.me/submissions/40d8b490-f8e9-4eea-b627-7b1b67dc306e

import Mathlib
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZero
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Theorems.hex_de.hex_a2.Thm_GlobalTheory_EtC_LerayOne_cech_cocycle_of_pull_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (Y X : Scheme.{0}) (f : Y ⟶ X) (x : H R (sch.obj X) F 1), pull R (sch.map f) F 1 x = 0 → ∃ s : (free R).obj ((cech f).obj (op (SimplexCategory.mk (1)))) ⟶ F, cobd s = 0 ∧ IsCls s (pull R (cechAug f) F 1 x) := by
  first | exact @GlobalTheory.EtC.LerayOne.cech_cocycle_of_pull_eq_zero | exact GlobalTheory.EtC.LerayOne.cech_cocycle_of_pull_eq_zero | (intros; apply GlobalTheory.EtC.LerayOne.cech_cocycle_of_pull_eq_zero <;> assumption)
end _root_.GlobalTheory.T
