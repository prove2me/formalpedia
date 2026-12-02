-- Prove2me | solution 1 for GlobalTheory.T.exists_simplicialCochain_representing_class_acyclicLevels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:10.631144+00:00
-- url     : https://prove2.me/submissions/61d87603-49fa-4608-83ff-c7715d478738

import Mathlib
import Definitions.hex_63.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimplicialCochainRepresentingClassAcyclicL
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_d9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimplicialCochainRepresentingClassAcyclicLStatement
import Theorems.hex_65.hex_fc.Thm_GlobalTheory_EtC_leray_surj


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (E : Spc) (n : ℕ), (∀ k m : ℕ, 0 < m → k + m = n → ∀ y : H R (disc.obj (E.obj (op (SimplexCategory.mk (k))))) F m, y = 0) → ∀ x : H R E F n, ∃ s : (free R).obj (E.obj (op (SimplexCategory.mk (n)))) ⟶ F, cobd s = 0 ∧ IsCls s x := by
  first | (exact @GlobalTheory.EtC.leray_surj) | (exact GlobalTheory.EtC.leray_surj) | (intros; apply GlobalTheory.EtC.leray_surj <;> assumption)
end _root_.GlobalTheory.T
