-- Prove2me | solution 1 for GlobalTheory.T.exists_representable_cech_level_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:33.121816+00:00
-- url     : https://prove2.me/submissions/0e35cfdc-825f-4eeb-a5f2-e4b4b0313d86

import Mathlib
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentable
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Theorems.hex_b3.hex_ce.Thm_GlobalTheory_EtC_cech_level_representable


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
theorem _root_.solution : ∀ (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange] [P.IsMultiplicative] (V W : Scheme.{0}) (f : V ⟶ W), P f → ∀ k : SimplexCategoryᵒᵖ, ∃ (Z : Scheme.{0}) (π : Z ⟶ V) (e : yoneda.obj Z ≅ (cech f).obj k), P π ∧ e.hom ≫ (cechAug f).app k = yoneda.map (π ≫ f) := by
  first | (exact @GlobalTheory.EtC.cech_level_representable) | (exact GlobalTheory.EtC.cech_level_representable) | (intros; apply GlobalTheory.EtC.cech_level_representable  <;> assumption)
end _root_.GlobalTheory.T
