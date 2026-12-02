-- Prove2me | solution 1 for GlobalTheory.T.bijective_HC_component_eval_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:54.291562+00:00
-- url     : https://prove2.me/submissions/6958cc58-89f6-44ae-9d96-a8add19b84d9

import Mathlib
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijectiveStatement
import Theorems.hex_bc.hex_36.Thm_GlobalTheory_EtC_HCTerms_HC_X_bijective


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (n : ℤ), ∃ π : ∀ k : ℕ, (HC R F ⋙ HomologicalComplex.eval _ _ n) ⟶ ((evaluation _ PSh).obj (op (SimplexCategory.mk (k)))).op ⋙ (free R).op ⋙ preadditiveYoneda.obj ((res R F).X (n - k)), ∀ E : Spcᵒᵖ, Function.Bijective (fun (x : ((HC R F).obj E).X n) (k : ℕ) => (π k).app E x) := by
  first | (exact @GlobalTheory.EtC.HCTerms.HC_X_bijective) | (exact GlobalTheory.EtC.HCTerms.HC_X_bijective) | (intros; apply GlobalTheory.EtC.HCTerms.HC_X_bijective  <;> assumption)
end _root_.GlobalTheory.T
