-- Prove2me | solution 1 for GlobalTheory.T.mappingCone_isKInjective_bijective_hypercohomology_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:43:34.536911+00:00
-- url     : https://prove2.me/submissions/d4431a89-db9a-4fe6-896f-4a9aeec4b84d

import Mathlib
import Definitions.hex_1b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeIsKInjectiveBijectiveHypercohomologyI
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_81.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeIsKInjectiveBijectiveHypercohomologyIStatement
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_EtC_cone_kinj_and_bijective_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {D C : Cx R} (f : D ⟶ C) (m : ℤ), D.IsStrictlyGE m → C.IsStrictlyGE m → (∀ n, CategoryTheory.Injective (D.X n)) → (∀ n, CategoryTheory.Injective (C.X n)) → (mappingCone f).IsKInjective ∧ ∀ K : Cx R, ((∀ n, Function.Bijective (cpush K f n)) ↔ ∀ n, Subsingleton (CohomologyClass K (mappingCone f) n)) := by
  first | (exact @GlobalTheory.EtC.cone_kinj_and_bijective_iff) | (exact GlobalTheory.EtC.cone_kinj_and_bijective_iff) | (intros; apply GlobalTheory.EtC.cone_kinj_and_bijective_iff  <;> assumption)
end _root_.GlobalTheory.T
