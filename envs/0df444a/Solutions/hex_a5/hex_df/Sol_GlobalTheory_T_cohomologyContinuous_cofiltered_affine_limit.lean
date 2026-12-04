-- Prove2me | solution 1 for GlobalTheory.T.cohomologyContinuous_cofiltered_affine_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:06:44.160333+00:00
-- url     : https://prove2.me/submissions/0ca8faf0-6fc6-4748-840c-7f819720a0bd

import Mathlib
import Definitions.hex_95.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousCofilteredAffineLimit
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_54.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousCofilteredAffineLimitStatement
import Theorems.hex_b9.hex_94.Thm_GlobalTheory_EtC_contCone_of_affine_limit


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Scheme.{0}) (c : Cone G), IsLimit c → (∀ i, IsAffine (G.obj i)) → ContCone R F (sch.mapCone c) := by
  first
  | exact @GlobalTheory.EtC.contCone_of_affine_limit
  | exact GlobalTheory.EtC.contCone_of_affine_limit
  | (intros; apply GlobalTheory.EtC.contCone_of_affine_limit <;> assumption)
end _root_.GlobalTheory.T
