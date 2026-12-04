-- Prove2me | solution 1 for GlobalTheory.T.continuity_baseChange_affine_cofiltered_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:00.500848+00:00
-- url     : https://prove2.me/submissions/b28f68e4-a4f2-4537-b356-ad1a1ffebdfa

import Mathlib
import Definitions.hex_75.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityBaseChangeAffineCofilteredLimit
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_81.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityBaseChangeAffineCofilteredLimitStatement
import Theorems.hex_28.hex_a1.Thm_GlobalTheory_EtC_contCone_bc_affine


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (S : Scheme.{0}) (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), IsLimit c → (∀ i, IsAffineHom (G.obj i).hom) → ∀ (W : Scheme.{0}) (r : W ⟶ S), IsAffine W → ContCone R F ((bc (sch.map r)).mapCone c) := by
  first
  | exact @GlobalTheory.EtC.contCone_bc_affine
  | exact GlobalTheory.EtC.contCone_bc_affine
  | (intros; apply GlobalTheory.EtC.contCone_bc_affine <;> assumption)
end _root_.GlobalTheory.T
