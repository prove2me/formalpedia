-- Prove2me | solution 1 for GlobalTheory.T.continuity_cofiltered_limit_represented_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:29.526505+00:00
-- url     : https://prove2.me/submissions/bbf127b0-8e7f-4dc5-b14f-10197c47b277

import Mathlib
import Definitions.hex_6e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffine
import Mathlib
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffineStatement
import Theorems.hex_7e.hex_4d.Thm_GlobalTheory_contCone_of_represented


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (D : I ⥤ PSh) (c : Cone D), IsLimit c → (∀ i, ∃ Z : Scheme.{0}, IsAffine Z ∧ Nonempty (yoneda.obj Z ≅ D.obj i)) → (∃ Z : Scheme.{0}, Nonempty (yoneda.obj Z ≅ c.pt)) → ContCone R F (disc.mapCone c) := by
  first
  | exact @GlobalTheory.contCone_of_represented
  | exact GlobalTheory.contCone_of_represented
  | (intros; apply GlobalTheory.contCone_of_represented <;> assumption)
end _root_.GlobalTheory.T
