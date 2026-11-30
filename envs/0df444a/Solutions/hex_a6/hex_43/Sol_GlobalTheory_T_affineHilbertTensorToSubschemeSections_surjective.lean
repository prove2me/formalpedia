-- Prove2me | solution 1 for GlobalTheory.T.affineHilbertTensorToSubschemeSections_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:21:53.263806+00:00
-- url     : https://prove2.me/submissions/317d0e19-e03e-48f3-93de-a672caf134f4

import Mathlib
import Definitions.hex_e7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertTensorToSubschemeSectionsSurjective
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_53.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertTensorToSubschemeSectionsSurjectiveStatement
import Theorems.hex_16.hex_3a.Thm_GlobalTheory_HilbAff_kappa_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A)) (I : (pullback (GlobalTheory.HilbAff.str A B) g).IdealSheafData) (U : T.affineOpens), Function.Surjective (GlobalTheory.HilbAff.kappa A B g I U) := by
  first | (exact @GlobalTheory.HilbAff.kappa_surjective) | (exact GlobalTheory.HilbAff.kappa_surjective) | (intros; apply GlobalTheory.HilbAff.kappa_surjective  <;> assumption)
end _root_.GlobalTheory.T
