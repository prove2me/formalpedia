-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.sx_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:32.003139+00:00
-- url     : https://prove2.me/submissions/0d3e2922-207b-45eb-bf8b-bea97d3db761

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {n : ℕ} {T : Scheme.{0}ᵒᵖ} (x y : Sx (hoc Z) n T)
    (h : ∀ k, (ch Z x).obj k = (ch Z y).obj k) : x = y := by
  have ht : Quiver.IsThin (Z.flip.obj T).Elements := inferInstance
  exact ComposableArrows.ext (F := ch Z x) (G := ch Z y) h (fun _ _ => (ht _ _).elim _ _)
end UpperTheory.Cb.ConeDifferentials
