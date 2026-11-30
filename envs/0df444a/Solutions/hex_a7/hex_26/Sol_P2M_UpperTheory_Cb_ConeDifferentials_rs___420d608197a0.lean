-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_rs___420d608197a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:50.241791+00:00
-- url     : https://prove2.me/submissions/1fe96c1f-9f35-465f-9e20-99e115682db8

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W)
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {n : ℕ} (s : Sx (hoc Z) (n+1) T) (i : Fin (n+2)) :
    rs Z f (((hoc Z).δ i).app T s) = ((hoc Z).δ i).app W (rs Z f s) := by
  exact (FunctorToTypes.naturality ((hoc Z).δ i) f s).symm
end UpperTheory.Cb.ConeDifferentials
