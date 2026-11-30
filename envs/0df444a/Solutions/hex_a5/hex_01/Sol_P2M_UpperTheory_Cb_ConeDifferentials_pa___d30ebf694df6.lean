-- Prove2me | solution 1 for P2M_UpperTheory_Cb_ConeDifferentials_pa___d30ebf694df6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:09.827022+00:00
-- url     : https://prove2.me/submissions/085e2909-c9fb-4caa-8b0e-620bf9f1a71d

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
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W) {R : Type} [CommRing R]
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {P : PSh} (a : hoc Z ⟶ disc.obj P) (T : Scheme.{0}ᵒᵖ) (n : ℕ) (s : Sx (hoc Z) (n+1) T) (i : Fin (n+2)) :
    pa Z a T n (((hoc Z).δ i).app T s) = pa Z a T (n+1) s :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality (SimplexCategory.δ i).op) T) s
end UpperTheory.Cb.ConeDifferentials
