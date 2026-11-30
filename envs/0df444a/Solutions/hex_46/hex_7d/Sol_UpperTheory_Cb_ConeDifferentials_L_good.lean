-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.L_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:56.140134+00:00
-- url     : https://prove2.me/submissions/77702934-21b1-467a-8c20-c225a58145cb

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
theorem _root_.solution (R : Type) [CommRing R] {n : ℕ} {s : Sx (hoc Z) n T} (h : Good Z f π e s) :
    L Z f π e R n s = gen (hoc Z) (n+1) W (cone Z (rs Z f s) (e (π n s)) h.some) := dif_pos h
end UpperTheory.Cb.ConeDifferentials
