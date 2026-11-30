-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.Lh_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:29.385502+00:00
-- url     : https://prove2.me/submissions/7840e28c-d4b8-409b-afac-39ee92376f4c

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
theorem _root_.solution (R : Type) [CommRing R] (n : ℕ) (s : Sx (hoc Z) n T) : Lh Z f π e R n (gen (hoc Z) n T s) = L Z f π e R n s := by
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
end UpperTheory.Cb.ConeDifferentials
