-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.aug_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:56.036494+00:00
-- url     : https://prove2.me/submissions/5bed4029-1c8e-4bb3-9fcc-c48c4e681af8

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
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {E E' : Spc} (g : E ⟶ E') (n : ℕ) (T : Scheme.{0}ᵒᵖ) (s : Sx E n T) :
    ((((chainsP R).map g).f n).app T).hom (gen E n T s) = gen E' n T (((g.app _).app T) s) :=
  Finsupp.mapDomain_single
end UpperTheory.Cb.ConeDifferentials
