-- Prove2me | solution 1 for LateralTheory.E.LeafNatCupPf.pull_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:26.827493+00:00
-- url     : https://prove2.me/submissions/c8893253-c94d-4750-ab39-f1826e922d53

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_63.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatCupPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatCupPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafNatCupPf
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') (F : Shv R) (n : ℤ) (z : Cocycle ((chains R).obj E') (res R F) n) :
    pull R f F n (CohomologyClass.mk z) = CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R).map f)) z (zero_add n)) :=
  rfl
end LateralTheory.E.LeafNatCupPf
