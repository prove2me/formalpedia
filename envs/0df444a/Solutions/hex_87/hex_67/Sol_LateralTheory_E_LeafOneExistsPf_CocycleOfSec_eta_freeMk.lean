-- Prove2me | solution 1 for LateralTheory.E.LeafOneExistsPf.CocycleOfSec.eta_freeMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:52:29.287456+00:00
-- url     : https://prove2.me/submissions/1e2bfe91-f942-403f-bf39-6f5bbc01bc28

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneExistsPf LateralTheory.E.LeafOneExistsPf.CocycleOfSec
namespace LateralTheory.E.LeafOneExistsPf.CocycleOfSec
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) (U : Scheme.{0}) (x : Sx E 0 U) :
    ((eta R F E s hs).app (op U)).hom (ModuleCat.freeMk (ULift.up x)) = s U ⟨x⟩ := by
  erw [ModuleCat.freeDesc_apply]
  rfl
end LateralTheory.E.LeafOneExistsPf.CocycleOfSec
