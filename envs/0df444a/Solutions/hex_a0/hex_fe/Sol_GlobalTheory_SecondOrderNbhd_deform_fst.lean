-- Prove2me | solution 1 for GlobalTheory.SecondOrderNbhd.deform_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:20.410131+00:00
-- url     : https://prove2.me/submissions/0ed1463a-afd0-4024-93bd-3aeb851935ea

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondOrderNbhdCommutingDerivations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TopologicalSpace CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts
open GlobalTheory GlobalTheory.SecondOrderNbhd
open TrivSqZeroExt
namespace GlobalTheory.SecondOrderNbhd
theorem _root_.solution {O R : Type} [CommRing O] [Algebra ℂ O] [CommRing R]
    (D : Derivation ℂ O O) (f : O →+* R) (x : O) : (deform D f x).fst = f x := by
  simp [deform]
end GlobalTheory.SecondOrderNbhd
