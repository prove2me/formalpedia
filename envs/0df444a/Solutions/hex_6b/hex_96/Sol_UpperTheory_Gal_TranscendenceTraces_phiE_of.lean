-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.phiE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:48.142995+00:00
-- url     : https://prove2.me/submissions/aba541f7-790e-47f3-a310-cba9ccb608a6

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_59.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes
import Theorems.hex_d5.hex_32.Thm_UpperTheory_Gal_TranscendenceTraces_phiE_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution (G : Shv R) {U : Scheme.{0}} (u : U ⟶ S) (a : Sec G (pullback p u)) :
    (phiE p G).app (Sq.of p u) a = phiSec p G U (inc p G u a) := by
  refine (phiE_app p G (Sq.of p u) a).trans ?_
  exact congrArg _ (inc_congr p G rfl _ (Sq.cmp_v (Sq.of p u)) (Sq.cmp_r (Sq.of p u)) a)
end UpperTheory.Gal.TranscendenceTraces
