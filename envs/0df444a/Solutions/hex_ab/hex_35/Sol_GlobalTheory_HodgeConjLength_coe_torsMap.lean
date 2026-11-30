-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.coe_torsMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:11.390073+00:00
-- url     : https://prove2.me/submissions/d40caae0-95d2-43ff-a972-837dfbda60f0

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution (f : A →ₗ[R] B) (x : torsion R A) : (torsMap f x : B) = f x := rfl
end GlobalTheory.HodgeConjLength
