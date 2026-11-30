-- Prove2me | solution 1 for GlobalTheory.HermNbr.hf_algSmul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:53.63277+00:00
-- url     : https://prove2.me/submissions/2f028aa1-3311-4841-aee8-47c54287ca21

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
open scoped BigOperators
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
namespace GlobalTheory.HermNbr
namespace _root_.GlobalTheory.HermNbr
theorem _root_.solution (cK : K ≃+* K)
    (J : Matrix (Fin r) (Fin r) K) (a : O)
    (x y : Fin r → K) :
    _root_.GlobalTheory.HermNbr.hf cK J (a • x) y =
      cK (algebraMap O K a) * _root_.GlobalTheory.HermNbr.hf cK J x y := by
  simp only [_root_.GlobalTheory.HermNbr.hf, dotProduct, Pi.smul_apply, Algebra.smul_def,
    map_mul, Finset.mul_sum, mul_assoc]
end _root_.GlobalTheory.HermNbr
end GlobalTheory.HermNbr
