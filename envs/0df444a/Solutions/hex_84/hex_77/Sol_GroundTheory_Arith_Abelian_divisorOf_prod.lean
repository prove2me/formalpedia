-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.divisorOf_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:32.390941+00:00
-- url     : https://prove2.me/submissions/3bc66493-3700-4d47-b48f-5fc059716646

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {ι' : Type*} (s : Finset ι') (φ : ι' → W.toAffine.FunctionField)
    (hφ : ∀ i ∈ s, φ i ≠ 0) : divisorOf W (∏ i ∈ s, φ i) = ∑ i ∈ s, divisorOf W (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, divisorOf_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      divisorOf_mul W (hφ a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hφ i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hφ i (Finset.mem_insert_of_mem hi)]
end GroundTheory.Arith.Abelian
