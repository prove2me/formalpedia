-- Prove2me | solution 1 for GlobalTheory.isAlgClosed_fractionRing_of_AIC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:38:41.767149+00:00
-- url     : https://prove2.me/submissions/801973a3-9add-44f3-9c06-007ffd3d83fe

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRing
import Definitions.hex_53.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo
import Theorems.hex_2c.hex_2d.Thm_GlobalTheory_FractionRingRootRange_isAlgClosed_fractionRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory
open Polynomial
namespace GlobalTheory
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A], AIC A → IsAlgClosed (FractionRing A) := by
  first
  | exact @_root_.GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing
  | exact _root_.GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing
  | (apply _root_.GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing <;> assumption)
  | (intros; apply _root_.GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FractionRingRootRange.isAlgClosed_fractionRing ..)
end GlobalTheory
