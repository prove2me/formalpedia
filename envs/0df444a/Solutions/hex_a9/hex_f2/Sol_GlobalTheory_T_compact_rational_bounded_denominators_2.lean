-- Prove2me | solution 2 for GlobalTheory.T.compact_rational_bounded_denominators
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:06:00.015604+00:00
-- url     : https://prove2.me/submissions/a42ab76e-eb4a-4437-89ec-434baf0b6a78

import Mathlib
import Definitions.hex_84.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrderPullbackAlongHom
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactRationalBoundedDenominators
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_9a.Thm_GlobalTheory_DenAway_den_bounded_of_isCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Set (AfP p)), IsCompact Ω → ∃ M : ℕ, 0 < M ∧ ∀ q : ℚ, algebraMap ℚ (AfP p) q ∈ Ω → ∃ (k : ℤ) (e : ℕ), q * ((M : ℚ) * (p : ℚ) ^ e) = k := by
  first
  | exact GlobalTheory.DenAway.den_bounded_of_isCompact
  | (intros; exact GlobalTheory.DenAway.den_bounded_of_isCompact)
  | (apply GlobalTheory.DenAway.den_bounded_of_isCompact <;> first | assumption | infer_instance)
