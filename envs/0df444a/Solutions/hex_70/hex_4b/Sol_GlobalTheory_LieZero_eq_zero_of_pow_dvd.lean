-- Prove2me | solution 1 for GlobalTheory.LieZero.eq_zero_of_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:30.485708+00:00
-- url     : https://prove2.me/submissions/8040967d-83e6-4a62-a544-24e68c8394e6

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvSubstNatMultiplePrimePowConstantStatement
import Definitions.hex_c9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallInvariantDifferentialDvdStatement
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstEqAddOfCob1EqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieZero
namespace GlobalTheory.LieZero
theorem _root_.solution {O : Type} [CommRing O] {p : O} [IsHausdorff (Ideal.span {p}) O] (x : O)
    (h : ∀ n : ℕ, p ^ n ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I := Ideal.span {p}) ‹_› x fun n => ?_
  rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mem_span_singleton.2 (h n)
end GlobalTheory.LieZero
