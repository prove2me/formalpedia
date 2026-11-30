-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTors.eq_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:17.43113+00:00
-- url     : https://prove2.me/submissions/94de4649-f144-4928-85c0-e068c8a55eb0

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowers
import Theorems.hex_08.hex_c1.Thm_GlobalTheory_MomOne_SmallTors_norm_nat_coprime
import Theorems.hex_d3.hex_de.Thm_GlobalTheory_MomOne_SmallTors_norm_geom_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTors
variable {q : ℕ} [hq : Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTors
theorem _root_.solution {ξ : ℂ_[q]} (h : ‖ξ - 1‖ < 1) {m : ℕ} (hm : Nat.Coprime m q) (h1 : ξ ^ m = 1) :
    ξ = 1 := by
  have h2 := geom_sum_mul ξ m
  rw [h1, sub_self, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · have h3 := norm_geom_sub h m
    rw [h2, zero_sub, norm_neg, norm_nat_coprime hm] at h3
    exact absurd h3 (lt_irrefl _)
  · exact sub_eq_zero.1 h2
end GlobalTheory.MomOne.SmallTors
