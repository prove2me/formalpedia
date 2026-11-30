-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__GenericDenseBound_exists_int_mul_4801cef1f7db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:31.773799+00:00
-- url     : https://prove2.me/submissions/30e4ad17-245e-4a13-a11a-32e4f6b63079

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound
namespace ChowFormHeightComparison₂.GenericDenseBound
theorem _root_.solution {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    ∃ (N : ℕ) (g' : MvPolynomial (Fin n) ℤ), N ≠ 0 ∧ map (Int.castRingHom ℚ) g' = (N : MvPolynomial (Fin n) ℚ) * g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_ne_zero, ?_⟩
    rw [map_C, ← map_natCast (C : ℚ →+* MvPolynomial (Fin n) ℚ), ← map_mul]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N, p', hN, hp⟩ := hp
    obtain ⟨M, q', hM, hq⟩ := hq
    refine ⟨N * M, M * p' + N * q', mul_ne_zero hN hM, ?_⟩
    rw [map_add, map_mul, map_mul, hp, hq, map_natCast, map_natCast]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨N, p', hN, hp⟩ := hp
    refine ⟨N, p' * X i, hN, ?_⟩
    rw [map_mul, hp, map_X, mul_assoc]
end ChowFormHeightComparison₂.GenericDenseBound
