-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityRealLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:49:50.963036+00:00
-- url     : https://prove2.me/submissions/af30ee10-26b9-4c31-b497-f1b216727bb6

import Mathlib
import Theorems.hex_36.hex_9e.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveEqV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_aa.hex_1a.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplaceV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- The exact real-valued creeping Laplace identity follows from the
occupation identity, nonnegative support and atomlessness. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (creepingProbability P Y death x) *
        ENNReal.ofReal (Real.exp (-θ*x))).toReal = d / Phi θ := by
  intro θ hθ
  have he := killedPotentialRestrictedPositiveEqV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite U hPotential
  have hLap := killedPotential_laplaceTransform P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hPotential 0 le_rfl θ hθ.le
  have hweighted := creepingProbabilityWeightedLaplaceV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite U hPotential θ hθ
  change _ = d / Phi θ
  rw [hweighted,he,hLap,zero_add,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hTriplet.2.1]
  have hPhi : 0 ≤ Phi θ := by
    rw [hTriplet.2.2.2.2 θ hθ.le]
    apply add_nonneg (add_nonneg hTriplet.1 (mul_nonneg hTriplet.2.1 hθ.le))
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg hθ.le hx.le]))
  rw [ENNReal.toReal_ofReal hPhi,div_eq_mul_inv]
