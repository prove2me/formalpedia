-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55DiscountedPassageOfFutureFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:21:29.038221+00:00
-- url     : https://prove2.me/submissions/726e1825-c61c-4bfe-9218-3810174551e8

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_dc.hex_ff.Def_Kyprianou_Ch05_CompleteStrictPassageMarkovLaw
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_eb.hex_dd.Thm_Kyprianou_Ch05_passageWeightedOccupationV1
import Theorems.hex_69.hex_ca.Thm_Kyprianou_Ch05_passageZeroExponentMomentV1
import Theorems.hex_3d.hex_28.Thm_Kyprianou_Ch05_killedPotential_expIntegrableOn
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFactor : ∀ alpha beta x : Real, 0 ≤ alpha → 0 ≤ beta → 0 < x →
      ∀ s : NNReal,
        (∫ w : Omega,
          if PassageFinite Y death x w then
            Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
              - beta * Y (passageFiniteTime Y death x w + s) w)
          else 0 ∂P) =
        Real.exp (-(s : Real) * (alpha + Phi beta)) *
          exponentialFirstPassageMoment P Y death alpha beta x) :
  (∀ alpha beta x : Real, 0 ≤ alpha → 0 ≤ beta → 0 < x →
      ((0 < alpha + Phi beta →
        IntegrableOn (fun z : Real => Real.exp (-beta*z))
          (Set.Ioi x) (U alpha) ∧
        exponentialFirstPassageMoment P Y death alpha beta x =
          (alpha + Phi beta) *
            ∫ z in Set.Ioi x, Real.exp (-beta*z) ∂(U alpha)) ∧
       (alpha + Phi beta = 0 →
         (beta = 0 →
            exponentialFirstPassageMoment P Y death alpha beta x =
              (P {omega : Omega | PassageFinite Y death x omega}).toReal) ∧
         (0 < beta →
            exponentialFirstPassageMoment P Y death alpha beta x = 0))))
 := by
  intro alpha beta x ha hb hx
  constructor
  · intro hc
    refine ⟨killedPotential_expIntegrableOn P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hPotential hLeft alpha beta ha hb hc (Ioi x), ?_⟩
    have hLaplace' (t : NNReal) (theta : ℝ) (ht : 0 ≤ theta) :
        (∫ w, Real.exp (-theta * Y t w) ∂P) =
          Real.exp (-(t : ℝ) * (Phi theta - 0)) := by
      simpa using hLaplaceLaw t theta ht
    have hOcc := passageWeightedOccupationV1 P Y death 0 d Pi Phi hKilled
      hTriplet hLaplace' alpha beta x ha hb hx.le U hPotential hc
    let M := exponentialFirstPassageMoment P Y death alpha beta x
    have hDeath := hKilled.2.2.2.1 rfl
    have htail : (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha)) =
        M / (alpha + Phi beta) := by
      rw [hOcc]
      calc
        _ = ∫ r in Ioi (0 : ℝ), M * Real.exp (-(alpha + Phi beta) * r) ∂volume := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          have hr0 : 0 ≤ r := le_of_lt hr
          simp only [hDeath, WithTop.coe_lt_top, and_true]
          rw [hFactor alpha beta x ha hb hx r.toNNReal, Real.coe_toNNReal r hr0]
          change Real.exp (-r * (alpha + Phi beta)) * M = _
          rw [show -r * (alpha + Phi beta) = -(alpha + Phi beta) * r by ring, mul_comm]
        _ = M / (alpha + Phi beta) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
          simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, div_eq_mul_inv, one_mul, inv_neg, neg_mul]
    rw [htail]
    change M = (alpha + Phi beta) * (M / (alpha + Phi beta))
    field_simp
  · intro hc
    exact passageZeroExponentMomentV1 P Y death d Pi Phi hKilled hTriplet
      hLaplaceLaw alpha beta x ha hb hx hc
