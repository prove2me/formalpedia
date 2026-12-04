-- Prove2me | solution 1 for rogozinActualOneSidedCdfsV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:44:18.32877+00:00
-- url     : https://prove2.me/submissions/6c12ad28-e47f-4c58-a786-c5dc01a6cf19
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_ab.hex_61.Thm_rogozinStableImmediateBoundaryPassagesV1
import Theorems.hex_e2.hex_c4.Thm_rogozinStableActualOvershootViaSubordinatorV1
import Theorems.hex_5a.hex_37.Thm_rogozinStableOvershootMarginalIntegralV1
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha rho beta : Real)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hBeta : -1 < beta ∧ beta < 1)
    (hBetaZeroAtOne : alpha = 1 → beta = 0)
    (hStableSymmetry :
      alpha ≠ 1 →
        rho = 1 / 2 +
          Real.arctan (beta * Real.tan (Real.pi * alpha / 2)) /
            (Real.pi * alpha))
    (hRho : 0 < rho ∧ rho < 1)
    (hStableRange : 0 < alpha * rho ∧ alpha * rho < 1 ∧
      0 < alpha * (1 - rho) ∧ alpha * (1 - rho) < 1)
    (hStableScaling : ∀ t : NNReal, 0 < t →
      ∀ B : Set Real, MeasurableSet B →
      P {omega | X t omega ∈ B} =
        P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hBothJumps : 0 < Pi (Set.Ioi 0) ∧ 0 < Pi (Set.Iio 0))
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
    (∀ x y : Real, x ≤ 1 → 0 ≤ y →
       P {omega | let tau := firstUpOfOne X x omega
         tau ≠ ⊤ ∧
         x + X (tau.untopD 0) omega ≤ 1 + y} =
         (if x = 1 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * rho) (y / (1 - x))))) ∧
     (∀ x y : Real, 0 ≤ x → 0 ≤ y →
       P {omega | let tau := firstDownOfZero X x omega
         tau ≠ ⊤ ∧
         -(x + X (tau.untopD 0) omega) ≤ y} =
         (if x = 0 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * (1 - rho)) (y / x)))) := by

  obtain ⟨hUpBoundary,hDownBoundary⟩ :=
    rogozinStableImmediateBoundaryPassagesV1 P X alpha rho beta Pi b sigma2 hX hTriplet
      hAlpha hBeta hBetaZeroAtOne hStableSymmetry hRho hStableRange hStableScaling
      hPositivity hBothJumps hExitLawMeasurability
  obtain ⟨hUpJoint,hDownJoint⟩ :=
    rogozinStableActualOvershootViaSubordinatorV1 P X alpha rho beta Pi b sigma2 hX hTriplet
      hAlpha hBeta hBetaZeroAtOne hStableSymmetry hRho hStableRange hStableScaling
      hPositivity hBothJumps hExitLawMeasurability
  rcases hStableRange with ⟨hp,hp1,hq,hq1⟩
  constructor
  · intro x y hx hy
    by_cases e : x = 1
    · subst x
      rw [if_pos rfl]; exact hUpBoundary y hy
    · have hx' : x < 1 := lt_of_le_of_ne hx e
      rw [if_neg e, hUpJoint x y hx' hy]
      exact rogozinStableOvershootMarginalIntegralV1 (alpha*rho) (1-x) y
        hp hp1 (sub_pos.mpr hx') hy
  · intro x y hx hy
    by_cases e : x = 0
    · subst x
      rw [if_pos rfl]; exact hDownBoundary y hy
    · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm e)
      rw [if_neg e, hDownJoint x y hx' hy]
      exact rogozinStableOvershootMarginalIntegralV1 (alpha*(1-rho)) x y hq hq1 hx' hy
