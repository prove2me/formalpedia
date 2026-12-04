-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_7RogozinTwoSidedExitAllPartsV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:19:17.334131+00:00
-- url     : https://prove2.me/submissions/24a32475-47ba-4b05-a643-8438e1e47f15
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_bd.hex_01.Thm_rogozinActualOneSidedCdfsV1
import Theorems.hex_c1.hex_15.Thm_rogozinActualCoupledSystemV1
import Theorems.hex_13.hex_f2.Thm_rogozinExplicitExitCandidatePairV1
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07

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
    let r : Real → Measure Real := upperExitOvershootLaw P X
    let l : Real → Measure Real := lowerExitOvershootLaw P X
    let validExitPair : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x : Real, 0 < x → x < 1 →
        R x Set.univ ≤ 1 ∧ L x Set.univ ≤ 1 ∧
        R x (Set.Iic 0) = 0 ∧ L x (Set.Iic 0) = 0
    let eqSystem : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
        ((R x (Set.Iic y)).toReal =
          rogozinPhi (alpha * rho) (y / (1 - x)) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (alpha * rho) (y / (1 + z)) ∂(L x)) ∧
        ((L x (Set.Iic y)).toReal =
          rogozinPhi (alpha * (1 - rho)) (y / x) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (alpha * (1 - rho)) (y / (1 + z)) ∂(R x))
    ((∀ x y : Real, x ≤ 1 → 0 ≤ y →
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
           ENNReal.ofReal (rogozinPhi (alpha * (1 - rho)) (y / x)))) ∧
     validExitPair r l ∧
     eqSystem r l ∧
     ((∀ R L R2 L2 : Real → Measure Real,
        validExitPair R L → validExitPair R2 L2 →
        eqSystem R L → eqSystem R2 L2 →
          ∀ x : Real, 0 < x → x < 1 →
            (∀ B : Set Real, MeasurableSet B →
              R x B = R2 x B ∧ L x B = L2 x B)) →
       ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
         (r x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * alpha * rho) / Real.pi) *
           (1 - x) ^ (alpha * rho) * x ^ (alpha * (1 - rho)) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-alpha * rho) *
               (t + 1) ^ (-alpha * (1 - rho)) /
               (t + 1 - x) ∂volume) ∧
         (l x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * alpha * (1 - rho)) / Real.pi) *
           x ^ (alpha * (1 - rho)) * (1 - x) ^ (alpha * rho) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-alpha * (1 - rho)) *
               (t + 1) ^ (-alpha * rho) /
               (t + x) ∂volume))) := by
  dsimp only
  have hOne := rogozinActualOneSidedCdfsV1 P X alpha rho beta Pi b sigma2
    hX hTriplet hAlpha hBeta hBetaZeroAtOne hStableSymmetry hRho hStableRange
    hStableScaling hPositivity hBothJumps hExitLawMeasurability
  have hActual := rogozinActualCoupledSystemV1 P X alpha rho hX hExitLawMeasurability hOne
  refine ⟨hOne.1, hOne.2, hActual.1, hActual.2, ?_⟩
  intro hUnique x y hx hx1 hy
  obtain ⟨R,L,hValid,hEq,hFormula⟩ :=
    rogozinExplicitExitCandidatePairV1 (alpha * rho) (alpha * (1 - rho))
      hStableRange.1 hStableRange.2.1 hStableRange.2.2.1 hStableRange.2.2.2
  have e := hUnique (upperExitOvershootLaw P X) (lowerExitOvershootLaw P X) R L
    hActual.1 hValid hActual.2 hEq x hx hx1 (Set.Iic y) measurableSet_Iic
  rw [e.1, e.2]
  simpa only [mul_assoc, neg_mul] using hFormula x y hx hx1 hy
