-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57TransformsAndConverseAllParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:33:16.749118+00:00
-- url     : https://prove2.me/submissions/91791999-31f4-4530-b00a-adce9e48dfd1

import Theorems.hex_e9.hex_06.Thm_Kyprianou_Ch05_exercise57JumpTransformV1
import Theorems.hex_d9.hex_f6.Thm_Kyprianou_Ch05_exercise57ScaledFullTransformV1
import Theorems.hex_a1.hex_2f.Thm_Kyprianou_Ch05_exercise57IndexOneLimitV1
import Theorems.hex_c9.hex_57.Thm_Kyprianou_Ch05_exercise57IndexZeroLimitV1
import Theorems.hex_96.hex_37.Thm_Kyprianou_Ch05_exercise57ConverseV1
import Theorems.hex_ff.hex_08.Thm_Kyprianou_Ch05_exercise57InteriorSufficiencyV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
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
 :
  -- (i) Jump-only integrated joint transform, q>gamma.
  ((∀ beta gamma q : Real, 0 ≤ beta → 0 ≤ gamma → gamma < q →
    (∫ x in Set.Ioi (0 : Real),
       Real.exp (-q*x) *
         jointFirstPassageMoment P Y Yleft death beta gamma x true ∂volume) =
      ((Phi q - Phi gamma) / (Phi (q+beta)) / (q-gamma)) -
        d / Phi (q+beta)) ∧
   -- (ii) Full transform includes creeping and scales t>0.
   (∀ beta gamma q t : Real,
      0 ≤ beta → 0 ≤ gamma → gamma < q → 0 < t →
      (∫ x in Set.Ioi (0 : Real),
        Real.exp (-q*x) *
          jointFirstPassageMoment P Y Yleft death (beta/t) (gamma/t) (t*x)
          false ∂volume) =
        (Phi (q/t) - Phi (gamma/t)) /
          ((q-gamma) * Phi ((q+beta)/t))) ∧
   -- (iii) For alpha=1, levels become asymptotically continuous:
   -- pre-crossing fraction->1 and overshoot fraction->0.
   (∀ atZero : Bool,
      (if atZero then RegularlyVaryingAtZero Phi 1
       else RegularlyVaryingAtInfinity Phi 1) →
      ∀ epsilon : Real, 0 < epsilon →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              (|Yleft (passageFiniteTime Y death x omega) omega / x - 1| >
                 epsilon ∨
               passageOvershoot Y death x omega / x > epsilon)}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0)) ∧
   -- alpha=0: pre-crossing fraction vanishes and overshoot/x escapes,
   -- so there is no tight, nondegenerate R^2 limiting law.
   (∀ atZero : Bool,
      (if atZero then RegularlyVaryingAtZero Phi 0
       else RegularlyVaryingAtInfinity Phi 0) →
      (∀ epsilon : Real, 0 < epsilon →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              Yleft (passageFiniteTime Y death x omega) omega / x >
                epsilon}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0)) ∧
      (∀ M : Real, 0 < M →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              passageOvershoot Y death x omega / x ≤ M}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0))) ∧
   -- (iv) Nondegenerate weak limits imply Phi is regularly varying
   -- at the opposite endpoint with a strictly interior index.
   (∀ atZero : Bool,
     ∀ mu : Measure (Real × Real), IsProbabilityMeasure mu →
       (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
         Tendsto
           (fun x : Real =>
             ∫ omega in {omega : Omega | PassageFinite Y death x omega},
               f (Yleft (passageFiniteTime Y death x omega) omega / x,
                  passageOvershoot Y death x omega / x) ∂P)
           (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
           (nhds (∫ z : Real × Real, f z ∂mu))) →
       -- General necessity, including possible degenerate weak limits.
       (∃ alpha : Real,
          0 ≤ alpha ∧ alpha ≤ 1 ∧
          (if atZero then RegularlyVaryingAtZero Phi alpha
           else RegularlyVaryingAtInfinity Phi alpha)) ∧
       -- A non-Dirac limit forces a strictly interior index.
       ((¬∃ z : Real × Real, mu = Measure.dirac z) →
         ∃ alpha : Real,
           0 < alpha ∧ alpha < 1 ∧
           (if atZero then RegularlyVaryingAtZero Phi alpha
            else RegularlyVaryingAtInfinity Phi alpha)))) ∧
  -- Sufficiency in the printed 'if and only if': an interior index gives
  -- a non-Dirac probability weak limit of the scaled passage pair.
  (∀ atZero : Bool, ∀ alpha : Real,
     0 < alpha → alpha < 1 →
     (if atZero then RegularlyVaryingAtZero Phi alpha
      else RegularlyVaryingAtInfinity Phi alpha) →
     ∃ mu : Measure (Real × Real),
       IsProbabilityMeasure mu ∧
       (¬∃ z : Real × Real, mu = Measure.dirac z) ∧
       (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
         Tendsto
           (fun x : Real =>
             ∫ omega in {omega : Omega | PassageFinite Y death x omega},
               f (Yleft (passageFiniteTime Y death x omega) omega / x,
                  passageOvershoot Y death x omega / x) ∂P)
           (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
           (nhds (∫ z : Real × Real, f z ∂mu))))
 := by
  exact ⟨⟨exercise57JumpTransformV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw hPotential hLeft,
    exercise57ScaledFullTransformV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw hPotential hLeft,
    exercise57IndexOneLimitV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw hPotential hLeft,
    exercise57IndexZeroLimitV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw hPotential hLeft,
    exercise57ConverseV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw hPotential hLeft⟩,
    exercise57InteriorSufficiencyV1 P Y Yleft death d Pi Phi U hKilled hTriplet hLaplaceLaw hPotential hLeft⟩
