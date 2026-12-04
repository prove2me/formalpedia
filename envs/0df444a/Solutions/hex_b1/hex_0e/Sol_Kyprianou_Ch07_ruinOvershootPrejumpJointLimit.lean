-- Prove2me | solution 1 for Kyprianou.Ch07.ruinOvershootPrejumpJointLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:04:09.649048+00:00
-- url     : https://prove2.me/submissions/546f96a3-af06-49de-9a83-3d1a33d5a108

import Theorems.hex_95.hex_48.Thm_conditionalExactJointRectangleImpliesJointLimitV1
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_b5.hex_d9.Thm_sourceRuinJointPositiveRectangleExactV1
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (alpha : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralPositive : Pi (Set.Iio 0) = 0)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha)
    (hMeanFinite : Integrable (X 1) P)
    (hMeanNegative : (∫ omega, X 1 omega ∂P) < 0)
    (hRegularTail : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1))) :
    let lifetime : Omega → WithTop NNReal := fun _ => ⊤
    let ruin : Real → Set Omega := fun x =>
      {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
    let overshoot : Real → Omega → Real := fun x omega =>
      Kyprianou.Ch05.passageOvershoot X lifetime x omega
    let prejump : Real → Omega → Real := fun x omega =>
      Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
    let integratedTail : Real → Real := fun x =>
      ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
    ∀ u v : Real, 0 < u → 0 < v →
       Tendsto (fun x : Real =>
         (P {omega | omega ∈ ruin x ∧
             u < overshoot x omega / (x / alpha) ∧
             v < (-prejump x omega) / (x / alpha)}).toReal /
           (P (ruin x)).toReal)
         atTop (nhds ((1 + (u + v) / alpha) ^ (-alpha))) := by
  exact conditionalExactJointRectangleImpliesJointLimitV1 P X Xleft b sigma2 Pi alpha hX hTriplet hSpectralPositive hLeft hAlpha hMeanFinite hMeanNegative hRegularTail (sourceRuinJointPositiveRectangleExactV1 P X Xleft b sigma2 Pi alpha hX hTriplet hSpectralPositive hLeft hAlpha hMeanFinite hMeanNegative hRegularTail)
