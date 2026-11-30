-- Prove2me | solution 1 for Kyprianou.Ch07.regularVariationConvolutionAllOrdersRatioTendstoOne
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:22:51.345089+00:00
-- url     : https://prove2.me/submissions/086b04ce-2e24-4afd-a9e7-77edd50ef170

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_50.hex_71.Thm_Kyprianou_Ch07_regularVariationConvolutionStep_v2
import Theorems.hex_2d.hex_1e.Thm_Kyprianou_Ch07_regularVariationConvolutionTwofold_v2
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha)) :
    let nu : Measure Real := Kyprianou.Ch07.largeJumpNormalisedLaw PiH;
    ∀ n : Nat, 2 ≤ n →
      Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower nu n) (Set.Ioi x)).toReal /
          (((n : Nat) : Real) * (nu (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)) := by
  intro nu n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact Kyprianou.Ch07.regularVariationConvolutionTwofold_v2
      PiH alpha hAlpha hPositiveJumpSupport hLargeFinite hLargePositive hRegular
  | succ n hn ih =>
    exact Kyprianou.Ch07.regularVariationConvolutionStep_v2
      PiH alpha hAlpha hPositiveJumpSupport hLargeFinite hLargePositive hRegular n hn ih
