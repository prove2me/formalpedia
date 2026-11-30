-- Prove2me | solution 1 for Kyprianou.Ch07.regularVariationConvolutionStep_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T12:30:52.173651+00:00
-- url     : https://prove2.me/submissions/67b828b9-be6b-4b73-b085-080e9253dc26

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_13.hex_22.Thm_Kyprianou_Ch07_regularVariationConvolutionStepLiminf
import Theorems.hex_d5.hex_63.Thm_Kyprianou_Ch07_regularVariationConvolutionStepLimsup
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
        atTop (nhds (1 : Real)) →
      Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower nu (n + 1)) (Set.Ioi x)).toReal /
          (((n + 1 : Nat) : Real) * (nu (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)) := by
  intro nu n hn hConv
  have hConv' : Tendsto (fun x : Real =>
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal /
        (((n : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal))
    atTop (nhds (1 : Real)) := hConv
  show Tendsto (fun x : Real =>
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal /
        (((n + 1 : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal))
    atTop (nhds (1 : Real))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hliminf := Kyprianou.Ch07.regularVariationConvolutionStepLiminf
    PiH alpha hAlpha hPositiveJumpSupport hLargeFinite hLargePositive hRegular n hn hConv' (ε / 2) (half_pos hε)
  have hlimsup := Kyprianou.Ch07.regularVariationConvolutionStepLimsup
    PiH alpha hAlpha hPositiveJumpSupport hLargeFinite hLargePositive hRegular n hn hConv' (ε / 2) (half_pos hε)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hliminf
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlimsup
  refine ⟨max N1 N2, fun x hx => ?_⟩
  have hxlo := hN1 x (le_trans (le_max_left _ _) hx)
  have hxhi := hN2 x (le_trans (le_max_right _ _) hx)
  rw [Real.dist_eq]
  have habs : |((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal /
        (((n + 1 : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) - 1| ≤ ε / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt habs (half_lt_self hε)
