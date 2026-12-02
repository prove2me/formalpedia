-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Diag1MinS13_Box323Diag1MinS14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T17:05:33.659406+00:00
-- url     : https://prove2.me/submissions/510b3de3-f95c-4fcd-a575-cc2c678791b4

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds

set_option Elab.async false


private theorem HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound : ∀ {n ns nc nb : Nat} {M : HlawkaSchatten.MiddlePrimal.ClippedChartReplay n ns nc nb} {p : Real} {a b q : Rat}
  {grid : HlawkaSchatten.Threshold.PowerGrid n} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3},
  @HlawkaSchatten.MiddlePrimal.ClippedReplayFacts n ns nc nb M p a b q grid X →
    ∀ {R : HlawkaSchatten.MiddlePrimal.RatioRanges},
      R.Contains X
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.orders n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M))
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.signs n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M)) →
        ∀ (tree : HlawkaSchatten.MiddlePrimal.ClippedChartTree ns nc nb),
          @Eq.{1} Bool (@HlawkaSchatten.MiddlePrimal.ClippedChartTree.check n ns nc nb M R tree) Bool.true → False :=
  Hlawka310ClippedReplay.Facts.clippedTreeSound Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    (HlawkaSchatten.MiddlePrimal.tailRatioRanges
          (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))).Contains
      X o s :=
  Hlawka310ClippedReplay.Facts.startContains Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {a p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) a →
    @LE.le.{0} Real Real.instLE a p →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@Rat.cast.{0} Real Real.instRatCast θ.k) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Rat.cast.{0} Real Real.instRatCast θ.d) →
          @LT.lt.{0} Real Real.instLT (@Rat.cast.{0} Real Real.instRatCast θ.A)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) →
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@Rat.cast.{0} Real Real.instRatCast θ.firstTail)) →
              @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                      (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                    (@Rat.cast.{0} Real Real.instRatCast θ.secondTail)) →
                @LE.le.{0} Real Real.instLE
                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                    (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                        (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                      a) →
                  @LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                            (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                          (@Rat.cast.{0} Real Real.instRatCast θ.secondTail))
                        a) →
                    HlawkaSchatten.DiagonalCutoff4.OrderedChart p (@Rat.cast.{0} Real Real.instRatCast θ.k)
                        (@Rat.cast.{0} Real Real.instRatCast θ.A) (@Rat.cast.{0} Real Real.instRatCast θ.d) X o s →
                      HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s :=
  Hlawka310ClippedReplay.Facts.chartTrianglePowers Hlawka310.clippedReplaySoundness

@[simp] private theorem HlawkaSchatten.MiddlePrimal.dot_zero : ∀ (z : Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) → Real),
  @Eq.{1} Real
    (HlawkaSchatten.MiddlePrimal.dotForm
      (@OfNat.ofNat.{0} HlawkaSchatten.MiddlePrimal.FrameForm (nat_lit 0)
        (@Zero.toOfNat0.{0} HlawkaSchatten.MiddlePrimal.FrameForm
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) (fun a => Rat)
            fun i => @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring))))
      z)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  Hlawka310ClippedReplay.Facts.dotZero Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank : ∀ {p K : Real} {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Rat.cast.{0} Real Real.instRatCast θ.k) →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Rat.cast.{0} Real Real.instRatCast θ.d) →
        @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast θ.A)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 401523)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 401523) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 401522) (instOfNatNat (nat_lit 401522)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 401521) (instOfNatNat (nat_lit 401521)))))))
                (@OfNat.ofNat.{0} Real (nat_lit 500000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 500000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 499999) (instOfNatNat (nat_lit 499999)))
                      (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 499998) (instOfNatNat (nat_lit 499998))))))))) →
          @LT.lt.{0} Real Real.instLT (HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
            HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K →
              And
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    (HlawkaSchatten.DiagonalCutoff4.signedPair X s i
                      (o i
                        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                            (nat_lit 0))))))
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LE.le.{0} Real Real.instLE
                    (@HlawkaSchatten.LinearCertificate.Row.eval
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                      (HlawkaSchatten.MiddlePrimal.smallRow310Rule i) (HlawkaSchatten.MiddlePrimal.chartPoint p X))
                    (@Rat.cast.{0} Real Real.instRatCast
                      (@HlawkaSchatten.LinearCertificate.Row.bound
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (HlawkaSchatten.MiddlePrimal.smallRow310Rule i)))) :=
  Hlawka310ClippedReplay.Facts.orderedSmallRows Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.Threshold.rational_rpow_lower : ∀ {x y p : Rat} (a b : HlawkaSchatten.Threshold.LogWitness),
  a.Valid x →
    b.Valid y →
      @LE.le.{0} Rat Rat.instLE (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))) p →
        @LE.le.{0} Rat Rat.instLE (@Int.cast.{0} Rat Rat.instIntCast (@Prod.snd.{0, 0} Int Int b.bounds))
            (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul) p
              (@Int.cast.{0} Rat Rat.instIntCast (@Prod.fst.{0, 0} Int Int a.bounds))) →
          @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast y)
            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
              (@Rat.cast.{0} Real Real.instRatCast x) (@Rat.cast.{0} Real Real.instRatCast p)) :=
  Hlawka310ClippedReplay.Facts.rationalPowerLower Hlawka310.clippedReplaySoundness




namespace HlawkaSchatten.MiddlePrimal

private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

end HlawkaSchatten.MiddlePrimal
section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false







@[simp] private theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] private theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]



@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl












end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def offMeanForm : FrameForm :=
  fun t => (1/6:ℚ)*(coordForm 0 1+coordForm 0 2+
    coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1) t

private theorem dot_offMean (p : ℝ) (X : Matrix3) :
    dotForm offMeanForm (chartPoint p X)=averageOffDiagonal X := by
  let entries := coordForm 0 1+coordForm 0 2+coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1
  change dotForm (fun t => (1/6:ℚ)*entries t) (chartPoint p X)=_
  rw [dot_mul_const (1/6:ℚ) entries]
  dsimp only [entries]
  simp only [dot_add,dot_coord,Rat.cast_div,Rat.cast_ofNat]
  unfold averageOffDiagonal
  norm_num <;> ring

private def relative310Escape (a b : ℚ) (i j : Fin 3) : Row 16 :=
  asRow ((fun t => a*coordForm i j t)+(fun t => b*offMeanForm t))

private theorem relative310Escape.sound {p : ℝ} {X : Matrix3} (a b : ℚ) (i j : Fin 3)
    (bound : (a:ℝ)*X i j+(b:ℝ)*averageOffDiagonal X≤0) :
    (relative310Escape a b i j).eval (chartPoint p X)≤(relative310Escape a b i j).bound := by
  simpa only [relative310Escape,asRow_eval,asRow_bound,dot_add,dot_mul_const,dot_coord,dot_offMean,
    Rat.cast_zero] using bound




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114042283633, 10114042283636), (10228489423879, 10228489423882), (10343339727117, 10343339727120),
  (10458591519709, 10458591519712), (10574243147615, 10574243147618), (10690292976015, 10690292976018), (10806739388944, 10806739388947),
  (10923580788939, 10923580788942), (11040815596690, 11040815596693), (11158442250702, 11158442250705), (11276459206968, 11276459206971),
  (11394864938647, 11394864938650), (11513657935753, 11513657935756), (11632836704849, 11632836704852), (11752399768753, 11752399768756),
  (11872345666245, 11872345666248), (11992672951786, 11992672951789), (12113380195244, 12113380195247), (12234465981622, 12234465981625),
  (12355928910800, 12355928910803), (12477767597277, 12477767597280), (12599980669918, 12599980669921), (12722566771715, 12722566771718),
  (12845524559547, 12845524559550), (12968852703946, 12968852703949), (13092549888872, 13092549888875), (13216614811487, 13216614811490),
  (13341046181945, 13341046181948), (13465842723172, 13465842723175), (13591003170664, 13591003170667), (13716526272284, 13716526272287),
  (13842410788060, 13842410788063), (13968655489996, 13968655489999), (14095259161883, 14095259161886), (14222220599106, 14222220599109),
  (14349538608475, 14349538608478), (14477212008035, 14477212008038), (14605239626902, 14605239626905), (14733620305090, 14733620305093),
  (14862352893343, 14862352893346), (14991436252975, 14991436252978), (15120869255708, 15120869255711), (15250650783520, 15250650783523),
  (15380779728490, 15380779728493), (15511254992647, 15511254992650), (15642075487826, 15642075487829), (15773240135523, 15773240135526),
  (15904747866757, 15904747866760), (16036597621927, 16036597621930), (16168788350684, 16168788350687), (16301319011792, 16301319011795),
  (16434188573003, 16434188573006), (16567396010927, 16567396010930), (16700940310911, 16700940310914), (16834820466911, 16834820466914),
  (16969035481378, 16969035481381), (17103584365139, 17103584365142), (17238466137277, 17238466137280), (17373679825025, 17373679825028),
  (17509224463652, 17509224463655), (17645099096351, 17645099096354), (17781302774138, 17781302774141), (17917834555744, 17917834555747),
  (18054693507512, 18054693507515), (18191878703296, 18191878703299), (18329389224364, 18329389224367), (18467224159298, 18467224159301),
  (18605382603902, 18605382603905), (18743863661103, 18743863661106), (18882666440863, 18882666440866), (19021790060090, 19021790060093),
  (19161233642542, 19161233642545), (19300996318748, 19300996318751), (19441077225917, 19441077225920), (19581475507856, 19581475507859),
  (19722190314887, 19722190314890), (19863220803766, 19863220803769), (20004566137600, 20004566137603), (20146225485773, 20146225485776),
  (20288198023867, 20288198023870), (20430482933585, 20430482933588), (20573079402679, 20573079402682), (20715986624873, 20715986624876),
  (20859203799794, 20859203799797), (21002730132902, 21002730132905), (21146564835414, 21146564835417), (21290707124245, 21290707124248),
  (21435156221932, 21435156221935), (21579911356573, 21579911356576), (21724971761759, 21724971761762), (21870336676511, 21870336676514),
  (22016005345219, 22016005345222), (22161977017574, 22161977017577), (22308250948514, 22308250948517), (22454826398157, 22454826398160),
  (22601702631748, 22601702631751), (22748878919597, 22748878919600), (22896354537023, 22896354537026), (23044128764297, 23044128764300),
  (23192200886587, 23192200886590), (23340570193903, 23340570193906), (23489235981043, 23489235981046), (23638197547541, 23638197547544),
  (23787454197615, 23787454197618), (23937005240111, 23937005240114), (24086849988461, 24086849988464), (24236987760624, 24236987760627),
  (24387417879045, 24387417879048), (24538139670600, 24538139670603), (24689152466552, 24689152466555), (24840455602504, 24840455602507),
  (24992048418352, 24992048418355), (25143930258240, 25143930258243), (25296100470513, 25296100470516), (25448558407677, 25448558407680),
  (25601303426351, 25601303426354), (25754334887226, 25754334887229), (25907652155025, 25907652155028), (26061254598457, 26061254598460),
  (26215141590178, 26215141590181), (26369312506752, 26369312506755), (26523766728608, 26523766728611), (26678503640003, 26678503640006),
  (26833522628982, 26833522628985), (26988823087341, 26988823087344), (27144404410585, 27144404410588), (27300265997900, 27300265997903),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51D16N128[i.val]!⟩

private theorem supportGridValid310SharedP51D16N128 : supportGrid310SharedP51D16N128.Valid (51/35:ℚ) (51/35:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal
end

section


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords_packet0 : Array ℕ := #[896419674882352549430154220714431932493408913129861757108205097933067672403203016846610637974780085483519771243274476576324966435481053975288076865530688754130355662341996458350849440887323017868544461747652588498109305213860796768210517956621568248659095988540799600870448751753590284442452088377768103465986537766081411996408999937910125682664199957837572565797434175922251022206706008716674188642511561995430825,
  393672583633273348875627046834433456559091810564497582534701061804243192206034661184800344149894508439825925455200514482823110273072739883967355209404273325497755054409773130110379474955519257660181237198272241043465245202145154467010828574435869001111313644233595387102290693765152478209518979448510926896536370189312961771912966970688717750232126553688833907632416679120529703360840752605643294255959870914433735,
  937286217641212962015407658338618499617497432734708299231487457487521646922771007717222328750933451612968984202754315807092496945045444946901577424085037395304717307414120382009728819393831102343931457781160876407986782273977980806625990336414131918175655961025511986286026872342896911298148461183565935112286740265833417372050251265554614252941960058937847598595448510211268901928445488372708203631148628892853099,
  904689333917233502517456395034625768168976252150071319892123288957606353839983244033837978404527447054375292453719705993740587195870125625178799240632573733989162453592450720929341260957851948299615345925620159053766574636846442960439891893166038891833360529519840636221172806317545240953043827460151474257766495153685931315348687386456782680889048198637975131199522234147834435908816756707649293953140463707576707,
  942363397350690631347015059546188059966261496794145482904116988052386525615325904975598876579653037743611363793613612226220817268462978723457586973129571012519445418810586447839462199459501933283664352881111644230421496112511816165920939926463963773475475415627917669870991839661367958497859156027384211679813873623620306071238617234723232517150464351301152854785254998183967108512183757096525068626647327617821808,
  938580357419253877093800731218298292297192817079888543601536810554774009401873688627637014295154004766046220366673042731903769381918075528022019890054851921508906657804449864471073389847396554357814790408471639299093890278175565038310216535277997271575260287138405942975411617486541071679522833311115124629199122634389272947499783923312900975494139160321293928701153143545783278511633000926883863679329739940846879,
  71628613886681990434936702507296893338869259193870155769669209094125445553353767106896446961002244657445282388669720585484125748091145121871296821468006338042358508102723004447099925384983544903914040413566995928280547659264243509298445871520922266873727151237384558172598032599170256726306658712652396223935985810760262429556929866061514541632099827747186604030]

private def model_packet0 : ClippedChartReplay 128 110 26 4 where
  core := ⟨⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N128 (by decide) (51/35:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232136547/312500000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(7022749557/625000000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232136547/312500000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999343927321/2000000000000:ℚ),(149800619/25000000000:ℚ),(231923549/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998020992889/5000000000000:ℚ),(1221791077/312500000000:ℚ),(1221465623/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(51179663/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(999802048447/1000000000000:ℚ),(1221901131/312500000000:ℚ),(25583013/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9994115861379/10000000000000:ℚ),(315431443/39062500000:ℚ),(25568939/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499414761073/2500000000000:ℚ),(1221791077/312500000000:ℚ),(206468183/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999343792441/2000000000000:ℚ),(149814107/25000000000:ℚ),(25568939/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9993755198621/10000000000000:ℚ),(1261612199/156250000000:ℚ),(20635461/15625000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9996358065263/10000000000000:ℚ),(149800619/25000000000:ℚ),(20635461/15625000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4994120299529/5000000000000:ℚ),(3822253317/312500000000:ℚ),(1221465623/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(149800619/25000000000:ℚ),(748392033/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(231923549/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(149800619/25000000000:ℚ),(748392033/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(5004207737409/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970374309521/10000000000000:ℚ),(16917679017/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9511256397/625000000000:ℚ),(208748331/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9941052847219/10000000000000:ℚ),(33804517391/1250000000000:ℚ),(32771592/1220703125:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9941052847219/10000000000000:ℚ),(3947301271/78125000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9511256397/625000000000:ℚ),(9433269207/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 110 26 4 :=
  .split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411478240500352752978126107971804425866322090440842615691438902629010390550364507121504108854582232077191638912244473089040740643953302454229168651466834928554685419100281748216547536165555833898569594844266758615045035779876377407821348658073729 (-30999650116596488964028029/7889500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411366968009504434010782041273740975339202941552759950909403593001318208268264225792703864865824036767596179782373346158927206445880831767906890850290771263811729082952570814986596805534560027577614941399681470411820226609301585493036312780058882 (-7749659821948848475439619/1972375000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411317009995120810962011126724272502372287593438044496948132517791705281683442204804708690655383259517346558322569320867551128644999290400593618767014468276561196866897171538980513700677028035056438928489995830519544119752687049331449171254948098 (-6199637039137592009728107/1577900000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3411259081619735106084644639321492833736245351876120513154776441917074152151907956638626404470992257524041275668617616998689844433201974262411401682708399944320026338119585366927740714028606518700550111214865768637616967234516233007681566921425027 (-30997659243613998307937559/7889500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411455345247671480312633624074282040158143508366802885091552637102461580347922215359233741569451905904567898378803003071738803241256922002497231001959275656995273865892393129742371497368932088033801298843339843065634439672279849145002379744358662 (-30999441975780836776279191/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411427839688135961730673526810614770750567284523017338684346097878014490501171784903405927764298963847350124748077926378050119203868737224133142713869271971746977279898227393172561812733983827232403303361933843122502162447545013092591296909127942 (-1937449524638505532585623/493093750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411509444724144551864979310184447517125684977310634288779590372957146214774553598171215419652214710863841927266277503024768128417505106524428636323828600478596454656908717990740635810853983012923593074766110563936145577794235645930966852642779398 (-30999933680502426277913427/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411507621438947595388523747101543686616029585195853845309512214488993635533895038412793204878970883064266319263707083482979092514035624921715051870630798952235070938480740447076449560886678080337533854280849173319852436600025194874298554017624326 (-1549995834277925951214723/394475000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3407716985468512389536939272940560420267335283518479952706682906007941188449796023058741966719914643154394853598923042498444418919201794131010575456014971707194483698226113801339025882563957333489820645125453336953530322732238805647931585549996161 (-30965472386196113449423149/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411466649615890041869458363168188156031980148325487821980595794239915059551932388588346949870613771263534228964032530742957639974853818926710644621221905906833375569863504729683507525760909969810952118665069345676221669596949232830504665905897600 (-15499772447467937311702809/3944750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3411453730337925916591932659341417496285002385839670707122494264934519616495929250686005263141467380797679173231541593567834600133706950076276484437252305408935939731781720000614922335184141598769538354322792177189461197944225096703163796061139202 (-30999427873312746910118769/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3403618657097703741596084930517726388683831599980363978165091865624280998171346211087937843455066351331503383742159142737354960336885115570638906935077739520737504703499667928720750329072928413768122465402914837047254939347175501756095751747776641 (-3866028921763740389146083/986187500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3410566233245068673137737319178231598013682626735610278559833557749849091785326938362322097782241651300852261284795762132483029983450360654370206820430494645079726587124811862353104967871303822499499541194923983206278984608558153698126678692761730 (-1549568134873269711661431/394475000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411378584940899174897957613060883057025071378048923707465120575128759484864294199934679689630674745856592323033502309458197408484745975904312695454405379096797092385270403406286108210873267752148786882413544924181457276043872327381102148735709460 (-6199749041177297157350979/1577900000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411358997648502419744401854338207456476523289841395075210761523394354648738323571636963020327571540345770891514445244933402570668827279792541831112977852548910007097016112307413866309492000868616303739710169133585660564756742487375964402652262676 (-30998566391053316954261997/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410449855555669474533151023476469641719803666942723000364680029922232898289366407611666111217528142784449775085107356254382536764046465357682352407399085108246594429978937004266949681908622525076195559787356343532596937897674677639544394655969556 (-3099030504313665609174081/788950000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3395568488298158295727839089105506437157180181982935951253756484064444181417343691378484407489758527330080034395869532409854298054266019628887795449716296260705977698152633001549754394962764280668874933691614674168623735967261672424309095305294100 (-30855080182302052053426441/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411512205698870538255500971411947487247557867072856702840038747207504298862221015071444250357665886586454823804016128755517236959744244567049222756810981316874785923504887982294252097921449141332850249431497336351690025569089418413485851953684608 (-6199991714578286233969797/1577900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3410714179815298303203013711607889580442965169002419112112116611142419358097476938248379445609839634260701565985526428599983616028143120877521780525613232795479993327841779154224530866684505584755062175241171304204848397545911695242671888221319449 (-30992707433462591245623633/7889500000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (509/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤110) (j : Fin n) :
    Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough110 : ∀ j : Fin 46,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h110 : j.val<110
  · let offset : Fin 46 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough110 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411478240500352752978126107971804425866322090440842615691438902629010390550364507121504108854582232077191638912244473089040740643953302454229168651466834928554685419100281748216547536165555833898569594844266758615045035779876377407821348658073729 (-30999650116596488964028029/7889500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411366968009504434010782041273740975339202941552759950909403593001318208268264225792703864865824036767596179782373346158927206445880831767906890850290771263811729082952570814986596805534560027577614941399681470411820226609301585493036312780058882 (-7749659821948848475439619/1972375000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411317009995120810962011126724272502372287593438044496948132517791705281683442204804708690655383259517346558322569320867551128644999290400593618767014468276561196866897171538980513700677028035056438928489995830519544119752687049331449171254948098 (-6199637039137592009728107/1577900000000000000000000:ℚ) true)

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411259081619735106084644639321492833736245351876120513154776441917074152151907956638626404470992257524041275668617616998689844433201974262411401682708399944320026338119585366927740714028606518700550111214865768637616967234516233007681566921425027 (-30997659243613998307937559/7889500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 110 26 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411455345247671480312633624074282040158143508366802885091552637102461580347922215359233741569451905904567898378803003071738803241256922002497231001959275656995273865892393129742371497368932088033801298843339843065634439672279849145002379744358662 (-30999441975780836776279191/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411427839688135961730673526810614770750567284523017338684346097878014490501171784903405927764298963847350124748077926378050119203868737224133142713869271971746977279898227393172561812733983827232403303361933843122502162447545013092591296909127942 (-1937449524638505532585623/493093750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411509444724144551864979310184447517125684977310634288779590372957146214774553598171215419652214710863841927266277503024768128417505106524428636323828600478596454656908717990740635810853983012923593074766110563936145577794235645930966852642779398 (-30999933680502426277913427/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411507621438947595388523747101543686616029585195853845309512214488993635533895038412793204878970883064266319263707083482979092514035624921715051870630798952235070938480740447076449560886678080337533854280849173319852436600025194874298554017624326 (-1549995834277925951214723/394475000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3407716985468512389536939272940560420267335283518479952706682906007941188449796023058741966719914643154394853598923042498444418919201794131010575456014971707194483698226113801339025882563957333489820645125453336953530322732238805647931585549996161 (-30965472386196113449423149/7889500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 110 26 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411466649615890041869458363168188156031980148325487821980595794239915059551932388588346949870613771263534228964032530742957639974853818926710644621221905906833375569863504729683507525760909969810952118665069345676221669596949232830504665905897600 (-15499772447467937311702809/3944750000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 110 26 4 :=
  .split 0 false packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 110 26 4 :=
  .split 0 true packedTree3_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 110 26 4 :=
  .split 2 false packedTree2_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411453730337925916591932659341417496285002385839670707122494264934519616495929250686005263141467380797679173231541593567834600133706950076276484437252305408935939731781720000614922335184141598769538354322792177189461197944225096703163796061139202 (-30999427873312746910118769/7889500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 110 26 4 :=
  .split 1 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3403618657097703741596084930517726388683831599980363978165091865624280998171346211087937843455066351331503383742159142737354960336885115570638906935077739520737504703499667928720750329072928413768122465402914837047254939347175501756095751747776641 (-3866028921763740389146083/986187500000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 110 26 4 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 110 26 4 :=
  .split 1 false packedTree1_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 110 26 4 :=
  .split 0 false packedTree0_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3410566233245068673137737319178231598013682626735610278559833557749849091785326938362322097782241651300852261284795762132483029983450360654370206820430494645079726587124811862353104967871303822499499541194923983206278984608558153698126678692761730 (-1549568134873269711661431/394475000000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 110 26 4 :=
  .split 0 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411378584940899174897957613060883057025071378048923707465120575128759484864294199934679689630674745856592323033502309458197408484745975904312695454405379096797092385270403406286108210873267752148786882413544924181457276043872327381102148735709460 (-6199749041177297157350979/1577900000000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 110 26 4 :=
  .split 2 false packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 110 26 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3411358997648502419744401854338207456476523289841395075210761523394354648738323571636963020327571540345770891514445244933402570668827279792541831112977852548910007097016112307413866309492000868616303739710169133585660564756742487375964402652262676 (-30998566391053316954261997/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410449855555669474533151023476469641719803666942723000364680029922232898289366407611666111217528142784449775085107356254382536764046465357682352407399085108246594429978937004266949681908622525076195559787356343532596937897674677639544394655969556 (-3099030504313665609174081/788950000000000000000000:ℚ) true))

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 110 26 4 :=
  .split 1 false packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3395568488298158295727839089105506437157180181982935951253756484064444181417343691378484407489758527330080034395869532409854298054266019628887795449716296260705977698152633001549754394962764280668874933691614674168623735967261672424309095305294100 (-30855080182302052053426441/7889500000000000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 110 26 4 :=
  .split 2 true packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3411512205698870538255500971411947487247557867072856702840038747207504298862221015071444250357665886586454823804016128755517236959744244567049222756810981316874785923504887982294252097921449141332850249431497336351690025569089418413485851953684608 (-6199991714578286233969797/1577900000000000000000000:ℚ) true)

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 110 26 4 :=
  .split 0 false packedTree24_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree25OK_packet0⟩

private def packedTree27_packet0 : ClippedChartTree 110 26 4 :=
  .leaf (decodeClippedLeaf 16 3410714179815298303203013711607889580442965169002419112112116611142419358097476938248379445609839634260701565985526428599983616028143120877521780525613232795479993327841779154224530866684505584755062175241171304204848397545911695242671888221319449 (-30992707433462591245623633/7889500000000000000000000:ℚ) true)

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 110 26 4 :=
  .split 1 true packedTree26_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree27OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree28_packet0 from rfl]
  exact packedTree28OK_packet0

private theorem numeric310Signed323BoxG8S13Grouped4Support16 (p : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(509/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (509/160:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG8S13Grouped4Support16 (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 1 1+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18421894251/7889500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((1822282051/1577900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(2486888536529/2000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)=(2486888536529/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14124698175323/10000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)+(((845127746339/5000000000000:ℚ):ℚ):ℝ)=(14124698175323/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (509/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2486888536529/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(509/160:ℚ)) ⟨2486888536529, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124698175323/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(509/160:ℚ)) ⟨14124698175323, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG8S13Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP511D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228282885425, 10228282885428), (10458172378630, 10458172378633), (10689655186512, 10689655186515),
  (10922718323415, 10922718323418), (11157349099593, 11157349099596), (11393535110258, 11393535110261), (11631264225187, 11631264225190),
  (11870524578852, 11870524578855), (12111304561035, 12111304561038), (12353592807901, 12353592807904), (12597378193500, 12597378193503),
  (12842649821672, 12842649821675), (13089397018330, 13089397018333), (13337609324101, 13337609324104), (13587276487298, 13587276487301),
  (13838388457215, 13838388457218), (14090935377716, 14090935377719), (14344907581103, 14344907581106), (14600295582256, 14600295582259),
  (14857090073017, 14857090073020), (15115281916818, 15115281916821), (15374862143529, 15374862143532), (15635821944522, 15635821944525),
  (15898152667935, 15898152667938), (16161845814125, 16161845814128), (16426893031310, 16426893031313), (16693286111373, 16693286111376),
  (16961016985839, 16961016985842), (17230077722001, 17230077722004), (17500460519198, 17500460519201), (17772157705231, 17772157705234),
  (18045161732913, 18045161732916), (18319465176753, 18319465176756), (18595060729749, 18595060729752), (18871941200310, 18871941200313),
  (19150099509281, 19150099509284), (19429528687076, 19429528687079), (19710221870911, 19710221870914), (19992172302135, 19992172302138),
  (20275373323651, 20275373323654), (20559818377427, 20559818377430), (20845501002089, 20845501002092), (21132414830596, 21132414830599),
  (21420553587994, 21420553587997), (21709911089241, 21709911089244), (22000481237102, 22000481237105), (22292258020116, 22292258020119),
  (22585235510625, 22585235510628), (22879407862867, 22879407862870), (23174769311128, 23174769311131), (23471314167950, 23471314167953),
  (23769036822399, 23769036822402), (24067931738384, 24067931738387), (24367993453022, 24367993453025), (24669216575058, 24669216575061),
  (24971595783336, 24971595783339), (25275125825300, 25275125825303), (25579801515558, 25579801515561), (25885617734474, 25885617734477),
  (26192569426804, 26192569426807), (26500651600378, 26500651600381), (26809859324809, 26809859324812), (27120187730242, 27120187730245),
  (27431632006146, 27431632006149)
]

private def supportGrid310SharedP511D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP511D160N64[i.val]!⟩

private theorem supportGridValid310SharedP511D160N64 : supportGrid310SharedP511D160N64.Valid (511/351:ℚ) (511/351:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal
end

section


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords_packet1 : Array ℕ := #[896502683230877806688134830589866969386519226910170262137801518560143300772938279388075591369230497168798337360373488654265786240614865843202773593059633603778609415502204817649635326440882863564176087136629608467362425287425673147832823357843600961261270619548306445097634916044315526990048551892828144711451510595032923496334312638255901053728900948862999141150823010674926625890056975397227876035539740222583776,
  893099483201250150524840181982370638727546245235005201021302188422886105491226466720887967835884803758243307959068677040814100808387960190174739358898243897617312655891418592237703833547473913413391103237950687158692488809023483449682599887168845368035061260005860863341941920084797394911336702995992216261044314749478691934376771440353413226936546156661998098560441591225324740105854110742443227311278402435822560,
  937854984288688931997636427510630541289759953868891595944488307514528629505512522935669427430390352867362554087514654108099205028140502109045875598723019976312250125111680390904956780387128330793508702121884490149538072027763269984420649607980441943719386977875415516566265931847083562419437240687288130720422133457398169506442544821121086388173547748930107072625760212274742336596881198295086499511116540138895224,
  398537807776174913066559070030698379807629019682223407122754665224622769435157544805148670752074687394373806953963906422076368931828825998248431212096428919038042004611506532267339303946777827546621922320098336553761215871307557603830177360906115479674557973731460799589829467678450460852458417277417056059527163197998483527212786258569658681570786809301676650487838850068324586423681940350610058581327770231127568,
  896174993541916412225615912181227458475745242416815367735005638629088993824699305935164993933385189682573250267525364525023163090468417792759001910534947749692764560303523779208086975001184964319971667192757527620133018355822591517602424771065586108705957533901761655367097070199106472949926710169272010568249763050550990399122334121746147743268395908718652565911037585640888683148698200520350884700316523663850202,
  940566059132145164846793600449323675380400170410863619313672706650680047401983672160730964242111476908727137617879231611869508306934038064302478423329300816332740317012727940696021624339724332670462796896390974784017610508764672258979386859889019361392129849192403987816652445614098680545771588490708507847128794075668526376356670630006160700491197219449047697587664029212983570524938650111484888301004449546167393,
  398076792404899947658583644776891621278097773501943984919220251162597530933865254870593022610592707743270087114602999980237944729532825552028923968116866696933305269573329827945420865357970861058358898149710060722005697183553544977409697097026554607301042056815149243077921122425726054059029664315465899164078064500786037539563522231215635340860520092343307001740772576926574125398381460769410927362868671939685546,
  895835305118777620901697192987807896466720851592632680921184729026194648947581644519460258968383448306355051066107652488501619806321561624065182258961140918767380525493270330776904904581235978433702271233246070815255633348608456460055597960667129780975264791324914853775981104127014176470648475336682033866658127003829586197688392109051256136056818651237539669253326400670775352237402567611922318591203632597810075,
  937661810189425525779697940365421701570458237564161865731902223950904119936641570054468672825508035912430268087591515835463773630894290355506537167076336948151967702016619923496033276328579021465565326915402065679297228053751774865599840294831099395781635868498809392733884648279098050236732111750369884353670928333951588380622595607210132174939935445150778909244892770493949817648990080443854054753530300210235737,
  937864953572580136795483550090854501803306927808705476680828667682114027258454888771856404560048225506970743454017182523399434652218593550707366710501049046910748678525840115645816411630616123296229276219957808396044588515498272684373751384328188269814368901241882012564918443524140430571890576821097377683214688995574313367434799499835654232823217949906118293184079656209248224410680629483893260124972154535455844,
  894446139819801978377333733759462292224157201734416308420845002851164021356739241220938875683619834495585630719347670762296590689082369263385658982494897748762538882217128420360703095209251403871295525711481092080483902319826420379669566576912383517134181612181487658308140108642892275814886370955659238472742483692352472921257229948331978934728770764281694120284851284851339213022859860864542091275027394557423782,
  936856762763448758843920433056399841898742895306813343510261455898584120706998077974044475721436651800855858154994303463922352806194395750116702240728887489772251380690903186349004476176671976116686897255112599426236745550006941438242098068018892392379155322026645812095535362964310630174387487188465925498497512818146623417525887072324712925833921273755818362885260757431071963520465028100890551737825405747379515,
  399522123946441018907594259019147806821449793732431476195095024482280085358209709708933852266728954967613635733011981174896869915858270719332819911164454091872586474724777476024230265179330626739141374410086192596733960578631411154689294588656997844460642655327621353692164785293863767568877116914516417057010347071652249658134916189536955523960912039525293654308449494981869149682985798571337744506114059435042392,
  949604320814784005607351834547662411912318702060548470040619418470146976562855219174197837154525570949483833703852915286961821022478977879781060087141217912775247711373815015131725311941423807686715155949781093377651079326057624831259707546448143016909385872985430508631546182673500407912136115740759986051609074214268031426865488775288107748172419051025517876952365092183823484312687926338107762121099068571004453,
  942648971527424907083981623485282415419940989280631524274279509668136854439146138850141703760418760521860624789583653891118848664687569108764022256635091431159215400688944062720836031834004582969005035794885338977366133243569802763164597738293238432507278871649500166639922869616371430289411706535575977283848916262343022957770244508946249000181181743450711506803873055675723891451128598711342291685790458487737167,
  939984378295267506381976898812467884088267292433001932415062452849036362733057219596510169372534565146441644154158635075518072953705017239135048682322287101072507620242074228303181403913190736475097606931328799269534355777939065494898390021316837680189290644340275321580241179561831762399007414617015466137922232990632987910781904121183058177831524243331303494778716764020628149014179799123146203521310174220956464,
  885622915778409363402428638786479073741160002057703667051119868614302211130531413167552173957825197754931983441648233395899791467680252048300579014502315382641601669426749223641883391091760886463583628962302791992237717699442854441388546009362446556577505960508811506943232044432458804457629947382898416112033051583299421359438931765627639702431937453243239103595239153236463309608512652673280949016640667139957666,
  900791487605122788552188385366032747397309372235845402888590458878737311203697218107121229255076785221259259757954298586626270379280894038542442497196730572326689077495802717728074213798308918033245968439043292348328599845527202722124422563513122250263081409584143882237686817537103131346382370781564397517965098096459808811005775476501387820162207013896333852358412951211034882530625938165316333850767782996605898]

private def model_packet1 : ClippedChartReplay 64 288 53 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N64 (by decide) (511/351:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3462248207/312500000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996764354853/10000000000000:ℚ),(3691415461/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996100796591/10000000000000:ℚ),(1202649051/312500000000:ℚ),(1202332809/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999609980927/2000000000000:ℚ),(601377837/156250000000:ℚ),(3123233/19531250000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9994191129303/10000000000000:ℚ),(1244507059/156250000000:ℚ),(3123233/19531250000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4999024932597/5000000000000:ℚ),(1202768821/312500000000:ℚ),(399879/2500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9994191238079/10000000000000:ℚ),(622246731/78125000000:ℚ),(24972267/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9997135236307/10000000000000:ℚ),(235982429/78125000000:ℚ),(471916143/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1999538986051/2000000000000:ℚ),(1202649051/312500000000:ℚ),(405265977/312500000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9994549137017/10000000000000:ℚ),(247296179/39062500000:ℚ),(471916143/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(15997139583/16000000000:ℚ),(235982429/78125000000:ℚ),(6333293/4882812500:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9998049869523/10000000000000:ℚ),(601383689/156250000000:ℚ),(1371303/39062500000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(39987675089/40000000000:ℚ),(730684193/156250000000:ℚ),(405265977/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9998567358207/10000000000000:ℚ),(472011299/156250000000:ℚ),(685761/19531250000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(624740102477/625000000000:ℚ),(730684193/156250000000:ℚ),(471916143/156250000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9997059771929/10000000000000:ℚ),(730727869/156250000000:ℚ),(132002121/156250000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9997273635183/10000000000000:ℚ),(730756079/156250000000:ℚ),(1371303/39062500000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(11/128:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(4997636240051/5000000000000:ℚ),(10284997/2441406250:ℚ),(329096217/78125000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(11/128:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9997421517427/10000000000000:ℚ),(65836611/15625000000:ℚ),(6601161/7812500000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(9997273630503/10000000000000:ℚ),(730756859/156250000000:ℚ),(602089/78125000000:ℚ)⟩⟩,⟨⟨(11/128:ℚ),(3/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9996625324997/10000000000000:ℚ),(401565913/78125000000:ℚ),(33003429/39062500000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(11/128:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(1999527109727/2000000000000:ℚ),(329186611/78125000000:ℚ),(301071/39062500000:ℚ)⟩⟩,⟨⟨(11/128:ℚ),(3/32:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(9996839328681/10000000000000:ℚ),(50196281/9765625000:ℚ),(602089/78125000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/128:ℚ),(1/64:ℚ)⟩,⟨(9997269354149/10000000000000:ℚ),(730756079/156250000000:ℚ),(4883123/78125000000:ℚ)⟩⟩,⟨⟨(11/128:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(1998736225063/2000000000000:ℚ),(473788521/78125000000:ℚ),(329096217/78125000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(499831812439/500000000000:ℚ),(730684193/156250000000:ℚ),(17078991/9765625000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997694503763/10000000000000:ℚ),(601377837/156250000000:ℚ),(2026863/1562500000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(9998010903331/10000000000000:ℚ),(601377837/156250000000:ℚ),(11121629/39062500000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(10003315742171/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4996918509603/5000000000000:ℚ),(248876641/31250000000:ℚ),(405045463/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4997496302439/5000000000000:ℚ),(525871579/78125000000:ℚ),(12661649/9765625000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9995133120941/10000000000000:ℚ),(1051836367/156250000000:ℚ),(132002121/156250000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9994549137017/10000000000000:ℚ),(182652197/39062500000:ℚ),(730492071/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(4997354758951/5000000000000:ℚ),(525903003/78125000000:ℚ),(17078991/9765625000:ℚ)⟩⟩,⟨⟨(7/64:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(999229589883/1000000000000:ℚ),(359255813/39062500000:ℚ),(405045463/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2498458979159/2500000000000:ℚ),(622246731/78125000000:ℚ),(405265977/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(9997135236307/10000000000000:ℚ),(182652197/39062500000:ℚ),(213272213/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9994549137017/10000000000000:ℚ),(182652197/39062500000:ℚ),(730492071/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499102313481/2500000000000:ℚ),(3691415461/625000000000:ℚ),(405045463/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2497097781521/2500000000000:ℚ),(188626961/15625000000:ℚ),(1202332809/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(3498093/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(3498093/2000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(3498093/2000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(3498093/2000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(3498093/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(3498093/2000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(2002983677/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(383971/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(383971/2000000000000:ℚ)⟩],![⟨(2002983677/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(383971/2000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(383971/2000000000000:ℚ)⟩],![⟨(2002983677/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(383971/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(383971/2000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(383971/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(383971/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(3498093/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(3498093/2000000000000:ℚ)⟩],![⟨(2002983677/5000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2002983677/5000000000000:ℚ),(2002983677/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(3498093/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(3498093/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(290131803/5000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(290131803/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(108009349/125000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(108009349/125000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(108009349/125000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩],![⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(2956434229/10000000000000:ℚ),(2956434229/10000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(79671767/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 288 53 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421927540055303756268631577928926269223112964258427833538830647667136228906526235661815253983807819941914231738555074053595589124627649577598321364760820922341914876053580523474835092043075100466790625806961977050067678348092639105561164816392321 (-1038523033625461687324011/263500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422095594856557186064340161746553253900550515354913783763639842676559059770075228417110133602424696661173658044267556231638526862643567070097213472134450676391830231816860030718031776388306414641094264073354269031727657686247870620300080841494786 (-12982175100162393563637/3293750000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421993699261004445925438939283012936082516773206172896621387161570030478366145578719790577467860590265649208917210384799968334893042247669611230965330947387111991047458175821049249509345540829214713326836584330692680476130037000328662751696916738 (-1038543105312179942547459/263500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421981535344050659309486422833435409443026314908407437327188171252802440013060834160105738837798111207175125636713611677048345827805091486725693701403022368449597259298689789214913716430763954422405885682239279066716205727006089017233333896728707 (-1038539413230366192973137/263500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422092547365585709124699748208888442842087412230573786192993428861996504810495173939365278867536280456639780355147366023213109632362505954976171283784886363444340641646550732611496717622802290527568824883342808773634237759203912289047050640429318 (-1038573090828594601578861/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422089083123712477854882175645000998144465091132984185743551013314893550398736618745788904274816043345942208911452018467840290023511409706207872003172596265327117360314964079714989417476587440503000275927560665447680980656599033800794063156023558 (-1038572050650433635903723/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422064208304246414874665911168492422387714464261536984720375439142037136343508828120110382555246601868425889893519703307231234369352319544246031555319148001008709355050391731179278509551870551780548116374407519152942333976224261573219507048812806 (-519282243637299876762501/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422062723629157662476776490902124054119693824379773435714467035091988620067892611181919944314287505112393754991627386774212699066263010421322916790863564110569986222744557913810033047729688281773829590455082168294428005075806067145842524718633222 (-1038564042456930980248029/263500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422090932455840453426107145876078304354338181947543862308443413236834428097440942755405006723563887405000823014413100833686751318874733251026954977547543109666330099787848269600705299677311107482513171320977469779125990878351127652105425598935169 (-1038572601950304069062247/263500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422061134766343297666165117319390302726031104788872046213078353035104660321280540674270216243401706235880579927050197993141316557148219552488647018786830373310771097376115781560337725322246800212932484792374999326032719761760452948161544411943181 (-64910222532787535705289/16468750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3422083899784367850161210860579531297965292506371233205759089472919551644895462708154571668588501416890496866759471340521610854531929163668669828009326478256081780964886400167858204006316767098064394767201434708509526359710175555866699695173406989 (-129821311723800624728463/32937500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422105961535245453845720860529810746736847574112460667731726451019758638307779477349791872505411789182464770547758715733492552024056462632804493984438617045473887212091391993820779472092105787297168379011408038396019791188571535067337701684584576 (-5192885819821224613401/1317500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422105466643549417532731354350985189719218294738355996974059208547096457969604696274225140369413278661891495962952434538281417647810616924724971627754721980033895644846232408680929564054631635264810673610256807467474341646282731865964682091958549 (-1038577045322312310822987/263500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3422103408935970258046306707034226293495479444264754150083297815647370184253641964768468934887766449455284846300031697523868248346052626207921007296549204603520170537600685385442628452430534487457618110361181954301895329892607702072935569362260245 (-519288193924842987845073/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422108201571344172306696903637337064868379229976865256326455730714572018930653671546387017246505997353883752452539741431959408767886573430031793146465731363676476134288998953488764165469759592682428931188059167573973655835117031819341416322830613 (-32455557767573429661231/8234375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421238051734784518464620153680497905096781534516547493634974473336682188768672507494950144004954180707156818207060407861938885721268404395883477748916321360857139784325528608337277426329517191330435743977781318011792227442779483958146934078443797 (-1038313763878666888737837/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422106404333079007699842884667912762995465637667676847339661275347009734715460164381882009117137667299600425995817256272613181119754045892255615516695825923407493769699929058325512217368682443933646991153434296996641331534299658377189864845873436 (-103857731084673820185873/26350000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422103981968460688334975636030747063142869333306839803003711647979984213997465086827642561668670709252119234838642769139302397748652889151126346857558594763910731254837393831874959655051799026617128600725044006284982929577532825341406735445528845 (-1038576581980830702033771/263500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3420339562836885588405968406218253406287299868880707252322600762219020649306481523383255672742728353005115875720754651447967993724414585628235523456551719120198807410281522039389801751299418424748073302055624937469720673343237535927717977318494477 (-41521642985989908566259/10540000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422102341011783695982029678672550890835606846917642593503661435141088577706186340212179364698998089404235008227279287333930553939682001789191502929623409374578054239770372585010961277989566749138671419880650782848753240156083148945874736102924418 (-519288041315464098365253/131750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422036989260955831749364152964563377724736280498788871254110845410587370380276385306210470181577995221371793761669048912160834256407465828637582290670337467927483355515429693718050296170058994710439600455060062198143185771593952764725097544847489 (-8113720602163470777819/2058593750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422098173502763201441586743464842864596387720594863804619959770508574264703585737659479925881380910617038222155364567113498147627167479290040593142815032439268765867864263855074644376607501296790625313851999748970957205476430721094187076136210701 (-1038574822559757700413393/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422052513232057448530728629315118812184669459350846896131633215044363065629376458504833970289201008550644553884298129101420770417168986105110685478618204312279953733357713559877276679970923330884123950884514791622227664665852941464085606925459586 (-1038560946202793689795431/263500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422080201120112775153702652184439581844854904850399070389800089976706183223468800401485415552223783788395610131036326845081979090884098010221793713948565176047874199930615822828726926804158894043975352039826487341898323382556760252862399480246401 (-41542774078716336806607/10540000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3422083899784367878919787839749586079689759130840541547959776579351991679630506530196178490579419491634641641948864634546278439615960593477927668475348082136581164221998414122413678107401623379402321898914878656458610857458202213960566047867932941 (-129821309007062954932941/32937500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422107836914304543633415112885413963339069500448550254887723592372424862337298871128742860499380204318393326210873030697184047349852846884221737459636795562686133518804877376086069890636504827688446997078598115974069158244607005375860214437744768 (-1038577753008818317936263/263500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3422102731715754687093881051494696579236349371342061007633114990301404927409171363071288016558303166205938074179609122418813753510844903653970568889331081573586391672210282319920246649316452561302812130925216898162086825837442509848608827792691477 (-1038576203748142654773627/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422106248051490629334576558247999742934764458784522869085078476549520356062022694291653322347805670923671645334779734731695262325013826571576648507212462258766052312540424875455997373100255617653647005826587872847302056173197003605957045809582357 (-259644313059455791020909/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421251986843072268335353252558762893261750898902037857679640685884334855112861711655845909625557055603675108060304814031558395794094129899634987542215956339721520925887388575897905695922460964744160549424351103405298801732968942193684126420963605 (-207663600912841139670693/52700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422097886986518500388204052378358829710364362479344543708214721188970778016596019374900166719277919083337965207385539393519233943735131183689967746480766672234292931816348150161932292217086933186806115863452599089807901059577512867317021038346368 (-519287364407427793894647/131750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422105701065931744606212530521659306578509087682810105405346126892022032111879932787121277408447039237224402669926349902310571410873253028246263549917104761133494230864782642020392997203122808112625255002670298047034495792076445875909329974726948 (-129822138240071913861399/32937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422069131174276757961743139182549012902748012695601468415437822822910058724071410170775553899079756430880911643495669300724920742522256084987891438323450108060533009278847104482942014391476406875109242927958586499634756741374970371450977565544717 (-1038566002392369107487501/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3420388244551631538655520935215121281294307299797400245757183760316120321912385411098683893696147007402618830770041590233932345392096900704671191822917165740598594542835313237757817061876135454252135824726819689273821503959204109507660940097360141 (-1038055884690641878784631/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422042068412574450042751111491903704235443926701760922285754856439352294952822339774141597226333564594051349672940540391931438033229885370245203093152768830762597712752915523095901253537648349284842585629678544839350324622778796034628651182436482 (-64909862194184991042603/16468750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422057045398117344717117195040375320828398288698110580026288139066855390628511744537231250377641365451465840942829332600285036452209128917156400056798024243937014532271397169493891257579075522226214416983593728373883006124799753836125725664256131 (-1038562331316112810079247/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422097366047890796195205135002890932838444774432409411126075050743268555372486457641105193720291579472046231877289430780865054043544644628024970637715972640539347935289196003352801004080242546556351721236882325187214616882436593591961211894501673 (-259643641469415448529853/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421954863286319736615064074996039701283205316591658901759302358817149302199117308619688473630585674190230609526758586207281394195115139991640978123686347848461785093697557852656625371870454601713369131483352159634386825148339178707385653191032962 (-519265655564567458240311/131750000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3418711759860389857709259373515482868676340316558529985941532673249599842987955056730132629453484994174188769803317375694824390456720559051254493718126316466073528291773706701301294211367420342187196179647537388657242041029919028893757272079085697 (-1037547067438627247055849/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422025632798874801277938728557052047801899485921405430650304307389552134734784883957359850903619978817010801287389350643529663980875293737648660683733216857670182283017013726528064653909362184835104542207124027045898373779268309245381342513619072 (-1038552797850802249390881/263500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3422071397257306549103126280440446523024254763351752532992878078862119353097761648922839121764428792238587835677312385773572264248790790544544283290929894173930272673624767029274994384627647339537204502336497292415507177084279579448491330400686338 (-259641671419871197007901/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414812534233038157847517862084986663783221207261520418162654002989244811883662963875606951594620534944974425774219773837734365184267477387729205125047452840976590077989664978647688832749339879720935596204840039322436473542609264829347149294342402 (-259090921801263823340787/65875000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3419517912386552869675424214298518906786084035475044339593623163689214465141376277397841542508230743385268705327400279368353724027503237589327389806249294529439236079108256624995254467844997114410292765233051954039818268771823478712430628521365632 (-207558347300283335252769/52700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422062697582225864835693873988440026614658982985244418231847069167682200281298566949770479692827721071811186392559511432290976946463197458049117474293023755343339236278787939245187037149119087042681786331344310153553735562632663355088115224809777 (-259641013946459436690597/65875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422106768990118120824647375597918486350435389124380816901838022222395785440846685380428276820905898953782584809721344555536443073367586238373798351745098682238271708103995879417146860771327303926866309018133099569308476215181243340293829907190017 (-519288717289652813189061/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419500617224117337470352553494252959330228952449534662094500506185380079652652213014597340013027068969537115273677407327759897764413564946679837459114989505637951302168369847791672403710230787001052068550240049581309279484569485012316418751221888 (-1037786460802412291833881/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421254904099386819506244332161045604126624091497305221948679172077822548702975811159484510745150791033875130006111189357216272804717743083914635298701991854381941974318206492578811339953284873580936722882742089127707007082519837863338355668554033 (-1038318885588448522729911/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3407536089530089640493215138972498716935027832881124854345601867147247823681057240282912817446961836732196405580545210553327044241403181074895162092686868509183705077501071885685470531381468489575807785469588628654615676215471920824898230808490290 (-1034155356169775936427009/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421929910326058855064378132276513613742750488263453628759484034593065778557727054660402959516376256317010663015495629935340288393201592362792456542001439881769110849356479980625043991397196775915580348128106935301160990186486022548195789798277250 (-1038523749501114388787067/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421456220832010239811081573470883476050981230321529666421358788227167300045920910856229465188938154867891077646329850856918145343411729902977770712353997479795692754316387993969996950141243422334379605197908683459139727364470639127282843025936692 (-1038380000899018825175997/263500000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤288) (j : Fin n) :
    Fin 288 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough288 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h288 : j.val<288
  · let offset : Fin 32 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough288 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3421927540055303756268631577928926269223112964258427833538830647667136228906526235661815253983807819941914231738555074053595589124627649577598321364760820922341914876053580523474835092043075100466790625806961977050067678348092639105561164816392321 (-1038523033625461687324011/263500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422095594856557186064340161746553253900550515354913783763639842676559059770075228417110133602424696661173658044267556231638526862643567070097213472134450676391830231816860030718031776388306414641094264073354269031727657686247870620300080841494786 (-12982175100162393563637/3293750000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3421993699261004445925438939283012936082516773206172896621387161570030478366145578719790577467860590265649208917210384799968334893042247669611230965330947387111991047458175821049249509345540829214713326836584330692680476130037000328662751696916738 (-1038543105312179942547459/263500000000000000000000:ℚ) true)

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3421981535344050659309486422833435409443026314908407437327188171252802440013060834160105738837798111207175125636713611677048345827805091486725693701403022368449597259298689789214913716430763954422405885682239279066716205727006089017233333896728707 (-1038539413230366192973137/263500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 288 53 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422092547365585709124699748208888442842087412230573786192993428861996504810495173939365278867536280456639780355147366023213109632362505954976171283784886363444340641646550732611496717622802290527568824883342808773634237759203912289047050640429318 (-1038573090828594601578861/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422089083123712477854882175645000998144465091132984185743551013314893550398736618745788904274816043345942208911452018467840290023511409706207872003172596265327117360314964079714989417476587440503000275927560665447680980656599033800794063156023558 (-1038572050650433635903723/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422064208304246414874665911168492422387714464261536984720375439142037136343508828120110382555246601868425889893519703307231234369352319544246031555319148001008709355050391731179278509551870551780548116374407519152942333976224261573219507048812806 (-519282243637299876762501/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422062723629157662476776490902124054119693824379773435714467035091988620067892611181919944314287505112393754991627386774212699066263010421322916790863564110569986222744557913810033047729688281773829590455082168294428005075806067145842524718633222 (-1038564042456930980248029/263500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422090932455840453426107145876078304354338181947543862308443413236834428097440942755405006723563887405000823014413100833686751318874733251026954977547543109666330099787848269600705299677311107482513171320977469779125990878351127652105425598935169 (-1038572601950304069062247/263500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422061134766343297666165117319390302726031104788872046213078353035104660321280540674270216243401706235880579927050197993141316557148219552488647018786830373310771097376115781560337725322246800212932484792374999326032719761760452948161544411943181 (-64910222532787535705289/16468750000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422083899784367850161210860579531297965292506371233205759089472919551644895462708154571668588501416890496866759471340521610854531929163668669828009326478256081780964886400167858204006316767098064394767201434708509526359710175555866699695173406989 (-129821311723800624728463/32937500000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422105961535245453845720860529810746736847574112460667731726451019758638307779477349791872505411789182464770547758715733492552024056462632804493984438617045473887212091391993820779472092105787297168379011408038396019791188571535067337701684584576 (-5192885819821224613401/1317500000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 288 53 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3422105466643549417532731354350985189719218294738355996974059208547096457969604696274225140369413278661891495962952434538281417647810616924724971627754721980033895644846232408680929564054631635264810673610256807467474341646282731865964682091958549 (-1038577045322312310822987/263500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3422103408935970258046306707034226293495479444264754150083297815647370184253641964768468934887766449455284846300031697523868248346052626207921007296549204603520170537600685385442628452430534487457618110361181954301895329892607702072935569362260245 (-519288193924842987845073/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422108201571344172306696903637337064868379229976865256326455730714572018930653671546387017246505997353883752452539741431959408767886573430031793146465731363676476134288998953488764165469759592682428931188059167573973655835117031819341416322830613 (-32455557767573429661231/8234375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421238051734784518464620153680497905096781534516547493634974473336682188768672507494950144004954180707156818207060407861938885721268404395883477748916321360857139784325528608337277426329517191330435743977781318011792227442779483958146934078443797 (-1038313763878666888737837/263500000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422106404333079007699842884667912762995465637667676847339661275347009734715460164381882009117137667299600425995817256272613181119754045892255615516695825923407493769699929058325512217368682443933646991153434296996641331534299658377189864845873436 (-103857731084673820185873/26350000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 288 53 4 :=
  .split 0 false packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 288 53 4 :=
  .split 0 true packedTree8_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422103981968460688334975636030747063142869333306839803003711647979984213997465086827642561668670709252119234838642769139302397748652889151126346857558594763910731254837393831874959655051799026617128600725044006284982929577532825341406735445528845 (-1038576581980830702033771/263500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 288 53 4 :=
  .split 1 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 288 53 4 :=
  .split 2 false packedTree7_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 288 53 4 :=
  .split 1 false packedTree6_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3420339562836885588405968406218253406287299868880707252322600762219020649306481523383255672742728353005115875720754651447967993724414585628235523456551719120198807410281522039389801751299418424748073302055624937469720673343237535927717977318494477 (-41521642985989908566259/10540000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 288 53 4 :=
  .split 2 true packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 288 53 4 :=
  .split 0 false packedTree5_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422102341011783695982029678672550890835606846917642593503661435141088577706186340212179364698998089404235008227279287333930553939682001789191502929623409374578054239770372585010961277989566749138671419880650782848753240156083148945874736102924418 (-519288041315464098365253/131750000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 288 53 4 :=
  .split 0 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 288 53 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422036989260955831749364152964563377724736280498788871254110845410587370380276385306210470181577995221371793761669048912160834256407465828637582290670337467927483355515429693718050296170058994710439600455060062198143185771593952764725097544847489 (-8113720602163470777819/2058593750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422098173502763201441586743464842864596387720594863804619959770508574264703585737659479925881380910617038222155364567113498147627167479290040593142815032439268765867864263855074644376607501296790625313851999748970957205476430721094187076136210701 (-1038574822559757700413393/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422052513232057448530728629315118812184669459350846896131633215044363065629376458504833970289201008550644553884298129101420770417168986105110685478618204312279953733357713559877276679970923330884123950884514791622227664665852941464085606925459586 (-1038560946202793689795431/263500000000000000000000:ℚ) true))

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 288 53 4 :=
  .split 2 false packedTree21_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422080201120112775153702652184439581844854904850399070389800089976706183223468800401485415552223783788395610131036326845081979090884098010221793713948565176047874199930615822828726926804158894043975352039826487341898323382556760252862399480246401 (-41542774078716336806607/10540000000000000000000:ℚ) true)

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422083899784367878919787839749586079689759130840541547959776579351991679630506530196178490579419491634641641948864634546278439615960593477927668475348082136581164221998414122413678107401623379402321898914878656458610857458202213960566047867932941 (-129821309007062954932941/32937500000000000000000:ℚ) true)

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422107836914304543633415112885413963339069500448550254887723592372424862337298871128742860499380204318393326210873030697184047349852846884221737459636795562686133518804877376086069890636504827688446997078598115974069158244607005375860214437744768 (-1038577753008818317936263/263500000000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 288 53 4 :=
  .split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3422102731715754687093881051494696579236349371342061007633114990301404927409171363071288016558303166205938074179609122418813753510844903653970568889331081573586391672210282319920246649316452561302812130925216898162086825837442509848608827792691477 (-1038576203748142654773627/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422106248051490629334576558247999742934764458784522869085078476549520356062022694291653322347805670923671645334779734731695262325013826571576648507212462258766052312540424875455997373100255617653647005826587872847302056173197003605957045809582357 (-259644313059455791020909/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421251986843072268335353252558762893261750898902037857679640685884334855112861711655845909625557055603675108060304814031558395794094129899634987542215956339721520925887388575897905695922460964744160549424351103405298801732968942193684126420963605 (-207663600912841139670693/52700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422097886986518500388204052378358829710364362479344543708214721188970778016596019374900166719277919083337965207385539393519233943735131183689967746480766672234292931816348150161932292217086933186806115863452599089807901059577512867317021038346368 (-519287364407427793894647/131750000000000000000000:ℚ) true))

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422105701065931744606212530521659306578509087682810105405346126892022032111879932787121277408447039237224402669926349902310571410873253028246263549917104761133494230864782642020392997203122808112625255002670298047034495792076445875909329974726948 (-129822138240071913861399/32937500000000000000000:ℚ) true)

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 288 53 4 :=
  .split 1 true packedTree27_packet1 packedTree28_packet1

private theorem packedTree29OK : packedTree29.check model_packet1 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree28OK_packet1⟩

private def packedTree30 : ClippedChartTree 288 53 4 :=
  .split 0 true packedTree26_packet1 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet1 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422069131174276757961743139182549012902748012695601468415437822822910058724071410170775553899079756430880911643495669300724920742522256084987891438323450108060533009278847104482942014391476406875109242927958586499634756741374970371450977565544717 (-1038566002392369107487501/263500000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.check model_packet1 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 288 53 4 :=
  .split 1 false packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet1 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 288 53 4 :=
  .split 2 false packedTree25_packet1 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet1 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3420388244551631538655520935215121281294307299797400245757183760316120321912385411098683893696147007402618830770041590233932345392096900704671191822917165740598594542835313237757817061876135454252135824726819689273821503959204109507660940097360141 (-1038055884690641878784631/263500000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model_packet1 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 288 53 4 :=
  .split 2 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 288 53 4 :=
  .split 0 false packedTree24_packet1 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422042068412574450042751111491903704235443926701760922285754856439352294952822339774141597226333564594051349672940540391931438033229885370245203093152768830762597712752915523095901253537648349284842585629678544839350324622778796034628651182436482 (-64909862194184991042603/16468750000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 288 53 4 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 288 53 4 :=
  .split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422057045398117344717117195040375320828398288698110580026288139066855390628511744537231250377641365451465840942829332600285036452209128917156400056798024243937014532271397169493891257579075522226214416983593728373883006124799753836125725664256131 (-1038562331316112810079247/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422097366047890796195205135002890932838444774432409411126075050743268555372486457641105193720291579472046231877289430780865054043544644628024970637715972640539347935289196003352801004080242546556351721236882325187214616882436593591961211894501673 (-259643641469415448529853/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421954863286319736615064074996039701283205316591658901759302358817149302199117308619688473630585674190230609526758586207281394195115139991640978123686347848461785093697557852656625371870454601713369131483352159634386825148339178707385653191032962 (-519265655564567458240311/131750000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 288 53 4 :=
  .split 2 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 288 53 4 :=
  .split 1 false packedTree23_packet1 packedTree40

private theorem packedTree41OK : packedTree41.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 288 53 4 :=
  .split 1 true packedTree4_packet1 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3418711759860389857709259373515482868676340316558529985941532673249599842987955056730132629453484994174188769803317375694824390456720559051254493718126316466073528291773706701301294211367420342187196179647537388657242041029919028893757272079085697 (-1037547067438627247055849/263500000000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 288 53 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422025632798874801277938728557052047801899485921405430650304307389552134734784883957359850903619978817010801287389350643529663980875293737648660683733216857670182283017013726528064653909362184835104542207124027045898373779268309245381342513619072 (-1038552797850802249390881/263500000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 288 53 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 288 53 4 :=
  .split 0 true packedTree3_packet1 packedTree46

private theorem packedTree47OK : packedTree47.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 288 53 4 :=
  .split 2 false packedTree2_packet1 packedTree47

private theorem packedTree48OK : packedTree48.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422071397257306549103126280440446523024254763351752532992878078862119353097761648922839121764428792238587835677312385773572264248790790544544283290929894173930272673624767029274994384627647339537204502336497292415507177084279579448491330400686338 (-259641671419871197007901/65875000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 288 53 4 :=
  .split 1 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3414812534233038157847517862084986663783221207261520418162654002989244811883662963875606951594620534944974425774219773837734365184267477387729205125047452840976590077989664978647688832749339879720935596204840039322436473542609264829347149294342402 (-259090921801263823340787/65875000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 288 53 4 :=
  .split 2 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 288 53 4 :=
  .split 1 false packedTree1_packet1 packedTree52

private theorem packedTree53OK : packedTree53.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 288 53 4 :=
  .split 0 false packedTree0_packet1 packedTree53

private theorem packedTree54OK : packedTree54.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3419517912386552869675424214298518906786084035475044339593623163689214465141376277397841542508230743385268705327400279368353724027503237589327389806249294529439236079108256624995254467844997114410292765233051954039818268771823478712430628521365632 (-207558347300283335252769/52700000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 288 53 4 :=
  .split 0 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3422062697582225864835693873988440026614658982985244418231847069167682200281298566949770479692827721071811186392559511432290976946463197458049117474293023755343339236278787939245187037149119087042681786331344310153553735562632663355088115224809777 (-259641013946459436690597/65875000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 288 53 4 :=
  .split 2 false packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 288 53 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3422106768990118120824647375597918486350435389124380816901838022222395785440846685380428276820905898953782584809721344555536443073367586238373798351745098682238271708103995879417146860771327303926866309018133099569308476215181243340293829907190017 (-519288717289652813189061/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419500617224117337470352553494252959330228952449534662094500506185380079652652213014597340013027068969537115273677407327759897764413564946679837459114989505637951302168369847791672403710230787001052068550240049581309279484569485012316418751221888 (-1037786460802412291833881/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421254904099386819506244332161045604126624091497305221948679172077822548702975811159484510745150791033875130006111189357216272804717743083914635298701991854381941974318206492578811339953284873580936722882742089127707007082519837863338355668554033 (-1038318885588448522729911/263500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 288 53 4 :=
  .split 1 false packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3407536089530089640493215138972498716935027832881124854345601867147247823681057240282912817446961836732196405580545210553327044241403181074895162092686868509183705077501071885685470531381468489575807785469588628654615676215471920824898230808490290 (-1034155356169775936427009/263500000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 288 53 4 :=
  .split 2 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3421929910326058855064378132276513613742750488263453628759484034593065778557727054660402959516376256317010663015495629935340288393201592362792456542001439881769110849356479980625043991397196775915580348128106935301160990186486022548195789798277250 (-1038523749501114388787067/263500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 288 53 4 :=
  .split 0 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 288 53 4 :=
  .leaf (decodeClippedLeaf 16 3421456220832010239811081573470883476050981230321529666421358788227167300045920910856229465188938154867891077646329850856918145343411729902977770712353997479795692754316387993969996950141243422334379605197908683459139727364470639127282843025936692 (-1038380000899018825175997/263500000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 288 53 4 :=
  .split 1 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree66 from rfl]
  exact packedTree66OK

private theorem numeric310Signed323BoxG8S14Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (51/16:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG8S14Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 1 1+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG8S14Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1822282051/1577900000:ℚ):ℝ) ((18421894251/7889500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 1 1+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 1 1+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG8S13Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG8S14Grouped4Support16⟩

#print axioms solution
