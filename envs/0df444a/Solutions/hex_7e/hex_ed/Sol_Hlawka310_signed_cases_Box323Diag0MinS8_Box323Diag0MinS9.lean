-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Diag0MinS8_Box323Diag0MinS9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:32:17.167491+00:00
-- url     : https://prove2.me/submissions/2d92bfd6-0e4d-438a-b2ea-845ef7ac4dea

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

private def gridExponents310SharedP253D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229327559133, 10229327559136), (10460292484219, 10460292484222), (10692881390989, 10692881390992),
  (10927081203429, 10927081203432), (11162879142236, 11162879142239), (11400262713863, 11400262713866), (11639219700130, 11639219700133),
  (11879738148344, 11879738148347), (12121806361913, 12121806361916), (12365412891412, 12365412891415), (12610546526083, 12610546526086),
  (12857196285730, 12857196285733), (13105351412999, 13105351413002), (13355001366009, 13355001366012), (13606135811323, 13606135811326),
  (13858744617229, 13858744617232), (14112817847325, 14112817847328), (14368345754380, 14368345754383), (14625318774463, 14625318774466),
  (14883727521323, 14883727521326), (15143562781007, 15143562781010), (15404815506700, 15404815506703), (15667476813782, 15667476813785),
  (15931537975079, 15931537975082), (16196990416318, 16196990416321), (16463825711748, 16463825711751), (16732035579948, 16732035579951),
  (17001611879787, 17001611879790), (17272546606545, 17272546606548), (17544831888184, 17544831888187), (17818459981754, 17818459981757),
  (18093423269939, 18093423269942), (18369714257726, 18369714257729), (18647325569196, 18647325569199), (18926249944437, 18926249944440),
  (19206480236560, 19206480236563), (19488009408825, 19488009408828), (19770830531867, 19770830531870), (20054936781019, 20054936781022),
  (20340321433725, 20340321433728), (20626977867046, 20626977867049), (20914899555243, 20914899555246), (21204080067448, 21204080067451),
  (21494513065407, 21494513065410), (21786192301301, 21786192301304), (22079111615633, 22079111615636), (22373264935192, 22373264935195),
  (22668646271068, 22668646271071), (22965249716745, 22965249716748), (23263069446244, 23263069446247), (23562099712324, 23562099712327),
  (23862334844747, 23862334844750), (24163769248585, 24163769248588), (24466397402584, 24466397402587), (24770213857581, 24770213857584),
  (25075213234955, 25075213234958), (25381390225142, 25381390225145), (25688739586176, 25688739586179), (25997256142286, 25997256142289),
  (26306934782524, 26306934782527), (26617770459437, 26617770459440), (26929758187777, 26929758187780), (27242893043243, 27242893043246),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP253D80N64[i.val]!⟩

private theorem supportGridValid310SharedP253D80N64 : supportGrid310SharedP253D80N64.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[389265309053886289805860108472650532574217445623766918912906435077253610888731959083115338117377006511754412000726317217862609703508283683712445186695110954428605681871755769149847852334552586771233210128372315268936195109354769532970443082382053972571517481878610816486498541900560957501108654131433587575791441314807534085386959949839504900726084888478529671626203435766430677158179147316888094324469697392178950,
  925261605762481653520576502533979653328919061642265075416207586397045715544159647425449353925870452377288212579295940944984251877150503300669238874564122174342213079762921187066057109914738695153633306192400632969057946050468947906991938074482291593505801699947967043000939547723356417975472852674198171988267215629517861126574451615030336648284155215330033403021433266486710971317194633673979269235910127029141111,
  402044321245316358565015945170886340580400627025366376784076882501600396437965346618432532757965281012201466297928912392671057247631083652646191146886084101013634277025585488598231756746196838331114509067407173565732080592512556343369151007245252008177912315268676083049036811513920519753306441461432505120083155319120541493666562362511804728771196640136698895811390195521001810126871112404502436153635922273498611,
  385858625561686940251564507821664085145185565287953444428335844400513073578968364786737921057862358025399567016530242795362324072134602944529713902808362974305623590809469931942900819872740757182922900872144426364738802131909630926006299614652197869607471630138221562041851951215469390396079205434520687431481627003287712549084928370263544953103519317334200839688095572417081526884974462208176862710258754018672260,
  929493721712779121196791331589421548973054898455748363133616343210172407126860306042753431183748819942694076618529206239831758204220542316181977428474621569604615536373824291305248563006875208490556370559440244866899121337369441890289521526674962070150339243720874246160193834732926120070198607363581599351841594630493629997073754832661742770520352995380792526027650672413967739202131226407016893571079969137352355,
  387066777302379546254775712857098095098600890301110352008531443187657312232381790551285318317110791523980185906131533658511627092284999824630718385570761080087899314010635299973002205939548060533807994695786828976236670274064821778198762608417856892628665476234056087562762509560132971050178567631572207765124448299429209083429419831510841721738729182476137917017365413645900951316717287520806065138599047082351366,
  903099046583674788906322017080499180360877223955356288708816910378097116414768973948948554107195926588973971058866163777143589154865018530440846022877658692766550901392265007819089920657886520874140863181320331554056672197441045350912683244096514516565645659861014005158375993283887139704834542261566829215414971228398300718151016892346804933717433371654478127404048378148134046422515023385111029127846014468888892,
  401117430722158389721641481718218002214280519988595165083430281910433653817155472063949319436367119487387007411325692908763906761719289608884355155411656922888763479627724203333969385544150064731918005714949847023359508155552376167919976568483412367900151065595470487286999650844094595726431346993009735255089895034295324987028913130346934975249490135722450507958861734481783085867145952840310846940188533236142255,
  433139106950966558469042766136691291088798903200803679869442488622865271094108113485800044826617978791765760330215774671673080552356894979047377308956520647863124750403600941597335369263116174964814697190722305026461677061309336811084741729861043086789818462670850944321136065822265884253381349120026009190763938137074705673373041561965422923823003908377897416237934157146882450767349318046762191686440948957062429]

private def model_packet0 : ClippedChartReplay 64 144 34 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N64 (by decide) (253/173:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1152111/6250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999920779433/2000000000000:ℚ),(226854193/156250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1152111/6250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9999603908401/10000000000000:ℚ),(28356423/19531250000:ℚ),(28799609/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2012493561/312500000000:ℚ),(-3002415451/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998243384477/5000000000000:ℚ),(2012493561/312500000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(199914692239/200000000000:ℚ),(1322177759/312500000000:ℚ),(660901051/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(312401656829/312500000000:ℚ),(26061167/7812500000:ℚ),(260582473/78125000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9999363537663/10000000000000:ℚ),(28356423/19531250000:ℚ),(74492489/78125000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(1999920779433/2000000000000:ℚ),(226854193/156250000000:ℚ),(405599/9765625000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9994057002083/10000000000000:ℚ),(1080426629/156250000000:ℚ),(260582473/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(199914692239/200000000000:ℚ),(1322177759/312500000000:ℚ),(660901051/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(999955927213/1000000000000:ℚ),(453707753/312500000000:ℚ),(12778813/39062500000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(2499646275883/2500000000000:ℚ),(38086687/19531250000:ℚ),(304673539/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(10003666551533/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4993729501711/5000000000000:ℚ),(816142787/62500000000:ℚ),(660901051/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(7535238163/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1000906906757/1000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(20442457/10000000000000:ℚ)⟩],![⟨(3253033949/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357394131716853214157760995343405036770188442011952698939899431428885862990261717459023445560410708652253281970192155395000334494139013071595574164165546041504817445460258676900759848522502897155700086796994760366450771136781877688133374519218305 (-104890649301580732095039/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357840810543061844019071192202457626150510730097386885749042326551666128495032615698115014395524014355034043428542631482660184645247121808210734667066770563787687605944834367075919442869223921087772744679408661232486574028621404492221980998975744 (-104904603548432430825147/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357534342348463136688255742087458686360322502903007241051643961798169395300210267167116084473078293772944173064874120720328310553221332237002577434595929176665727530332204488497817500234795982103657961926151395008281715223305849602522170222506113 (-104895030621696990965019/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357897697041192032588143461261548565650886076195614040851250462310244615637730058757377815340144109386308306244601305099369871644002496789221601775478580809646165134106204663106543406647756646969694639841283322690303975152703236961021672072028289 (-104906380521014615403639/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353625948201265743094740449726774774676194781138912129987424051655416108196906955948042128200311321941506612416462189468722005881280868659805139698453207506578329237939418968033731792644801450807180373429246723703865200459914500187089910198780160 (-104772924773849445744717/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357752824008865146737625621455391067552049970983371458122569157067949699939441180092671037371228690332165814336524152930506867791244488324012508845583796307483879014574655201217978091200035240877334786165495146244989808041656816597485492664942721 (-104901855036727582587273/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357713180579306956875877572460767338679853122455596205473148975473924949453341483131104827634385387012123247414762350014241894818342375542984054137834217127986573310180056199824722084798269365432597417780467865734772473786779026381531491435966593 (-52450308558842961132843/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3349135952123319728890680053009929923030442972928108995323730171647405711689948405632906850059053336535484567326655689103713392256555436184177084003076466361792725715678366155026994945683444061390966523189894389263666193813299084283768332502778112 (-104632649611954627277949/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357412937601308445625944106359471160541194037927004267388404018349049467357423101365480914339972348706780069569669220281057932920293948621215669123508923091935931663346727157622126800483108343907536081711958849067189248361115449886008796691767427 (-13111404705425528388063/3390625000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357841201247032595497925289252417315612749782613433557070944918395097138517295519263624463282826264893977110029069339969287090416928897376175183021165850991436097758718033775736627914695980067677962712882480146832046999846770219252571536551739523 (-5245230953002488651117/1356250000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357616911120932349396984163104664924895549528979375716781352888657725510903239479594106302224536978428363230867354541023773397888676610365115677922344814915865915851222984254726640586200727255451546424202186215834512219014886219080112956359655688 (-104897608455968306308563/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357902984568261838456938428003465892630871468245194249752216479072592904860465029354178863314419918885504875055818205437489628149877199839682151607238523893607770834852839677005529255779864965866633298837831546397020315550090894813266029724299395 (-20981309166300973116171/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353613732190448905757061193164624236502690544153769419249186411953465429062846533232063565876726062439906947859699078244333407946087035082005405709954814570352251449705362391689337450651686627195788857860858761422937999137674691437144754432290947 (-52386272127949060189827/13562500000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357557211554213440648042983248535417190304581040225317157246202911454004975201915473998452768939845877997049327146165417962605339682896016198394704249052447609700828500301364859181160151892299370943836438814859135408489546781184038269808412016909 (-52447872206577079900641/13562500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357848806950994752684216623477124830313168388397397606439469753031139492318919880575428395147722463753424301686852899431455608064686755351727866069594521842023427529543494663614382935978886287540468477869093179370237112956176692241991203371172109 (-104904855081360383484591/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357535879117414500801752079347552973395103195076353139252090024798931525615812594442097653946162592667108800111767555898739242278768677292742682893331741596644998381080235079839746683260387377384109613411766860170603963412698614510199677138358402 (-104895078106239597520731/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357900848719889159075535011927842359495363344945596594043356976977534350944088483270779606357766656242298028145912579034501187624525238547343023100293549090283593329721365460060615300218889748407771969501622840398049169348874065587188856191795470 (-104906479914959524914681/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357694244460195210022060974376412781985087717111078614780625019224040433192891373742759330533188466046654166245007403714912929973700316279169725348520420248806752773078449294481534200550287890148156829527022769829889035216150103973761629130948736 (-104900025876762980623881/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355907945906261675895309768141588227146025463111352024844080141648984191992126834430684857043841681646288414129031877928986230954385361694285730084683176031214368190707646555876786709573433526569012546604209300648882582916897266866981497737658642 (-104844216621590264277027/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357858444315604698129801848500790238080161720441689770388905127448457759108423681604019599203672069422271878392124597483190134183926120186522973458757537021638747795810438837420428840082661749769545953340045485780350578408810740032442477796737298 (-52452577330262072275131/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356383146122330357698540853765374719018283025250935011978476761203667777262548411258038561765940296694366305567621253355709469878006161989588491976909603451535951614429140186027029708698608498132560526230815663310910261347467949290292144553840770 (-26214766271997936713049/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3353645405259005422472390179418519855622114624340500981093919103048398054169432826209805503214334651679890318389329383247221380523903876171912551571697177730037898786356969070826611969572072698606642541396963566772069520745710629118430387718406413 (-26193383216201311186143/6781250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357241340417386660753611270107296810883493314660417954735072631480878779656312213840903892979777452408112454371957990231974284204321351948154901004669163560501383927392665447595739526880957832931739146867035668996046076505779784010165665537962112 (-6555367371407620677339/1695312500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357878448358903790570615664547585365118771244217618717406446282552275111790946269873091964094537379118015387866996986699373691348475267164517713234252982554351203339247821829431212486758448486788911106129397788415374786534090252601175739883405591 (-104905779089314490372619/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357782335182116930874608609700317349693391694688318241073944659044166366850808352063683966610343383273206175128316804628349507730058986627696225517972731444893681620632493176335697614869168513804722430535097745316539962043100789498635157567258903 (-26225694309792191269143/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3349145016455438832151426253737153774711845552463917893748138190710800716691891616119499241519437198499600384913842518396510664895988936633605235669336923990054971491910464294378721717514802646597741949341616139242796758320903410482844877474578711 (-209265866902945629591/54250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357392074009273572662507778939688061944198557446667853039525167695779297637952021668935506209696286488519562433130365218492039497412727978406456615565492368092313076678547828819845881434595007688929735993105879732924272284745418557585869362249984 (-52445292548206862077593/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357522412853891696557580333940134281748712843558315648996705249906301122548719630679046300316376083843822812474738532285368135961334494777937610599449921069636904293887610475851754617439449855738762820043443656433976865106963567241614941686677783 (-104894658017346214419873/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3353736595565761126077798735479319530665853460128714707133851562450129370130012367190544114052126464489099945600390516276457885485009349226519840547224815364465408016330084971041566512768228671119334889969797915844120230664332909499907240181219458 (-104776381083156868826337/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354030378904778668724632692008156257688310412338763609814001725020851896275299558615022748751012284947799102317391264780626661933837235389596548476288846129026724213414657456623904254085362471549459521455333483708189348699069978680438094190428442 (-209571118794459044607513/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353573645963057513368992877847131551448864898964061794679270366634370145038500641766125864619907867946393548064898564534546651805875311437471833470940833377048935348128844939345523948835478541400459912452672760541311070339657303453480859065467162 (-52385647239295772381169/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335800001398353567069553757449326933107032222845524858764993590725154691346412390815072381781819744049179682211905421670031245296543901869457518577271502552681294953525026012674375578970907598203949102429973742967953037478787741093333074639667482 (-104216011546883399927451/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3349731984054052092593090749959206373494579774349766781742754634266822027274163229941765214288284045431201881045594321418137792561827463129501979417608086889306668700233289550739596843312404048636946635632085479052549673924729324328575804614459674 (-13081408883829694011333/3390625000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357518115110213900238647076404917199857122422119968503561020303735696410392758365319943819182368893528551909196628876513710589829392389217199112083418043840664159537086127482870394528432134763841473315482198001473978077390956301455900487216611456 (-104894526056973714715593/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348599854181688794399312239125149016462086892267272579446539441366187578987899127786232530481913042266402060314725712784211930210999649091744727293446595861979258505523174200914071834654848069468001999890281841634238620283658685961290091169693983 (-20923180214535569317941/5425000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤144) (j : Fin n) :
    Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough144 : ∀ j : Fin 16,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h144 : j.val<144
  · let offset : Fin 16 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough144 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357394131716853214157760995343405036770188442011952698939899431428885862990261717459023445560410708652253281970192155395000334494139013071595574164165546041504817445460258676900759848522502897155700086796994760366450771136781877688133374519218305 (-104890649301580732095039/27125000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3357840810543061844019071192202457626150510730097386885749042326551666128495032615698115014395524014355034043428542631482660184645247121808210734667066770563787687605944834367075919442869223921087772744679408661232486574028621404492221980998975744 (-104904603548432430825147/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357534342348463136688255742087458686360322502903007241051643961798169395300210267167116084473078293772944173064874120720328310553221332237002577434595929176665727530332204488497817500234795982103657961926151395008281715223305849602522170222506113 (-104895030621696990965019/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357897697041192032588143461261548565650886076195614040851250462310244615637730058757377815340144109386308306244601305099369871644002496789221601775478580809646165134106204663106543406647756646969694639841283322690303975152703236961021672072028289 (-104906380521014615403639/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353625948201265743094740449726774774676194781138912129987424051655416108196906955948042128200311321941506612416462189468722005881280868659805139698453207506578329237939418968033731792644801450807180373429246723703865200459914500187089910198780160 (-104772924773849445744717/27125000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357752824008865146737625621455391067552049970983371458122569157067949699939441180092671037371228690332165814336524152930506867791244488324012508845583796307483879014574655201217978091200035240877334786165495146244989808041656816597485492664942721 (-104901855036727582587273/27125000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357713180579306956875877572460767338679853122455596205473148975473924949453341483131104827634385387012123247414762350014241894818342375542984054137834217127986573310180056199824722084798269365432597417780467865734772473786779026381531491435966593 (-52450308558842961132843/13562500000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 144 34 4 :=
  .split 2 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3349135952123319728890680053009929923030442972928108995323730171647405711689948405632906850059053336535484567326655689103713392256555436184177084003076466361792725715678366155026994945683444061390966523189894389263666193813299084283768332502778112 (-104632649611954627277949/27125000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 144 34 4 :=
  .split 2 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357412937601308445625944106359471160541194037927004267388404018349049467357423101365480914339972348706780069569669220281057932920293948621215669123508923091935931663346727157622126800483108343907536081711958849067189248361115449886008796691767427 (-13111404705425528388063/3390625000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3357841201247032595497925289252417315612749782613433557070944918395097138517295519263624463282826264893977110029069339969287090416928897376175183021165850991436097758718033775736627914695980067677962712882480146832046999846770219252571536551739523 (-5245230953002488651117/1356250000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357616911120932349396984163104664924895549528979375716781352888657725510903239479594106302224536978428363230867354541023773397888676610365115677922344814915865915851222984254726640586200727255451546424202186215834512219014886219080112956359655688 (-104897608455968306308563/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357902984568261838456938428003465892630871468245194249752216479072592904860465029354178863314419918885504875055818205437489628149877199839682151607238523893607770834852839677005529255779864965866633298837831546397020315550090894813266029724299395 (-20981309166300973116171/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353613732190448905757061193164624236502690544153769419249186411953465429062846533232063565876726062439906947859699078244333407946087035082005405709954814570352251449705362391689337450651686627195788857860858761422937999137674691437144754432290947 (-52386272127949060189827/13562500000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357557211554213440648042983248535417190304581040225317157246202911454004975201915473998452768939845877997049327146165417962605339682896016198394704249052447609700828500301364859181160151892299370943836438814859135408489546781184038269808412016909 (-52447872206577079900641/13562500000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357848806950994752684216623477124830313168388397397606439469753031139492318919880575428395147722463753424301686852899431455608064686755351727866069594521842023427529543494663614382935978886287540468477869093179370237112956176692241991203371172109 (-104904855081360383484591/27125000000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357535879117414500801752079347552973395103195076353139252090024798931525615812594442097653946162592667108800111767555898739242278768677292742682893331741596644998381080235079839746683260387377384109613411766860170603963412698614510199677138358402 (-104895078106239597520731/27125000000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357900848719889159075535011927842359495363344945596594043356976977534350944088483270779606357766656242298028145912579034501187624525238547343023100293549090283593329721365460060615300218889748407771969501622840398049169348874065587188856191795470 (-104906479914959524914681/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357694244460195210022060974376412781985087717111078614780625019224040433192891373742759330533188466046654166245007403714912929973700316279169725348520420248806752773078449294481534200550287890148156829527022769829889035216150103973761629130948736 (-104900025876762980623881/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355907945906261675895309768141588227146025463111352024844080141648984191992126834430684857043841681646288414129031877928986230954385361694285730084683176031214368190707646555876786709573433526569012546604209300648882582916897266866981497737658642 (-104844216621590264277027/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357858444315604698129801848500790238080161720441689770388905127448457759108423681604019599203672069422271878392124597483190134183926120186522973458757537021638747795810438837420428840082661749769545953340045485780350578408810740032442477796737298 (-52452577330262072275131/13562500000000000000000:ℚ) true))

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3356383146122330357698540853765374719018283025250935011978476761203667777262548411258038561765940296694366305567621253355709469878006161989588491976909603451535951614429140186027029708698608498132560526230815663310910261347467949290292144553840770 (-26214766271997936713049/6781250000000000000000:ℚ) true)

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 true packedTree15_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 144 34 4 :=
  .split 2 false packedTree14_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3353645405259005422472390179418519855622114624340500981093919103048398054169432826209805503214334651679890318389329383247221380523903876171912551571697177730037898786356969070826611969572072698606642541396963566772069520745710629118430387718406413 (-26193383216201311186143/6781250000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 144 34 4 :=
  .split 2 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 true packedTree13_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 false packedTree12_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357241340417386660753611270107296810883493314660417954735072631480878779656312213840903892979777452408112454371957990231974284204321351948154901004669163560501383927392665447595739526880957832931739146867035668996046076505779784010165665537962112 (-6555367371407620677339/1695312500000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 false packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 true packedTree11_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357878448358903790570615664547585365118771244217618717406446282552275111790946269873091964094537379118015387866996986699373691348475267164517713234252982554351203339247821829431212486758448486788911106129397788415374786534090252601175739883405591 (-104905779089314490372619/27125000000000000000000:ℚ) true)

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 false packedTree25_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3357782335182116930874608609700317349693391694688318241073944659044166366850808352063683966610343383273206175128316804628349507730058986627696225517972731444893681620632493176335697614869168513804722430535097745316539962043100789498635157567258903 (-26225694309792191269143/6781250000000000000000:ℚ) true)

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29_packet0 : ClippedChartTree 144 34 4 :=
  .split 2 false packedTree27_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3349145016455438832151426253737153774711845552463917893748138190710800716691891616119499241519437198499600384913842518396510664895988936633605235669336923990054971491910464294378721717514802646597741949341616139242796758320903410482844877474578711 (-209265866902945629591/54250000000000000000:ℚ) true)

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31_packet0 : ClippedChartTree 144 34 4 :=
  .split 2 true packedTree29_packet0 packedTree30_packet0

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet0,packedTree30OK_packet0⟩

private def packedTree32_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 false packedTree8_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3357392074009273572662507778939688061944198557446667853039525167695779297637952021668935506209696286488519562433130365218492039497412727978406456615565492368092313076678547828819845881434595007688929735993105879732924272284745418557585869362249984 (-52445292548206862077593/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357522412853891696557580333940134281748712843558315648996705249906301122548719630679046300316376083843822812474738532285368135961334494777937610599449921069636904293887610475851754617439449855738762820043443656433976865106963567241614941686677783 (-104894658017346214419873/27125000000000000000000:ℚ) true))

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34_packet0 : ClippedChartTree 144 34 4 :=
  .split 1 true packedTree32_packet0 packedTree33_packet0

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet0,packedTree33OK_packet0⟩

private def packedTree35_packet0 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3353736595565761126077798735479319530665853460128714707133851562450129370130012367190544114052126464489099945600390516276457885485009349226519840547224815364465408016330084971041566512768228671119334889969797915844120230664332909499907240181219458 (-104776381083156868826337/27125000000000000000000:ℚ) true)

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36_packet0 : ClippedChartTree 144 34 4 :=
  .split 0 true packedTree34_packet0 packedTree35_packet0

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet0,packedTree35OK_packet0⟩

private def packedTree37 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3354030378904778668724632692008156257688310412338763609814001725020851896275299558615022748751012284947799102317391264780626661933837235389596548476288846129026724213414657456623904254085362471549459521455333483708189348699069978680438094190428442 (-209571118794459044607513/54250000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 144 34 4 :=
  .split 2 false packedTree36_packet0 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3353573645963057513368992877847131551448864898964061794679270366634370145038500641766125864619907867946393548064898564534546651805875311437471833470940833377048935348128844939345523948835478541400459912452672760541311070339657303453480859065467162 (-52385647239295772381169/13562500000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 144 34 4 :=
  .split 1 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3335800001398353567069553757449326933107032222845524858764993590725154691346412390815072381781819744049179682211905421670031245296543901869457518577271502552681294953525026012674375578970907598203949102429973742967953037478787741093333074639667482 (-104216011546883399927451/27125000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 144 34 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 144 34 4 :=
  .leaf (decodeClippedLeaf 16 3349731984054052092593090749959206373494579774349766781742754634266822027274163229941765214288284045431201881045594321418137792561827463129501979417608086889306668700233289550739596843312404048636946635632085479052549673924729324328575804614459674 (-13081408883829694011333/3390625000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 144 34 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 144 34 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3357518115110213900238647076404917199857122422119968503561020303735696410392758365319943819182368893528551909196628876513710589829392389217199112083418043840664159537086127482870394528432134763841473315482198001473978077390956301455900487216611456 (-104894526056973714715593/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348599854181688794399312239125149016462086892267272579446539441366187578987899127786232530481913042266402060314725712784211930210999649091744727293446595861979258505523174200914071834654848069468001999890281841634238620283658685961290091169693983 (-20923180214535569317941/5425000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 144 34 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree46 from rfl]
  exact packedTree46OK

private theorem numeric310Signed323BoxG0S8Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (63/20:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG0S8Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG0S8Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114249074312, 10114249074315), (10228906074487, 10228906074490), (10343969302308, 10343969302311),
  (10459437079559, 10459437079562), (10575307747641, 10575307747644), (10691579667199, 10691579667202), (10808251217751, 10808251217754),
  (10925320797337, 10925320797340), (11042786822172, 11042786822175), (11160647726304, 11160647726307), (11278901961290, 11278901961293),
  (11397547995876, 11397547995879), (11516584315678, 11516584315681), (11636009422886, 11636009422889), (11755821835962, 11755821835965),
  (11876020089349, 11876020089352), (11996602733195, 11996602733198), (12117568333071, 12117568333074), (12238915469706, 12238915469709),
  (12360642738722, 12360642738725), (12482748750380, 12482748750383), (12605232129332, 12605232129335), (12728091514369, 12728091514372),
  (12851325558194, 12851325558197), (12974932927179, 12974932927182), (13098912301143, 13098912301146), (13223262373130, 13223262373133),
  (13347981849190, 13347981849193), (13473069448167, 13473069448170), (13598523901494, 13598523901497), (13724343952987, 13724343952990),
  (13850528358648, 13850528358651), (13977075886475, 13977075886478), (14103985316265, 14103985316268), (14231255439436, 14231255439439),
  (14358885058842, 14358885058845), (14486872988595, 14486872988598), (14615218053893, 14615218053896), (14743919090850, 14743919090853),
  (14872974946330, 14872974946333), (15002384477784, 15002384477787), (15132146553087, 15132146553090), (15262260050390, 15262260050393),
  (15392723857959, 15392723857962), (15523536874031, 15523536874034), (15654698006664, 15654698006667), (15786206173595, 15786206173598),
  (15918060302100, 15918060302103), (16050259328853, 16050259328856), (16182802199795, 16182802199798), (16315687870000, 16315687870003),
  (16448915303543, 16448915303546), (16582483473377, 16582483473380), (16716391361203, 16716391361206), (16850637957354, 16850637957357),
  (16985222260669, 16985222260672), (17120143278381, 17120143278384), (17255400025995, 17255400025998), (17390991527183, 17390991527186),
  (17526916813664, 17526916813667), (17663174925104, 17663174925107), (17799764909001, 17799764909004), (17936685820587, 17936685820590),
  (18073936722719, 18073936722722), (18211516685785, 18211516685788), (18349424787595, 18349424787598), (18487660113295, 18487660113298),
  (18626221755262, 18626221755265), (18765108813016, 18765108813019), (18904320393124, 18904320393127), (19043855609112, 19043855609115),
  (19183713581374, 19183713581377), (19323893437089, 19323893437092), (19464394310129, 19464394310132), (19605215340979, 19605215340982),
  (19746355676652, 19746355676655), (19887814470609, 19887814470612), (20029590882679, 20029590882682), (20171684078980, 20171684078983),
  (20314093231841, 20314093231844), (20456817519727, 20456817519730), (20599856127164, 20599856127167), (20743208244666, 20743208244669),
  (20886873068661, 20886873068664), (21030849801424, 21030849801427), (21175137651004, 21175137651007), (21319735831154, 21319735831157),
  (21464643561267, 21464643561270), (21609860066311, 21609860066314), (21755384576756, 21755384576759), (21901216328519, 21901216328522),
  (22047354562893, 22047354562896), (22193798526492, 22193798526495), (22340547471183, 22340547471186), (22487600654030, 22487600654033),
  (22634957337235, 22634957337238), (22782616788076, 22782616788079), (22930578278854, 22930578278857), (23078841086834, 23078841086837),
  (23227404494189, 23227404494192), (23376267787948, 23376267787951), (23525430259938, 23525430259941), (23674891206734, 23674891206737),
  (23824649929607, 23824649929610), (23974705734470, 23974705734473), (24125057931830, 24125057931833), (24275705836735, 24275705836738),
  (24426648768730, 24426648768733), (24577886051802, 24577886051805), (24729417014337, 24729417014340), (24881240989072, 24881240989075),
  (25033357313047, 25033357313050), (25185765327562, 25185765327565), (25338464378132, 25338464378135), (25491453814437, 25491453814440),
  (25644732990288, 25644732990291), (25798301263577, 25798301263580), (25952157996234, 25952157996237), (26106302554193, 26106302554196),
  (26260734307341, 26260734307344), (26415452629484, 26415452629487), (26570456898305, 26570456898308), (26725746495324, 26725746495327),
  (26881320805860, 26881320805863), (27037179218994, 27037179218997), (27193321127526, 27193321127529), (27349745927945, 27349745927948),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP127D40N128[i.val]!⟩

private theorem supportGridValid310SharedP127D40N128 : supportGrid310SharedP127D40N128.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[908731189969436057909500344845768896339243811730873939071313734182924893775466887102607089806541127908441429069016874137656502229771588232678589319509444370466865671965155382544778979555906207905119641046055066493366886244756113826063261029400637328282142971464088616558027685938634531001877243968147604720230782380891084042357529909846008940255974088285003819241230555113325001625025100715269148518700917104906750,
  926392995410926008822737107433703530706264025360434281349608976994932358191446758428346085297946608294931564625261931375827990620937311105285221752317432800979197481631707931780710533697645489645372131722751959971237227487960604262965590408069336849979036396608282384015344182605445735791673430913267460346947518669516421256015526172487266491197214827892066251776602324659837717686655828311413378461245428574360228,
  904153383164054015791389247551229221684024375524728507171603548023271991283964743611650201807982820483219465503689389550126027109197090876684592301906432834398102378464349081377214593012977056550256057801358586213572281866685165807219976735803055256188979068097950213537625323567287016372897458741751770594678946624764397319982067830279261339832558371409501145278478690827519682961350714685935639008367148626536529,
  923275357301460667876743344490236055627981511038512738724164020130283803736624801113886690962047538504872263996595988850905915010283818838543849137772057516508064757692189121693153690525692972402411052316140669547843202775265465029696915679606767338775038971250818506224484820308965702534772853254502563725074210013328928061504062320744119008039750732501798325304617963193303753937985353992817013167611352649203067,
  909281726050201549753577827117945049836492182045530657289290951122746966931624971219378615311475890156303124100394923984610622146536258161653909064482465763870997027968081344774337255111496703419170282688069898136617558641091818531141872714259482436519349960371262224857729330679350856419954712979255461697765220597729295147598639862145369433330337659594396731778368476435661446624339264691118800815306899143157507,
  924555012091251417883656495460618671318534621035213715930264053086923181862173984887569809312334152057467263801718779651486645831086420908645974986744917433415613903684450322245120169974267945503391476860631329088482562371238949050778343077280484110337568341901267233788688564802899412733119867669243214016664935035812941850803720457159813582161968470045367453721017180266448864937293025432626426404490022797160625,
  938724903548693267403064133795554593018404500969925457246005728213211991932288221060603579376914899736601097318673153228833591016535546167205624159173732115957903014264977460982969045094399611878060070622529363611034446284529846859321868639080094583959450040613526923332623623140344311914158079986332796316591442087004445683715673240240582984292401449184319996373719683659497267523689310587899169275743032480049534,
  414858586234363701428403505009706873214637838048378228154898898774121757118947762477561182417840911027869742743967824345362820090177742785052257322016610614626013892789623089609943502815514332651286945674471737036609865599290175219663391833570256836271266983404006318897842482596178278930001603468386026598345905897297008660432355919914244857584366970021936840042398007174997089677600393353829880690435500151746641,
  55499198058043667939425774581237686597791125118941564944417960062050662303084794343161721807752594877613794853543765051683819958530461489201171518586690775195449075272973693229619152256124464604778910756538810657442324059148198845162]

private def model_packet1 : ClippedChartReplay 128 137 23 4 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(245972709/312500000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(54945241/312500000000:ℚ),(54944587/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999923589013/2000000000000:ℚ),(437000177/312500000000:ℚ),(54944587/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999235941147/10000000000000:ℚ),(218497493/156250000000:ℚ),(13654803/9765625000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999658097237/1000000000000:ℚ),(3910973049/625000000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(195527867/31250000000:ℚ),(-292671883/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499145450947/2500000000000:ℚ),(195527867/31250000000:ℚ),(491477383/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(491477383/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998633205283/2000000000000:ℚ),(195527867/31250000000:ℚ),(976813689/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(10000983838511/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995860276377/10000000000000:ℚ),(320266973/78125000000:ℚ),(51228527/12500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(54945241/312500000000:ℚ),(54944587/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9999617955447/10000000000000:ℚ),(218497493/156250000000:ℚ),(13734849/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999235941147/10000000000000:ℚ),(218497493/156250000000:ℚ),(13654803/9765625000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9987777526491/10000000000000:ℚ),(1987658927/156250000000:ℚ),(51228527/12500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(245972709/312500000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1998633205283/2000000000000:ℚ),(1831479751/156250000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996953125297/1000000000000:ℚ),(17435832749/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(174631219/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(17419356917/625000000000:ℚ),(17289663093/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17419356917/625000000000:ℚ),(-6509265807/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩],![⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(43441339/2500000000000:ℚ),(43441339/2500000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩],![⟨(280433031/500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(280433031/500000000000:ℚ),(280433031/500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379249252287764159190999794527683203587478014738606025699111318651252714941022899361179980003236548488497664099560680377780490001282900280923393892434091529502392733178103883465024862833633111070151432266776083461389875987693108192519543938953472 (-11100293006852456574639/2852000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379377793894116160245818135398344895658426573395468901064968083034222691640484758315868784586610898613156247771700358584988300642183011541860050032351944712752505016734741533925787041841184533099571699549418586941074506628313483083333859369787523 (-86724338700732247578861/22281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379457836114242202961928049242655341583176091354163181002269151127579858793958712617945605621712393994913652549798589877240091143365385853900915871372076239440230493613188509651451942577522796027203827404470680508870350887798029905800557548425347 (-1387622280554722047482157/356500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379146549237338732793334611601178469795172823338527643230928183119571776304380132149612055833284307780593981837386345389044498708893486025032801203885294820967080340681208259668706236222369240447963142126663089471277943159685160693261204528365696 (-1387494488488034943781311/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379382951186529593039902256577226191797131627192537181367772186479272008083607675014545292056482802458807539329354529042543086728678157084140759911367790046399845082129784746921666469760773017991433705459746286120084941139651185951524694869459075 (-1387591526708581453151907/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379466718117842324688680209056303007043993269445278815432661465227103107700394222101026875652739311630748429619717815234499311409139164536200681855961624170866953301487258718777372886509815315989132387645168944852861544899884962871847394489507971 (-1387625920986240147187011/356500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3379400324489758367971754598147163548973339965127960521315317770929120017799582986642372618990539831825403902708687373673482412477593970456422761399605171870096426674405336732192759707267229593303052395939612902458132535142292783853532294428832005 (-86724918080057733065697/22281250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379291396222734050806571685883728884303640459557307298143650809344334024711361459440055368035436507061847789925005094191462661254148954461586124704110750557481847719183267188716371768695412610131013921798955686918009487281864889447565633758507269 (-693776987993893146524181/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3370322083308706676255640792691935831297349361086846651003754398633293710413781370138206491249987494272855368160327197836885356033280577527524867173644668900704538267972150025108133030804853183897434498141940332154002618252255479900832778082398469 (-27677422036332720536613/7130000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379145767829397393451270606017653174506740404998453578145651694843838219452035235650401599907739330052282341417983419537100269588497313518519050249955605126574005493911944111536999812351898066888119728524822693295185042033441206728827595559157890 (-1387494168957958822227921/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379378158551155747859101728265868572156705610070472288504293436472221271200926504541045955879604350517988901860968625357053938821915261109241799000961573539856193462950505908835781357216912437538304438853142524706192419599633511288151666674098306 (-1387589572770301484152761/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379457784020379330273467384982297332665138027885011161603985595957529275461276409859299428058144700717544681005798562641388386401604808653938815343558765505041936909720769391792351521628501560067080015134270811243261756380989909540771774557073537 (-43363196095677447078441/11140625000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379145767829397393451270606017653174506740404998453578145651694843838219452035235650401599907739330052282341417983419537100269588497313518519014139334709565990232698176503429374791511199319101251161891350080173825211666261695255340330768876335232 (-1387494160435041934245147/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379396912341748062459827649442685894621052737234271723842982205705351660948659152870000966106694628703577852725512198102948319093560346948357795661599983828743339398161365544988300334637818712409046208339268886464445968744636602074203593480417546 (-173449663379259612971481/44562500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379247741565743556808645185399845734632902723649789639550092276696595306210743630124256900868876622696331641991747792367469653907310316160617051520875482119328973403378259888200632769074319545871475928145943717648713474465766012959677380986482954 (-69376800939929102606283/17825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379468411168381961644285953608450108634883053442527993447656721461887817082798024496496620430261340660393334661477961404915342012427470774408162851006902623827324027803710349839412827651262976725163246373967734454090297649389159519693656234471690 (-55505065733604695132001/14260000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3375232607093758156080776667186729377294403847379853849771209321710313182594675818581278531609021814588310554576720300704929301298828571951538379555611623119196644178524402647207383277044394141546576066655504051951481517909443993941298413802696970 (-55435494808337092359177/14260000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3378880037035474679444673192966427753884120541231238024007556693675131626092997145594707787736711728189248398761740690722536135993578817129356106591946503688516817312011493657882571608223003705442483134539321101090790508674723918448065560582598784 (-1387385022151796586529851/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379387040554755918568704139587567635815748280782507380769681507721492634294843727763576284680181750981114754281746909442228059721388771547386272271758191903442142927580733957137910548593052571948545141705409345996228892087038155783752457159258376 (-277518646700652605844963/71300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379290692955587008374209497747216246405897120786074142619301144889724237509739441096263702788099927343249858249815550423326940260859449302648121121196001118455352804368142961035258135949101907332792226912755962103863714041237919989883785606672648 (-693776834384571177938673/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3369908770601593488161450545370288095554574675062464403320117712498067724404799865455582208231607634123411594550283598699806488827996561383387661429471223055518704480233821572395440153359328008675445077137985709471146976938735404265797794510205058 (-1383701397912948248533161/356500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378971071060642280784496902467402138758316846932191221040334279452201385733734455430785679122141071733487555016966599418463570344389304741499374795084519165899481827433327881510101612442062360352403424111720697535561152091764925174069088924483713 (-1387422424143673444592817/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379085807793363968220381891792401639830648957591092553512519628886402229008696502749805151520088898782456981542538605557086539342217283922054442806511099835687446918443036887033354120465983044228357445678208656993897859733539411566926935829066001 (-173433690215022090734313/44562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3374981462581407215024988726909361972156522248521283817977488759591997595006025152604273002292083562175552113522270118453052322355923553687819637162168694660890452067547395790851897453125511942902983201723202439804394113241354334163862923018842384 (-692892131686707546451131/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377129370683666708358080520123074726945130351261125873241383796277340516899168018741170106694537808629057775850982847442334214551006496117326229986050457399427015166812664350365001902101179697583905722494180555641881410653887900921517940475244816 (-346666550564311953298389/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353391734194311120995359409951808835290793774327550974551376440733999112724000832626924827087883488423323524328234246621082109188150283060244963612803134155681941205123992247938354891589499808658022463043192853672832642716499565169883342845063440 (-1376919401187313616191839/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379395740229835851893471015129397075838186782987303247219802042979527220067457787347127732830158752511607035990693518596302052254901468111677262586087845183163015713628665371752325125895305595444800747902371696347292062575216729081898485222514816 (-346899197858647310364927/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373023775219003889799433857818895502301016387400572390246109359369494650735580730160410409020133603817704716034165196573128453185215732188549757174774395825332425748172182137918273841669721000336605581566072102228400825909494568461516321641541907 (-69249021913969540562553/17825000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377966284635787868059459004832175765607364128118592687939318409815390884431381694282725018099320444086341929958294674001801794977419212979259949850098437983498201416151514720490551145992938729391717315595988936065078899646451125662418115544244354 (-86688116292491840793171/22281250000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤137) (j : Fin n) :
    Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough137 : ∀ j : Fin 9,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h137 : j.val<137
  · let offset : Fin 9 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough137 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3379249252287764159190999794527683203587478014738606025699111318651252714941022899361179980003236548488497664099560680377780490001282900280923393892434091529502392733178103883465024862833633111070151432266776083461389875987693108192519543938953472 (-11100293006852456574639/2852000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379377793894116160245818135398344895658426573395468901064968083034222691640484758315868784586610898613156247771700358584988300642183011541860050032351944712752505016734741533925787041841184533099571699549418586941074506628313483083333859369787523 (-86724338700732247578861/22281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379457836114242202961928049242655341583176091354163181002269151127579858793958712617945605621712393994913652549798589877240091143365385853900915871372076239440230493613188509651451942577522796027203827404470680508870350887798029905800557548425347 (-1387622280554722047482157/356500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3379146549237338732793334611601178469795172823338527643230928183119571776304380132149612055833284307780593981837386345389044498708893486025032801203885294820967080340681208259668706236222369240447963142126663089471277943159685160693261204528365696 (-1387494488488034943781311/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379382951186529593039902256577226191797131627192537181367772186479272008083607675014545292056482802458807539329354529042543086728678157084140759911367790046399845082129784746921666469760773017991433705459746286120084941139651185951524694869459075 (-1387591526708581453151907/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379466718117842324688680209056303007043993269445278815432661465227103107700394222101026875652739311630748429619717815234499311409139164536200681855961624170866953301487258718777372886509815315989132387645168944852861544899884962871847394489507971 (-1387625920986240147187011/356500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3379400324489758367971754598147163548973339965127960521315317770929120017799582986642372618990539831825403902708687373673482412477593970456422761399605171870096426674405336732192759707267229593303052395939612902458132535142292783853532294428832005 (-86724918080057733065697/22281250000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3379291396222734050806571685883728884303640459557307298143650809344334024711361459440055368035436507061847789925005094191462661254148954461586124704110750557481847719183267188716371768695412610131013921798955686918009487281864889447565633758507269 (-693776987993893146524181/178250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 137 23 4 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3370322083308706676255640792691935831297349361086846651003754398633293710413781370138206491249987494272855368160327197836885356033280577527524867173644668900704538267972150025108133030804853183897434498141940332154002618252255479900832778082398469 (-27677422036332720536613/7130000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 137 23 4 :=
  .split 2 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3379145767829397393451270606017653174506740404998453578145651694843838219452035235650401599907739330052282341417983419537100269588497313518519050249955605126574005493911944111536999812351898066888119728524822693295185042033441206728827595559157890 (-1387494168957958822227921/356500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3379378158551155747859101728265868572156705610070472288504293436472221271200926504541045955879604350517988901860968625357053938821915261109241799000961573539856193462950505908835781357216912437538304438853142524706192419599633511288151666674098306 (-1387589572770301484152761/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379457784020379330273467384982297332665138027885011161603985595957529275461276409859299428058144700717544681005798562641388386401604808653938815343558765505041936909720769391792351521628501560067080015134270811243261756380989909540771774557073537 (-43363196095677447078441/11140625000000000000000:ℚ) true)))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3379145767829397393451270606017653174506740404998453578145651694843838219452035235650401599907739330052282341417983419537100269588497313518519014139334709565990232698176503429374791511199319101251161891350080173825211666261695255340330768876335232 (-1387494160435041934245147/356500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3379396912341748062459827649442685894621052737234271723842982205705351660948659152870000966106694628703577852725512198102948319093560346948357795661599983828743339398161365544988300334637818712409046208339268886464445968744636602074203593480417546 (-173449663379259612971481/44562500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3379247741565743556808645185399845734632902723649789639550092276696595306210743630124256900868876622696331641991747792367469653907310316160617051520875482119328973403378259888200632769074319545871475928145943717648713474465766012959677380986482954 (-69376800939929102606283/17825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379468411168381961644285953608450108634883053442527993447656721461887817082798024496496620430261340660393334661477961404915342012427470774408162851006902623827324027803710349839412827651262976725163246373967734454090297649389159519693656234471690 (-55505065733604695132001/14260000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3375232607093758156080776667186729377294403847379853849771209321710313182594675818581278531609021814588310554576720300704929301298828571951538379555611623119196644178524402647207383277044394141546576066655504051951481517909443993941298413802696970 (-55435494808337092359177/14260000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3378880037035474679444673192966427753884120541231238024007556693675131626092997145594707787736711728189248398761740690722536135993578817129356106591946503688516817312011493657882571608223003705442483134539321101090790508674723918448065560582598784 (-1387385022151796586529851/356500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 false packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 false packedTree9_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3379387040554755918568704139587567635815748280782507380769681507721492634294843727763576284680181750981114754281746909442228059721388771547386272271758191903442142927580733957137910548593052571948545141705409345996228892087038155783752457159258376 (-277518646700652605844963/71300000000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3379290692955587008374209497747216246405897120786074142619301144889724237509739441096263702788099927343249858249815550423326940260859449302648121121196001118455352804368142961035258135949101907332792226912755962103863714041237919989883785606672648 (-693776834384571177938673/178250000000000000000000:ℚ) true)

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 137 23 4 :=
  .split 2 false packedTree17_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3369908770601593488161450545370288095554574675062464403320117712498067724404799865455582208231607634123411594550283598699806488827996561383387661429471223055518704480233821572395440153359328008675445077137985709471146976938735404265797794510205058 (-1383701397912948248533161/356500000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 137 23 4 :=
  .split 2 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 true packedTree8_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3378971071060642280784496902467402138758316846932191221040334279452201385733734455430785679122141071733487555016966599418463570344389304741499374795084519165899481827433327881510101612442062360352403424111720697535561152091764925174069088924483713 (-1387422424143673444592817/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379085807793363968220381891792401639830648957591092553512519628886402229008696502749805151520088898782456981542538605557086539342217283922054442806511099835687446918443036887033354120465983044228357445678208656993897859733539411566926935829066001 (-173433690215022090734313/44562500000000000000000:ℚ) true))

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 true packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3374981462581407215024988726909361972156522248521283817977488759591997595006025152604273002292083562175552113522270118453052322355923553687819637162168694660890452067547395790851897453125511942902983201723202439804394113241354334163862923018842384 (-692892131686707546451131/178250000000000000000000:ℚ) true)

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 137 23 4 :=
  .split 2 false packedTree24_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3377129370683666708358080520123074726945130351261125873241383796277340516899168018741170106694537808629057775850982847442334214551006496117326229986050457399427015166812664350365001902101179697583905722494180555641881410653887900921517940475244816 (-346666550564311953298389/89125000000000000000000:ℚ) true)

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 false packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3353391734194311120995359409951808835290793774327550974551376440733999112724000832626924827087883488423323524328234246621082109188150283060244963612803134155681941205123992247938354891589499808658022463043192853672832642716499565169883342845063440 (-1376919401187313616191839/356500000000000000000000:ℚ) true)

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 137 23 4 :=
  .split 2 true packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3379395740229835851893471015129397075838186782987303247219802042979527220067457787347127732830158752511607035990693518596302052254901468111677262586087845183163015713628665371752325125895305595444800747902371696347292062575216729081898485222514816 (-346899197858647310364927/89125000000000000000000:ℚ) true)

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 false packedTree30_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3373023775219003889799433857818895502301016387400572390246109359369494650735580730160410409020133603817704716034165196573128453185215732188549757174774395825332425748172182137918273841669721000336605581566072102228400825909494568461516321641541907 (-69249021913969540562553/17825000000000000000000:ℚ) true)

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34_packet1 : ClippedChartTree 137 23 4 :=
  .split 1 true packedTree32_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 137 23 4 :=
  .leaf (decodeClippedLeaf 16 3377966284635787868059459004832175765607364128118592687939318409815390884431381694282725018099320444086341929958294674001801794977419212979259949850098437983498201416151514720490551145992938729391717315595988936065078899646451125662418115544244354 (-86688116292491840793171/22281250000000000000000:ℚ) true)

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 137 23 4 :=
  .split 0 true packedTree34_packet1 packedTree35_packet1

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree35OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree36_packet1 from rfl]
  exact packedTree36OK_packet1

private theorem numeric310Signed323BoxG0S9Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (253/80:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG0S9Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG0S9Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG0S8Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG0S9Grouped4Support16⟩

#print axioms solution
