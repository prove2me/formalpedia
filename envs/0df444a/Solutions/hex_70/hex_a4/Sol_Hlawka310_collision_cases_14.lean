-- Prove2me | solution 1 for Hlawka310.collision_cases_14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T18:24:09.251455+00:00
-- url     : https://prove2.me/submissions/35529e3e-27c6-4ebb-b0e1-72e5f2e05ec9

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness
import Theorems.hex_f1.hex_94.Thm_Hlawka310_frame_310_bounds
import Theorems.hex_4e.hex_0e.Thm_Hlawka310_collision_cases_Split14S0
import Theorems.hex_77.hex_8a.Thm_Hlawka310_collision_cases_Split14S1
import Theorems.hex_84.hex_05.Thm_Hlawka310_collision_cases_Split14S2
import Theorems.hex_ff.hex_d9.Thm_Hlawka310_collision_cases_Split14S3
import Theorems.hex_c1.hex_08.Thm_Hlawka310_collision_cases_Split14S4
import Theorems.hex_25.hex_8c.Thm_Hlawka310_collision_cases_Split14S5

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

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


/-- The `p`-norm is invariant under negation. -/
@[simp]
private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


















end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)





end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]











end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4





private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
private theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

private theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩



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

private def supportWords_packet0 : Array ℕ := #[492636971420982554006021041562950650100408961470514596596287828727209537941766426600405728176173294811808967556199177733199814202385425197458856051786733108313749564551531148536161190627579758767063164404384507229241085012873933267797360851903332101322027476941320918699520656707007392563099102177171099352518299881777299254053798843018305111740084479340125960366547901593971496282712290717917129104431318671824882,
  544909766855163314421850635673835781670908407705747702592081788267160161837684362866119806586240542242682735542970318148918905214813950554050816317165817586510061022095530660828590199159634133734632714980516489281859919100926101160410320546808042713729641645640273804820643838817820223447829069411288359705304202772279906757664164100857036367978655853495002924657918802651706647254234160754770299589961525761285940,
  636225789456795904865521175735411753212595090434225937563475571557562843851798156019003006522571574517682279776689602074158456469802497105195534065385913236748049759864585898062535475995501908987977096544847140630565086465407983677882730999584972958664613816119789678625298052825260722391119074217488675070017553043270272958566707705362611251964882531358215506283903280838640512155546238757604814809033026690660301,
  679545573859571793524992555204346115711776255893152617256371827847620173714440242160783009907554325861460735128749913826270053933939501105536152919093360275517559283927999652265523398509606405458673511504202991989718942716261907040819400150932198610800951919090675028729498074458145602413063000247321762777510938114243246801485560719984904328738573891599970048963082687766896614538316815064088623959459588689201217,
  300505839610704769026568236611081731144959302345742293281983030619923228490757109661831754124972609696742549577947924403439413847126994372110615672811605875703059255067614650482480340531152077127135363670142112510922256604340730048277977902014549247730555871720463286629812058545893169186851007232284518008085864481908679209805828459244560806511774012611891477121093093022318351899064898776861770938926465412879332,
  638416051227518126430018427815120055560255206694393721961710100121296423737737721532510016043473678482049016550340486879212664420240823501321256123946347245798853790532478370686375019914804493806344235627399230241887482624269583858598156713985933148179146666657862103016598784872986554393985206204972507844943074007052129418505879192116008409305601848230486193467750359211335441771538044466524413974798854546485882,
  482460775325464108051819970978389786502097301793133919313935099081973942875848314973260317599560107078062358321422564140229138957448248149533083400482926166330286610306832813751807824819871087907370028830681290946973187563860301329365965608425563234277058248726023476440508983495706312032304895314153623410403172710960389089241685313428827558587315925175336765896346783630158463077680394244809334250578715827302708,
  487616894047422999436849480463916437990717027679197681045305548665169075124364988050536841363944224259899269318393654583103232152773917574267654940960763378756171728273500783905639840877125841273717031648483102909519313969222714381285187325156235817607945695620958696462291418160540147756621337467644194207371813857546411143427300202910095161729167376043573062523556764228092680150569673994615046729293995975741163,
  665575433759114199320920501515656118716386741118251953559558823887627779668047359441571212701525673939579624652754371471491347988043258389842691257956778490633714352654513599326083220481701200877190038264216863153709656447305322340299722674838157083958942273755641646659584026009510472168768759132472296640621629007520681141292496687468183340972908108408343364930894716744127092160354926248606339986457273960338249,
  735058992950916500484911728945585018034017729068896912996256162250654744171601256635261283603332363202861774056402224276489277862282286051648602756451462201323335644136047139315345831685458990736821012415247960642000444941696560596198435472836197921041554981691353194484313813482848577598885921578941591524221863410840832061831926842482620214014719804864312128354983785056653040746385364547686129659593952952559298,
  705464749740730748845798631923585334381430398304209001179337822732737386554304040402088666199288594296802240635498731178251949530291337813152015869530912576383114358055753855275736146263271218942627828928230507743584457261656486610500241849272392067373965786023143454506795936261273421224869218347141197989454171297383491795790830253233768517362648597134847088001714144933854602551624700653028260568791114418831763,
  620456619207071853324173776798617885249879702270894185463918239418681569229137686576657386231257519483894093383343490242589635852826201196998707501186723710081733443726954531435487782936363332781084811456241541892420292100772838732274366927324967147225922078851714272227586730634985489982912927845346700138791086690911979607967906394875021498018060262991181854283741876282424225273917879252886560774292596795896143,
  418624609159251507811186287134088089069955981897618000970613996794963369144294789236668348295833686573813944802199109605923171488834761628580763691030005803391708010275722024992378828205396485829365001753771172416723781828265586152643317597314780917117977343053572842617584160864184394688401343317651605793093199775453296009741374435230923052121057320288666573593076857428735415588375525756490098662720269880716207,
  523433459706938475142116755869833318445929700825325918648730885498565830592123991886084748809869123499550721883852769704354727953944243425927464279372659222964211902719710858603959317177139749906441855237566917216613478780111545599708332647805434288160743653090231486470802342098243725269897108914385519394210677777601106712020520942644769469416227483377936189052288046985811590566264443589376456509979124866983771,
  496530375901284024857468550643773461619585111908200663165810074040088302661254779003665827904073780543107611371810842764538911518122500762864236983988004158659433588472081799589825186671920128842056068660682269706500825079064708003497050688015404367411961393386232351019575988765811676913024572910120038416905915789035538521613159535536122583379985595109061405253046970152127442946248053045397853880251672633659949,
  574282911648288021145791848947732263003675663303101624303705427956059588522150144890959139685093869110121934769599623099168994691496334742040110316985409087584852751521107117721230697656260103993231399019541342501391265703032952032506566218045643391808815069534485911134212554808348148926931831575106710765709953063143624100083917386511798338728450033881627232340058823931616181019573879087044135886000626257682907,
  676053928432573305852311055622054952316569912786461658798986685607468453244976228144569528247113224250335578686276854780425551682174780900556135799260808401465403545287925785135756564073810273600723388761166023164563360933246511500702081833139690783123640728519831186291529465387170387306347440969416784697606985204877302536405922228741095314091305391242848456424914182621775187543144671291967129048859175565218871,
  343495028358237836202008002946804348288412945922999831890410063358978932376638008744870030692374466684215408887821201314807259313356123866488963405011813202149902564140431262430758835563693059577306394909790285779331210240113029071280578909295192541946623331507043144483482873177576792178790335548384299336458058578427509898241848403890062556380765258874826590742838580424274946762341512615414138641469611733731529,
  492770395491735598008115847206035672163221387016738371082177910937663323426433852939730130891715458847080683058324707043021602882883177354853128857134211521181622642405483637725362144776728255685052937092681738329025109717380865347223214758415030387224999521857401184879706620120978643215845284208892946709738535456229410249772483674645543947957858914602217992296740475918539568619432623827351992484015603647205365,
  98959256613646454368951977439769619129137580420691075028764960876949578978282612527423126814400013599226189984989267844948415777578153540936870290385650263184074839487080561425901807176162629769907598752925539291917356784164243078677910868722134184993017527415199285848646144612248014390551047092902654055478960522291214417458901293080546121938218320602928565751138050365508979672348271673168630026631955024761333,
  689242529502710355194492540538511238919408991504630614580013625670075109769694461362909644904787000665494886129483155012416718945431094015818943506178776723876562921713465212589472226764593975635686876274166974533889593214361982144536188920565579278223107856899943945713520390688422489013541067622299704272629981181588548729905645530193582130411099411367603559912864839974362910616563064303645710128718896257863135,
  669867058067007146986770669367822347131911175479309197589269879729997505135759802047571104810050652128227397789722682800751853277107658239645771635530901132033272160044899670457635643342534652322318469696120383709872470032116787891441138629228656191921435714217037584654254133802892347005395139363034951807628325445875817689088253120601312291652040911636875629346001008436561249286574940691179449298562542378627777,
  668770581438952900796313313637782421675425065399740857029107227552271372980802798259119597822022016353017133654324182950660282300307750705496458314202347415296701685251460041825675124451141003736466008276444831933009973048221043875958214473636302888291248300045997269880576030872477106583919571614610895642851731079260524502168308415724656241618568512302830914623274216281231378140189500064150829677772164023784492,
  505162492493886348088454779208573775295073275699724815975655646255884070761363255235340010099526250439203377017216871491142185440772446358517225043496118757028970964301217511611869479852574957318344898833511178715082568945539450098553100057496661288877464856643184137980706341053479224965998868106938479840946466698782679170425224550800212320865396694325520472528982134709212762255462509979250823238178364409060586,
  752579020961969809825988166223204554140643976441049525441582096971507814572230044140943481534492829575719029297255617053867268354246321747565244620460335038190119110308723632892240868997656588226222734450587022041449694529617017081195225083422474866702145117216221928822248743224661391395036362244464825539626896553906748697576197159836247507260231229675887555840241525070289453823807427343088130146563490747065920,
  879399697043370037834993801754856770587268098157318407958032307846182907456244278520413485717459386908513337532406086533893212224794832906217289409598141122625751361079495192267608035640940397175175173135720724601763050986938144237250683586550354782374334047228452064814667899601557968201248381110006417350118614725421279786168320327123018677088423777513721513871722489860276269627448641384605442421242493475145779,
  651191702923346442095953920498783522659946070334736310068416629998398837754352677850973449606546559276052418523904734998700629850378962759835093313830272248932314830027550051779078988910600689956733087885697612027089421461811181002538634201542990253779705120267444700585980245154016427122988855163523798017267952746008534410613836754779497516413343151659401632081421663961931920337513026227769841302554534271355987,
  678557713077316308885469498176950913697174983493057439545275301979790711219684735147109010305417506719924228715538450663260859229550980010766208500154769159371115297623885734234904340219834287245502876513625136416386801129769223987565900340505329229889972704120508254728876647886299066180146945478823518734597580805116571762259503789798524980208401171582063672666299744244564089128271863963061811269610301745398774,
  946930130384733886202534795755381409456073157697452408307451013321360123383600945082523103202910078093547307441604139409191491445842600098810036368483904671004856908172409217838570588572212708614691924351398024609822094748197782492411118905131070205764394871840529477858400976371238722772292059210455188712998717551299430643420518139737970573819151660143302286142672593184750861226723009063937509384367792240302206,
  497378491262061257896901826506572280802797371718000529402524081182980689032028332835149719119625866938534683785205717984686699226696922233714728111924104102499675864672623545268082050770016769941794731028306239535062615025788499989239700197573351206509775318687101486005136878670171736376005363882598334359363712156894475973458659796702177977041827381011228174446297982186231166517496617295847848223894870955699022,
  546087248764296534829042674774674472907707025566712572651553403281292426308424024732620643412370189242124830356930791397380981238312507477948567123221556348661785108451465454179617572492006921205690998803350690380022961177845325993964562225405133973360134231193681684371418645449845774895860629646168564197229837280299359383296244541330434859330975518344112256190046120247813425988999128779835542134835023977610388,
  467516371163123715057576392687648479686064636205638438900009458003576574596272199602899078581890859639032142907578795585231117194853030011503571639162873607001690620766715233558014004741152199611772126360655464929027365105686135707205069579505716533287536560898394105207040309868174565098676320748508259670229879960624877349751837645602902738074162806684696326076216815726204873462729401760887835930029596828441972,
  490364653217028732481774399819747480454671675951502695849851205100913222556272482376043283139532022737833358791933608239183046558729947570047824777962093090729262515471289534784503260953394399444889968624795050168172835204876271758969062688140501542173640006783413768785911215834906037595805543490387045989451014096080698937793855728552482649847034874672821033326252424017694766142139329344286746481866973840935347,
  714980230664818428605960477763904897625373319951005498708533137474823236617022399828232031831164733457129295434793165425122048186319924948836712587698283767669288969034677431533339035159923807635531685492117064163979820202005859402856252413878273148797724556400179641582988633769020354314180485120198908607089096430836581756418281650625311987198652818500786690317687988608710392419964817634638837284232130666774427,
  687599414907335437735062172593652269637412077812611721103935275755896594160512233754385200511449498021265756617115511604504611874484040844777911608400583008093169114948445951321390461412002272916778071022165680284695104756576576423023019805222125581093610297433737010623362919531528013401418004065255369423827370666951164281923256157345300771552904011853304574432296399905816912179553266874709267409123250705573135,
  337192699795429374245380787234797845822276404298898304384442819534227404490519996848252929767423928688218365503804535135179606388323521223244839358422815468988916575129044364554962563832235684114650119236684956848903590983387540348498527808463262560051739851682831675876242145228478664752226299018752292633246070763345572934594072571160542540460502065378906687213302178574267647535934968044087861108197040515785526,
  713003940435061114364617033883816524868494918755461810755832506219958275524201941845201457033754220414541535048499509961286648160472445035311378992222242821969598883423499103472708697761354199690491522774553984782823810765011865232234581058388941221545987747044611059773245701597225612768921659976486428748915193078748771877827783283914379498226525004367329101291059151182567267161892033931378387599918259318783570,
  984765775238219194980138868212320266788668597186084514628388475722060874298109672085530923672969528140293289475894765867467633264110700852675579793515731690267414579056450463480381192434559705604185481918060102536198298623493299484412486955796011648002217562172804329825512122512301569670928813092405291461260605136647435339418436964342820383801601551144188527915503780171916415793529583191573897202660393551622062,
  762545568207123744125590883450222325048624290021243685838004491594896978897034176293343214070403575858544807762781681880516312783777284954309405263343103904929382735670483603864975833563931994890038754222703424666768934113982388707638938951521226623330125508593727945942742288219192524154056823503679691945252855529234669378694584232554304050908827165812592076928353860272308900459217304819696817085515842392524011,
  698462722943825496826186811951634904789741158981156444390636974105879472029162916612138395495495887144663595547015810204563450859611757290796384824110697060798480021299904278208717810435026689788534950159942036105995781263294578538988513634361805074236416666902449699758955742817186782781152504221196985028519310193332548635180945095246184178717169495687606732023186937758416499604877987506905998301064790133454925,
  688505948141204260645340183821716125056131496907599253087839661336182650865589121286649016088223909169120176173216054115826093029682502030324929758807171834509497493329369863151524088628778164294243616383564910283496148260636235032038365167467704807716373105445174624734095721238455763599441027538352260396781978630432164217783037799218022001967725771734491332809049127080031495679734269271582593604926682455423727,
  613480326279822236478203671092019563656143890557641984776330503926364664792829711748812628167318470182823164747022487373914521920192254429734779881266313345540905424786068043759608388507411151232984376756087359823855771956359852579730136649355401380573048401488670034388390787025103032672611550840528570016364931977607677940712046236132899037177612366340719648112697568256986728830070979546000846129251561998026678,
  504357303270709710745470228887209944451854283953555510603318058645340969959938663779959686893779364409539659585862932342664074182431479532296719713659621644827856160926419122364006839109088589987200060727849165751502632615840869693066060651549918557257714386011651637069191172959087002972768547309671802290699443797683986140380033372062882462666504154431017548127793905520515357458366807160351853830605653318042892,
  404760948253999284691054688324565723352012398866118376353157401835644491712881061536914572510428928656250687118301390135830520493428963819753303930317805607791723274031040412145877945841666284487786857726200521420558165427777768994892459930662470610143587277793272546589442268699644186931730099892767783511381448841875846029256279842999585829151116176296281388473779573699911997265609758407291166388379042358102007,
  212926683231111576026932222732187895540697180416796077938047856076662704778146]

private def model_packet0 : ClippedChartReplay 64 707 38 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]






















































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩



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

private def supportWords_packet1 : Array ℕ := #[693372311552538531529624659478000299290830124365295756441390144303627611241116782557918968564781131597008781058337890178311261831157602920433254899997207776237135581080187364484416832865568907126728718291964950934447592779145672537031863037163098650060783469847641398345811008106412655973382209262893759502834604646871241283118081771603181791151651089146213191811441228822798665277896233899548822566444560114202569,
  582356062519950082193634106726781310343316393731448916208517977068131258142891796062755035425975576349350819551012492041095415868205971147663973733151756416997521981779155586343225469962889979246252973162310211236333582052832470100177662488542410539021556612738620797860863884730155462345363250454251523930675534456145452849038820855957244075901283532793303849881898933914567573380570265095386836950439283881715863,
  681838320172664589379210473915405864683785214496638355582625422340505194697312811539811833253118468456908675256879828251169422070927307646216646875688600620913292535994485785369121033911944621833854488343123166443758854026487082752979952709278050824614122685724492147208275210585066034085516380702253757212108413113193283508185295210212883003022101086498274785610845462303581018194561727116342874541110504196212994,
  611384315189992962108746013147570867936684622596109522761228220402690308035581078345600997891876548125072057349572421003434882097002592160957215851130160283523571201613404693662429266812681420553948950319188832601270197629593045367891151827570324215024427989109051033601613044245892070580192749205028989115683952966500297004899703584952359068996051964852663850521037665677255447360075548511907322028712212308543542,
  285706458606897890997509673315824435319126035945374005165444937035400962105337364085405015232028292666943711654382510574056569092743476479673529555558205291500170875661516379808391720294911766535978158164502641835646649949614525420340581140958110291600648837194792968311331380713832365932781681273845763738439642107421314678826707579116797096599094262667902024044342538095459362092452288067182465794565322472236218,
  497968838774638745772038425060958765573963929613620221236028546677462677417804893788539442134878181156003771808226068143961970572581650937879916527662371285341359616616325802030023346342592532408793247328013634676769417591866637945661286343272196215062835756976079141978215829171446557775663042632205391857224226642046102549823499474241927505445367522372767830158059700042065376610410343731581350399637522937850996,
  691210888507120506279266324021942745888985771006137086785414024960279864361617400260244257444030084509778101251134168514680044067031259055971174107058833285491675852114888352845719968650800092521381205111714156995866457576577462855453617751261490652129167132793064127755705536708050966841797757319980326181547538926005110227360826354319537904324900990503314787325133784154285354847486969140188165251679581775392689,
  544631540488845151681355814963924448068822435517930958023071797896685867213253319770701730449689656391209804097455129005774390297496634684224545995939656947744146557885602332225949259281629005645187802627082609988315770477300918518574688707957380057604872693752102226301942719615237417105795271442462290678756459580971627271200019101630553806462728051509368795423795525853714298235126930934777496077813416647481008,
  654256016542641081993999898331757339760116327606750549066070880982905407565145228012451130924728760760508637673093503378396834979096916169841204513557467742279548706648388952699509585215752994589022338547630624909961482057833732506123104188166803777651893286939146243417153097230551333984571055073831304188354979637822585402702299800495484687244724220092191262564420188177550098110012400096577059344813571044143238,
  788308375729017512486149016003941444194509686077786386083803069061992864922623599722767998527105648464434262095975815396106446010248884801770777972550715923727696591914998321786224680551445083085666474090030599189861073335816400188384597632905434267777622117397989720321119172618913519069454258246799618713449094815973430885596490542095917643162193748938577872717252642147550670610290690826470833714783445647243526,
  568567895262242021957050968716087404647433838792571561562872832524407145112392396552382371450886996046703513591013580103271667728447293115132499372876104315894105843910831894401467799456788870175009369669470627947653273765312897406419528797665490545733621996677150400717899354772353618302859480674194295780166670941095859118524674850263674797525934772770088545392874705812823246950772304217584959353190585104278734,
  431477512260860575847717077296095014730744236270380192568067179211338205005183477681504781467635905409523588401446401195115221247740977890557907945717043603593322709454291377897347539528598800733675641212618728225163602175299466414525354163962073101302119268497487129412254245323821719569335227078993814302233397329624903916096698116346667335870821525830670448013808988726535568179719557457952933286661993488335089,
  1078637887204468296077098604819103895422997120789411383112339163584540606829154533019415984278819563256924212743782298623357119628965233451863255422294989636042281256194807745568491244653271015286736979834073347617573827408713794644761076639741478232365921538034686239249210044945520520290533909832695033920490179270780483696847141902132731897576310868940950051995056697752747279679704958256938267371505498903630982,
  643283205185988247870537115607573108974280732416967044289545889252825591179998106573869925767239652882451389986773455131449294009424498039781508262541114914461152250402687294739539978399422044555660323449114097266562366164892011895849604326021765185596258176177152290731345918440177704226423920008180977320974488590370175749945788505152143496181821837023781755571078256410647630145778741986319458842319272624034411,
  699811284461477649050447473726432054673059304179556753228908494288645967791628883936435476574335721571021827170035251727618728552397877373928944266064232391261308884120483186308565546246862472585914526079185360267619402618620717594011926034064447260026753263451657222674610762727060325749281353045092192833084765511552826304051941900586051587076919661067109232759401201611844727324118287510634508044185268540151365,
  677846112023263324225623072405138379044153683529275380124857363259712375222258406890825174537279012295163953657003399160344754116543262315106206388720839638197107422143533871860229048773943028921598203208199857049835844704513136890756515904651592450520756733688259680655640198294056651805286160564213130855665721498574433153251691384855086376406896854033152433912480972366651332000672939973215694901712464558275494,
  613970249959665694788067054087226277438913656179786524787190580939050189126709706542865109117244497313509110400771312059608162054193663913941355219885933195738396890708809522809975112010380552577914130041114394689167630137685910331814764951568998710493572922285227880627138708999967925118525868449274677074537889942795213684538630142947482821419449580845145867493260723950687829736354009649983788802498684345930949,
  635569721631633144721720816547316352131341695793414650964983931657459010423228820807126790600129453549885734740385930340368101529804780954170985922867622713070893552709904684723190470082317779339394969632639518959596236741194546238272654896978455225423462784104515081048601076761690661393559878162233702681761736694141974491017975529877948433227584886801055349103842081256058169549591760591735732895594400296456602,
  633675563821184081088717098683593701657266971240226375705978435409827148500992989035319742036207797807287987906164001777673275976577518806197362109818075236324071130463244135600298890897133296582100041317647162997141220107989653899639481416290514736686449540790068613501733305853982377258814356172808029177178586108175505174037022980482582692887046225466135909279455302499168448026004810640601813709245100927336538,
  495540972864807915518007436258652454668008690938178747738969570726672470898714649499492008584580188328662759357280722002134626725895963171462965808956180676366050262819044449892636976884165439143261296693390402759219692950945448106374873186311276128289416724201742427839145088734884715774783516915314443347105264137189446820145046285494997263113594109583516105681369156614395418733034297871577528635807464539899034,
  728330459153856955727399061183914853406521775602256471080434471286153317808056333943429925026654859535650183712298374685093848013535148665213860806366797388306642905579992515529794921906352901567103584261515699611558446302191660664728622200051055958009500280178455760826746704913233962436959130511413423882534412031204991137375844689068725529001133334917298453029693159534375144611963688918877533687488513709056942,
  1025716065018102413796146547763242980972140340860065324045366170042166507647506225989239888631105394505874723528783810487401760802357806462193115299992376931809513501758483459518293487221718417500657760652465595131686417177480801731201095601070401344846037731268439164190056231311714180488472442160016643615103450931564657086626485844314767426878456475270436247137609701535767140103829610931201500351645199172389517,
  659352211614093443662271470397755754245393220574884090890331565604142806242772944256834376803382145583888633405996100683246997150330979389007803791616418175275017450206478578952818904970618296355231403992554393984800671977509508500478455664909264725385961026022504033030256313463291889613221389994248916219813157720640683660042273070101463601509572737005515118274408030710449096352390569598201805788798206907212081,
  643256473264789255357907491069395553416898839382810348368275795769734912552284908402692017879847296563369612354722614263428407402845310921493532372197813405732310169135194352428363782703871680938862538857687211830903043651766510727583298740735108059810517186949664871497808281513083862067903134028390362952081422897305787559567877927839540833681428651231992403777535443595644021687790479538117793656229428112077368,
  692318080028706295098488137773799237790419070368475944186639499315390295132602082249322158615583082090457809607233400322470284801825879717438398827762162776701253649015694428030035320746393941178996026440703044478740258475010248124451163385365925627416056843406156464034937591366425209050091781478412359786242882315461997516874842293891064689410632763057364424002012721230393402851890898555578922647477177523023589,
  641339282533891805834310572057512764388575800186175280678563253320535954454569860470873575430975941220337040514653463045888669336597473644095174521585169535635185194717384818409745175547701337823867664732813389820612340046987856125033236947585243665240797042658110728967529513858161655976762340008152881659567988811169784579982721996901043801726982957956369835441636007576159510462023101595436667875573874802609760,
  650089082760831373913398791638863466917003378535650980462485186625849132743281279916500117499963609997376136952334909863530629643148956697623067868678892273891444021852921033661729895083507844857530797910666614141985474886369613608308881113141173232564636615196372276829167990314718661275760174023449210082559211733685271111709156242980040352162648128584862766091247736586445499397997960627410704298347351842986150,
  533891304076180718337153911044614961315060471498643833731833271509850577782249560355565672341348999283544603977880785044583554763335373375537398686854336140741823112703550047673266327400090989785582399341754094526589606258054566474407275834132574343610702592435076856669527801193044045280288476700072777818891996546571766880622027409378536023827462006758517634470987442166471281296634351136309297276832560983932962,
  734391640051004838046932160511466099607363535932726136280298550798946562118401263003137859421521421781786530190480401075205670740727535842095122475667097694831199371723780068031243994736019739382630865593384405636553032099364350964798127666760573858153622096305127717928209865248060180822066879764137099837140719804599722686633851890056450934670310259562538428684142121549605046814582751427931444433389991889383437,
  755553558910981666154285749958661590551953618896607502663377419510083059478930514857115491609478993994567362418330783344963060772133731268617246606842742513232694890868944805436815844430345622049094447805495857233646015819739808537736574411501932464301144742607931213631625948258370352778056556313286421422912158072083133003804895255385733469551286590237764372240919839656745653653657894656940840268111090111126288,
  686445208489786005775257408901214110361311058650093329914977275120898827037170710830813439722449362781027516518613733004189608546806596270324120133133868094703605386151888368484291681237229776554783524858775064839569146534251742641943941667700203924963949139843301571604410892076225096643065215830790453588298914167737060021092423812274600286017928534564185367425447423764780790681371346822432667804190193153854556,
  694034909845984839654595269960301481424890827966672876099693679044924596708959071254812733232238108389372083104359778913016357313822284659537078139176557663151052845007950973520224466941794635351613413678179729695369393694702454295587726833202703913278255240964966243967795537641644884193996434214847740296975361246822067143005264629350618756805605239319048706760632486123918850796349730763915381600316286685990007,
  772283195068218884897512356201609979748521894903715739691225683587043174526497631427518421726863772709704637607071919883519199456864236995703656526245582582836134059388624103937879277083337466515274337701108432278055805710676038179190677566051763663065740743097063191313077974708854948227652317562348215663662932753547053089800837438367904788081572529975810490144176168909869610063131638870390373042304615001399789,
  398330145928919252545101481524965175740228907683372245545882810486149328780179142552489407267048060395812016416435364687923446635731268357088950345766465126858820811383469179964829747932317657478585466970831154625361963689536358419592030487854273512300053848200557397035644528549255261314991584272229139293728083623499711826690189346908416985520494171210634147965919992437419082403332636538191234723545937317453381,
  791639116439829394775746526553956969793082156580432841273916357858200150722901125231855310980627105190012867852368973738036259473300355467537437161010518309680511208375753609247073877919096875169996317648019567391305396618878760173947314743906025840834436772186860560276895471279628953645215205869888501745177832300347163816345488870224348905623649000285148523619741599773316145284043813745694039869757806170420443,
  611501648918781210590448866817811069041040921605676864003477899695828413678802865992965722788456936849752520130502496337176126836223765883576659812097493871301851905636093050633259697506433187794404938250771125235508511953789344818031946850985696422472129131119530189394133108243792156447846986576205167419803385468898098088792009525521027490272210362341745280808624291906228773568760529878914374628632204824264389,
  751508446030390559226885655946946844897396564505327988217816323450616404266872194200551266144459710972514118502468094020894812017363745212209084083078756251482542044404215783393338119258432225273736715120799352971235808153186955037179167423783484992117749815958312114316214210648229930907258164356774051464603494476068517905350330306123319064257325031497935526031151413404133968436657111781234811448316476726279532,
  228523209502758747228125269499679624649597365814742469936342762673558485982790667641355544474178990257650564416103220907135918925153913972611329470980069393284508320894948018205789433899251937375607481234864829519132753878258370294504185170237276355930827078890753597967542946246039948686046662304938538881447870988070336407006928321823105258769528630178784767675469476460031758924307745020754540327807304158971034,
  39307115073591934339603642]

private def model_packet1 : ClippedChartReplay 128 609 40 4 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(613479209/4882812500:ℚ),(-114029253497/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(566573564039/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10695443758049/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(1606044757417/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2500030278871/10000000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8762525933117/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1799713160299/2500000000000:ℚ),(1325294409419/2500000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7977887488309/10000000000000:ℚ),(265869644961/625000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8501519147459/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(217870836087/312500000000:ℚ),(1325294409419/2500000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(168649275927/200000000000:ℚ),(2033783241261/5000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030764494937/1250000000000:ℚ),(265869644961/625000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825740924359/1000000000000:ℚ),(2033783241261/5000000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8666489486559/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807880855761/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3788084488933/5000000000000:ℚ),(2033783241261/5000000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575539308923/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(13762763673/19531250000:ℚ),(1149300114953/2500000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(1149300114953/2500000000000:ℚ),(970992128227/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443126843721/5000000000000:ℚ),(380210082747/1250000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1851644493951/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061018399277/5000000000000:ℚ),(1273363075767/2500000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(1149300114953/2500000000000:ℚ),(17370548801/156250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(290696702581/500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




























































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP499D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230842063201, 10230842063204), (10463366462295, 10463366462298), (10697559688709, 10697559688712),
  (10933408543075, 10933408543078), (11170900123696, 11170900123699), (11410021815598, 11410021815601), (11650761280139, 11650761280142),
  (11893106445138, 11893106445141), (12137045495483, 12137045495486), (12382566864203, 12382566864206), (12629659223958, 12629659223961),
  (12878311478939, 12878311478942), (13128512757140, 13128512757143), (13380252402987, 13380252402990), (13633519970298, 13633519970301),
  (13888305215568, 13888305215571), (14144598091540, 14144598091543), (14402388741060, 14402388741063), (14661667491206, 14661667491209),
  (14922424847650, 14922424847653), (15184651489276, 15184651489279), (15448338263008, 15448338263011), (15713476178862, 15713476178865),
  (15980056405185, 15980056405188), (16248070264103, 16248070264106), (16517509227134, 16517509227137), (16788364910984, 16788364910987),
  (17060629073503, 17060629073506), (17334293609794, 17334293609797), (17609350548473, 17609350548476), (17885792048069, 17885792048072),
  (18163610393560, 18163610393563), (18442797993031, 18442797993034), (18723347374461, 18723347374464), (19005251182620, 19005251182623),
  (19288502176081, 19288502176084), (19573093224334, 19573093224337), (19859017305007, 19859017305010), (20146267501173, 20146267501176),
  (20434836998764, 20434836998767), (20724719084056, 20724719084059), (21015907141256, 21015907141259), (21308394650154, 21308394650157),
  (21602175183864, 21602175183867), (21897242406634, 21897242406637), (22193590071724, 22193590071727), (22491212019361, 22491212019364),
  (22790102174751, 22790102174754), (23090254546158, 23090254546161), (23391663223039, 23391663223042), (23694322374244, 23694322374247),
  (23998226246265, 23998226246268), (24303369161537, 24303369161540), (24609745516801, 24609745516804), (24917349781502, 24917349781505),
  (25226176496246, 25226176496249), (25536220271293, 25536220271296), (25847475785105, 25847475785108), (26159937782924, 26159937782927),
  (26473601075402, 26473601075405), (26788460537259, 26788460537262), (27104511105992, 27104511105995), (27421747780604, 27421747780607),
  (27740165620388, 27740165620391)
]

private def supportGrid310SharedP499D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP499D160N64[i.val]!⟩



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

private def supportWords_packet2 : Array ℕ := #[665236593052893339120989880443730204738361659991834553621724047272863562108269822564483742373904300130437204980886276712053199727997420663416266995273132382217659067010809883400382350503846274642319572781068331372870709090102805029192810523185607326300356628244490076712980906010535616306631776106400981908417028637364042720901809905230239083948733889909379108153557925760000782625859698624881510982204375556114712,
  604324405227044036677987860553133971130001300041049664200406271955626022989667263294128040260121918094293333901336003110763625754849285855849314984219081125762051437353586057950374601434737223740063743042897550961004013457875990241446285743501611792319903602375914598135985830291659569739976614706086039421286777352735545414238540425845050605968451791276574531770746757301894322620193733448859535630367806878924352,
  591046962362299972185086561598034805099725256545396174233756981463665560809666029994844817249853680002912778853319593217352518570313449347296284307125216415895602648020366181255395329097889287713226248931161654960408390811604488221511607670047276253480774588415866605146802501762436028994951548063691182851950197508925058622800007081396819874474538892566207273770238295736599442522863035899204351333566177544343084,
  565337764772376658560798784691426560511963458331203534920092083825870117222416330804244370564270286407569721580551407123158164155297199282163117683141071308308218981931573373371336172402357937730079828326828951986164300366155832454997606463361924325765266996149826174730626069769398824139266004187554946914756420816525271606887669324807561808739171177387391141460848660474374822016913978404631212205093967331673466,
  643716444621087059784674098667592846292303417065922180448739841089686300487195931278064254597451875153641113169072078375016474912985984142090095769193146339452667623008851983758701106981471535868626949000609312157373848907243343718413835966602640493749312823251312523000621921300037373328053709157985554972562264635816271389732538902252189515478458844990317640962558780627922796421947755699696254932829050501665234,
  476875533115997505047706152899874533633625007034312271396205642994280199053540492772570917851043917186012728885409742708019189752724224393430500517629632501476935459308060942906991644175747061573099480012217787403212992003508597978350606322296981958769254832722080054530363277856314654839382639524959790952263455887517051236288702421146331370065264053003185198824901666524121660278212136502234385582258659218214368,
  489957137842558384138124166386308702224204963580258387926037884997356189306121604433495035777958655194588577575149664039556592646276034827948075411724776881554469743361249551528842917523311887055977230149766224816619222850551264344429647926891880419322383475639745866462885285785403872684038300073394070745901233654559445292453292953769680222764898975774771785378426635558309164482346227332521179277269946968051920,
  531382235974722258156283837435774854049804034625760293937277401465227673524706142921692253601231189299833669596747101130357733913923179610711360569296006996438106305578586230495643960881346630207948695167878345778848766063055263354553537276964437461780956127103670196600131084095088948994747714737512747846459140960372304684329446980011458260558906459059070836566700309102994321479628261234708523175103113184952050,
  482529210545168789903498054765245791791152883220895596670680769815652746621196694518112212010083684246039661863961045971723828170811496580606855603801933152240366363604353376674753021642592558432979352680443354259509928373376849707614386365924582574857674022569829319658075960011485993177747521819513246005481408522725142481777493524351642689250155780567474621330955081051722879970346036557414357001816268433309372,
  714809369992229171618419980831224624604235602874219485682102893595475163577807621259705563827706722348131967732120994558406455384134050349087762342320984316566158220706992580511799271368510957556737949809469398530899813287656273766769101633252120798705164137300260071514966971317613676418168499247319322295995034850070336171266362824336229284291673042184830396547987156688765610310925948784075251901909822045305338,
  760549998640663894576243691294539382946446549551430530028819943868184499591453078075804270026166781212956925472664086324804654584527680382539277841341962343404476192147272496843546409487925888627441446659615914901177639000657573133157186532625718772601818784499281440301075483311929269835866911855557222421402858950023661584616141757434988994512340934665665138837294791230010450733405133843670408903142337689037311,
  439215508824478003080899796786118210289214223469478952533049199148524596194907520884808700878878606903954941215411257805420894944598601011399918359040109262694133552552669436132573728522711335983388379309329518983483478207405093487075722369012038677742066485916647693816130274885371261464885873312771658979920193361721664499675023297733671487008078891608669237515875944967434379521887889374455157967523918321017500,
  628400335787954077310006060717835047345405213888219097045636094083111897929742333776812522062785683443986517689294864391256998061234968471248784930008189372333168215002816962471762032565261987481567271518190961750173441632877262392224502851043833265202064905567002723495984368883887350578205336560204723744937103336467303987466816096226413082502332348151359537118902888207375205574387497069958318357893221268009878,
  563982912244778042941889243291339566461577008561744840685103221111286473696606378450792208058786277694280002520203997565872851537124063450195362262961305235308928003541746109276163676438305986907616020149071024815948490125233901018417165581189524795823845600554246566212891161539863577045190560978669771604070040156149065881857293357430955008045488541743627476622125898166822360856476673890642437268199887762884158,
  344472150005782517209023593100357024871946056784287436615245097396015199519941018737826503413340957975986904006924982002041775330916347654372297654537435184598883686356136531246173143243046671812900380550202006951614460871921064965899891396260619820647995659750493766006601540357200843732151099797826117217151519335619822208710618902250073342089814127212419725488460406310756025097537576750594183446089910639672382,
  660519268623153527414688965738969185898308350489271158456037558405192003216306426339840168890150569298968434473414436434592308327902018526635997056108792074866329344265015957179524388164835498151715669745095508469512837145515291855348705661913260313248751858975866015270966970520567320551128611997363874290040599331239488124102274822062481064207823754197948274189079572896832288436755473949590616565627352628970287,
  650661613725916053112045337298643211739115073552083546092390774499457345250553731582832893702908834709990227032352201387798853432970785618962574662949255925949356803768640741994774409450622850942144259179955058249630823473531615413024371912266495979380764102848383161044466358707496181402114294640755393942761122693556358532339628976767802098433424744199191279093074371132533368137137944655814218286992476714403823,
  494273601426212872130635189035288706701204713273235148608837787784633735423086968166705599032030455644361763268686149535846620431963545532351379729530598014870847434208964711976575796783840651798137443531183762298096477195321391217565355990958397284566119016600620840908765205014876590007531448193247909735206285708850850014111303805493275320327282633576792182723269751850659951094633597642917692576182552095820995,
  707926120893319087053100363215659903381903331091164200435283483614720484372228661240470621980536147166424742118647604717684966204384140496808797171613258823345089679466700897324765565475402866624517983409743365915908864481953140661073823979823230120132958485191598875663522383966357678406919767491961514913581328731212965809766393099982522687975452140355082393122418109160959741713072348290554564164810936940419021,
  684432939668149794026106939556355140196523386227924355272502584543537831586837309682695487562831291700126544685969219463262479357436949300350541700828428310352162015633316843740693553067484268210720792838820305646737635632315763520448012963701162814399559280488606489929176526217275124440121706845033765061368935334757246760208899646450139315864374393383379103896053071424009657011829223399566532072085169932719580,
  776953440903203947032841322633944981563258363114671850111835720484693869975732363933382611055469782269754998533262236077446253381715084520918628418271767406086768856501711917120782697373759910587886100702968423564211665505058976387202033384210565176744464415440595726047880892452819568290885271600610688571233863290140170379146233794081503711155200105267008675530022320005868446666739336528805157782481782607235272,
  819186738493449186119888164035156848624921108085179198095247624462722911471644116476683290908463119162145615314517954499900837433083605067855776708786702941342414225712264280719510408006517894353984499869233838514405691995450432050329351355672863743613396128952439897026982189771107497046310925548881156309912227772129736735927245421194604820785873722178539442683403951545865629278952692195298285451801579962737759,
  764580718537983309132359541978171485987031180589481946036125389721004287583113755106056482486982335653786917996783349287602154995682059547272275412909708513773676306651147279044815682665335218858257717132164832728530602123268458305570909167839418506889029034641651192985674158710323689986654443850850256309686706648171878333994978684516212971305685915437182825152653970198762326129425391722056294685501741879010280,
  618289531221411013832316470875629767712384861015336629417106623819127680091936179688187324910748820386760363773673701138324597090901432967974165054515203057137795305031666617274716074259134078225723146536303902044246737779520152096228427382472161435149452679446974077376918014481867754531738704382535345619346058356418753688210933118958618859402141083889485356394984112182617759973307003473856775914940887689460016,
  650866882296425656725539309846056569508522892678967918337136293836033819022334704929342075442509246030363255268955735154035231793667083961938303669184347573471199503342146522855733631820367581071434371304816144129959860355033066730648323899898259659355530239757508556178806355356965499388753680221186082019308025363938457134602961458960107210383975181800860138459691109396658380509342188125298835600642942002881614,
  622722378638223864846992719291424891261606027640904883845043208140726301650309091178842742951607790925658253709957815579666086734129270319554464052743954334656212631357568813560657618607590520379263977296301540022549514590663507993820806874948607582727012213571216963269675272385428819589482672718388852813243944621910768350553889211778021207342233891578170212831298464352680842519379906728658991351199610229532074,
  649960180551278248406134053722301237472946179930358553288598106108111527610889394187326717396568580587993311815036855955646545594424137963794500530148713987281861526983772135934915229075817008444016139538872002724373128354081742561145325010848295462017061016717815323271318009874070547544802939174899766252793814754379375240978210999549027472807562822713758366892496943230989203987606250309369714955715213371789399,
  678357210739377710103069609053175970829332813256193742026724347684995447862278691758408930814292255608900441046732363812303058888997367050345135785662200838779070310073067637177811690763152002493744181135550603266815729247443142326708566347436724629307024911414880210377064663915570378628697535084743014648580432687953657378401002423855256265659044035006216461566777524202482490676429253108019520458718787970845658,
  740771779785470325234958468457744474543693933060862141866046067748160402750278741709768892229492406323241320641585440912577909413991325882547029724465409736691125333738658684903888101011714633108363592845139510034685079551835802910427816728537528325594024633598752755391736966264682163927950337916476735208379323546211378155927901906105849778662035605178441900703143888439804246644303112007462462128092676570793357,
  755693372432524103300487584784435404420823789895168092731947495975933836682839765950050968755561608905904635880904313418881228303943120077390269658674294376429040172106388198421709232577587593930238498937703767451624515464372678475611270763737875447450766997642116302436017333162774135303021347823417623660812598197409208982101450881069323186409431528426259572040282595156811471492246914608138078737595265437563741,
  377851621899744760683043460094064111876563236129531562605233408063838587904881927996256090377876180074394787901374303512621676306275490033498973193313562938140770006122491099630094229912162906601807121992810067821724116175553928783525277989449142858796849953790773804887606183218455493527164125614148447352921547142175200951677606985975310499880987949748674240136745839203742223159286592609055848852304160641476108,
  479225637832334838586600851208649480869989596287460039046771051552742247421339933687037235970159556375449287702154356821147831668599541616444640517786191774850634622669332100280947044143307568780841682719791885843377332381049316921744163919010278465818704338515318240907103485363355769475022605042543369489012945257743742711621908190544839433199205709771895586511182889952379340276243584474732455658974622418275271,
  757522037696988164459067462995747359073575991010843489826676042605680610954768309176217725066119256552828976024228197075709857818663132781170495570815018022983549619465506010937082326542721683875083384852803598747830592498972290659144011739445140449988059614380436011095763754842668076759620241754685123518270576226375602596261032698596584140884439680618237033495831044086181626835472295362182565961720921321168812,
  361465553893425142190037964341958907991679044009808680454262324175099323004363935089123522939828708679649620984549624709302027417123879061252613577611936071735498175414606806354266042041287170708913259097268731195901407596880475899137702308523198383560831807691171406616016078331096186156790982617774578707765090553943992851734013320076508853251738291007621597964644460232327899970415536352941123348992790433371538,
  749290577166509936362959208841720431408375750204257217222819871320451489487255259271412748390489134449608974817225182407266739545284216874003329313913447923055920107938593006070428040507165230416196123147078277873326427117932461618372529487500573423505805071577529090541453483314034790309975094751258627890624617176928943033337186415715966361339258776209717709906729139131638503231459979866573165244714685926054605,
  556863432872579427944452582644699748624281810800534863020095840606432815284371568120713705483901922713831474166650893743560934767750850443479067018350532363005178397650318040868633498415034831251341456286023276502560674996381966819752201855069941999942782673139088091335252866006878447599770489019991978158688541549481857575806842938816361139477320843244515136763975877790523265104131815577890230036449573138872130,
  737508146973538662244426444537315944243968522979177484709470699859236106127619580203445556843093958196724199900394853058976122139924580055377346391285647709201538873572036912768703533413446316134814822399199258918656934815182177758709279919710373703496417967364655264929841913960487243025986688012643591074717899302835859764481611173446025429268937181942672407640931274022167082003912249790579231172459236729969358,
  2787966479058876832921254938381928964264364312002808249627041081208689196511017779289582921499841908261635233105223808878212149473206400358725567756378035301280678201266172771553446]

private def model_packet2 : ClippedChartReplay 64 599 37 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(160411639279/250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224395364683/2000000000000:ℚ),(1272337765939/2500000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(181615926707/312500000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




























































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩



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

private def supportWords_packet3 : Array ℕ := #[704499868973918460740435472860383505156772912565688696625431635711687465952727694010311596123559448114843789621637506246157819069924998033629617108020482418644082633377623183400611755026736363931974063751319122253094995779394136893891344762379231886209621739564593883776448123788593654109692082800592072154795080544958938480309600862898439210922644831247236824346021614494555813321230034587389021937464453832435807,
  629610416721425715389835577031335965841965663443017676071349267744177377983065000842613849903013001307086277894555657761307721087472011888320692588646066665503189166450877947288179671774394904099476560123659192310288422626634581021305533976915508301278915292719245598802757664087418045457246318420366001752470293613330015391270173719038676507366663072147546886327613270764453331962199385776748023921854401795161739,
  683161648957745128082740581330323357876211382241214717958595709415281812297491418871751104947682418992763123305580138428773773824677607508630955268511917695053565033515683448557239126333708793427036171557543807218744705527693485087751913482140687456041932957545370310083850378644293267827856342140740676915920889002411285853724503528431157522804795003260131564623673302637677675173651757857247645198875431779318341,
  565684635245022181262061926392255639032652726100244994561787850321510167083180002523426776744893966851668791087298808810093631597630602434714623362135862956715583264545057407860549926917386238649594671303293406642839282686358116469994307232626024741558726080976220953914812609838519150807976930263294953145863040474097802524867238566107160418181476119771424563862519140737000479864747701041611779338669574788789936,
  723017913513575161166929987089867172971515015168524110384848097134002553994250488231789711051040628609887181960076741155584831146341933246140715457374419825578006056129789856786019911916279078645303471898249931911424814737858713502060168178705611677369490977831559896788160376489268767570152357674634006298933263613655719600007524682967677635422144034831064141764850774596423772731193511219815661779852346772604796,
  319154875220056448446638099839496337279375685053845019681010632366975689130011689090741810898133149440052244811817616794957935808137683261017747738086140866433366312036242704175291121782701883546419480028584296694041509720158416802444408070887299760989271737152913429685935500048347071664652846836528256243120677974287478659089418973878018749333954872311376854466705268908801487537795425483125747974004710989654461,
  169727345696898845219682595154345763563188675482277754393798253009627799857886890066473289725204423493128159622931295607266937663863934576207042160001364569777799697812572759830588513665493555947993983487060701596590735343683288813642658511142769010745086764287076885411998877130223521623202167149704223832080597056568183603815331536911649011993905239526264268079793794663586583195674880726752986690256906903633723,
  684437608810909899106199359292933851528372670234769019612483483290651402071153092633152257047011765108020220946932864714280357173242449658779263291582242304501503022609689740850403385784653873463668623516171886003809924819273427265679824175682436971348169309377907866106069922900509284754846123378069278685017952955874875702233581536217443373062608797657457148253312766848456823490182854715137217292277758002896494,
  510413114365923455297872354740294531255232481853166944500357139012529080104890865319454257537700628521612380567544902605645513476269898035540163382362824466010420325109239353082903738967056819850121941661299515628345953266583193492297299817702600127039770150422301113646679582486680107065654016923479653190404078852155693300157054751576210548904272666417490259721142121706860584438139722132557951511196465284088761,
  523167594495340105503909806981694435206137388918763611030190713595975630572848852063061672396547830663583809179564760837938409087976619680359211160834807190088884996523057533468118696993794324834752369265979133465574893625601602107861085294945109364033622941364621230103979571778002145415798468895372023761619956216990999382645985444607275318172529346544460646963493387879182589366598481635303358932626454704334033,
  719399467434509918515606251530591835851140218267584009157210676871243646659013136771182484985292003221015647859768650829991572064740136190519662074608768495911830507562060046236971941157483864327990512406543903453759791520156383387723059870126527517417189453524081846225290193155777343771651808086609855637655717221116460363600525821883664282328604910341182707734806332205864148392340862916831390730834774313851057,
  938730835778331014485179119272320773580739913359964160978896759325651999168046187415372162840986600661255087203860151551260459660042234588043600431626707337594564592157077885043288356217761977105893834373618184874495605781546158024361696424790580143220125878196144496018396525712571633181005320493093975790480614797874664720136847165906096406412820951851810577112590503222386275148657993921731540576266513460288050,
  642149208639637202212221986863393587193417938494940126399331460265033133346524094613799874645531168266857098858695993417596487321507058989965841971071659699566819295273109127539736318016805881836447903328036728187296208489717382334927366810806210703232426899243961874845233653733824120648022296219077331879382050994210871958756966775919769035959813149552374398371990222718508436923494168534111676871371009305063948,
  637996365669215367261013247949559987290677729817246821157563058629240896319953289849991458802682038743133871315942321364253585084666009720482640960706181321325869061275337306667602634964259648631484244770967356428009900915253995857929237412468954248873966054612519167465946965144234113797777500440742364418506815955530436657829817096931690268716515195346236303552775296765842407883137376108643385009455215899861356,
  683097391476968181361400038474173800328143539263956338786214914180661423645756483732611310369572562180548023370857486218716524056478252687588581788484458803086978676309015392229469690075959258233717837979958593103927713316220409991827236744802269691048266729942484897201092861524762165990087990056045089658726982709639639274280230669320138667031163569283647042510818076359997693659708251333174347849448132033920887,
  494790862826570802774092788876348546263084444989974350748030464648792763522751483909860254428004990724382480513320193299078354374577452130338515600472711471692728169745591010559485329193398044955902934539366015866100138582560549807218852441264370429742752493147324309313284692630266094401501844338378881776899451458732264614234555038268115303424003956997521739075749721316669558002740819935728313572404347542429602,
  690712574380425438124509126907307213539541708821267987276951120471105044459087437127078238362624449776278745704555163118762584538407659654487725022076804351377427073572092126315306518734678699146708201031681674579659775934724845918324035264261245450808426550514606320280011890661372533909233895531613565831925213903225896314484416397936738399076534707621817632357646766734839091956026212011769434825403646835637883,
  713200734198946346528808412259084407194032257463864841793217143467561442671616693974816889282001735212482789466376700212447408623307284643918765351983518662540771722625825492584116159755164709259508172347981005682846726487138851158888706935792890090068929993768562423251230612322448082893138835368849487598947387817103470568648235093050562373622138747791314374892264480993470806074781323254637483175838436654762241,
  732667885100668165707047976155435184660772233897438342782871622032591833016032425690743242873077178284318298511369018580808380134841931407562622090976763018918111511704890380248786031866621698149083044502199905899104028811833881930987665002781943743806143978936523600832685835555149447009781566218260199966902250427067015718926003735510082556150196257889002958149385479049424462641043644776030410741383007206990380,
  546341920209553062326170887378062975107453291284076927303612005827472009773588602787801544176460158685264457573909983343173390289820670979759730484726566510690562534271666531512305618616981490554247688832356227106248116937550473566798590866166664493895931925682608677787800669165885143193871410728364919558008491671723115728690062611068748978284898244633030014967355395597584688568849989368985173590199766071404560,
  724211624963290463001311811452837027810730592371487706549458200280901610436808372712732535013668920584331545897826839702265126651475649803292584871683633103330166081150782763803554851744831029719863557220584488195470979189642600050230970788762998675416763408780721581610777727383410795363413531423334348405235210800287071594493322155318656714952311586161560166146167122443210382479394561766000025073538126886610442,
  753754690091281390534136183720358762922798327652561423074846892688097923452267266625423685515687769309020828712148200817033380580978047767475303801720450069663803146725063723329352816950023418187560164663347494845113092806895358265900492679769435293070364489822593155096940018554078534087760219901920260859048279004577188110874286378161653194928572070657549184947788257701265465637548121282770554421766650747255573,
  475224785062381156952256323761272002678415417922038921847040010864638877502675645597552650785769607146391073463393000085173107171374351172618156841062385048911622944441181022873412878494089023826734643922498404257162967995717141779195549116239375555518728794712047454116615250501549461724063341811580491675184396808502913972338855245757638288782356890640271668067840705839258503203149390982570383770680486395400464,
  621974588493390493302251413851712038191020490420557281458150228457904839694035591191002968668676813853174357949252087129063505942311689520921571682799326428856641880242935563516050534260432556992785169702997835646819044955625081743800744349554661490083969596079066678199687717249493355155978760181241312945872187584153329826800728730914365370776014304926923261621990561467528457936408951217673949226038336202399042,
  386979029068690251645502854411319506928668309212115922995991335698863823323537655929315081287324741323104115368066791268033931111140027568376313316507268262336307377226784610330476609333562346086657212580639643785733541997524138836236143076223408632433056787752395873805884095913648070226893064486859231960082905109551570695539727717413404562411888933345016460565861740273237517684722475889858951833306877198762649,
  422075883768132172548021892794330778395849740879299861969305088305130856589755438894182339760719349905534870036149845738085156581718787793291009977431157129066503346631286534366090686169039229186123695118169857742920726987487969490306460423489107728717254361718570610542903272990890367275453785159261304227693445571716011931497636651528440384958672700400110889258797801623442274959222749326783855788429717399307253,
  819404289020140178606091358908621282101159365867852854964433475710248946840982424424457045931478318483467361959186363558749896696647700725339544903786135007655584638863386267695136053325502559191194417067383563392474673125052978032531609294095508291386407692070737895430619089081498386539889234791551382544427740920459080602274049776223277090842769689926154133716538558082356798685608856187887372634044312561846905,
  755815897416667218137743154539242212806331138488177729201836004930464228705326269153828344056455488390685336747135201347061103019868976136020188881657489617282894970600196785421031269853157833012591168095380444154823624089880302534979949641320017109350184585543709278224014133644258534894504308285851744504871049811553841313074824357319611607368758207024488665095325024375777536187446053864327659125284301991781369,
  367821579436126363411155218799195897251762751450623389047765000336278562364467147270978166362752813140782847262944670155582703881668148009120691863125272958545718919012803524096434053663106089779247979395771743454904932862445434974603589398431683041853746024351351295233697796447396810430486152651858310123957627951413437762416224849152234510427328043861343375989235231890604525931101286647917844995547809269429600,
  742674022500195348032645700309348170357654922144275318827827226112917675382952780364554914616835468661758959500119794116220418992176155386244518463887213753712455320886131467348214019814986001540088198942719107698665377001210733166670841852239088356882966968920252997570422053015429420092973263504319033345611397350279467373311054745810168458935837966328130135674211496305952782207656553327475872306420208126752784,
  829803983102991491493281373567993830410719033399945780764637616831750204671369782543897430050133282456017264107275441553016658640859152755807044509459179438886574081014858053895995381575064022576591087942229979208937825034718619820987911439472222309971575881165775130843879038307972672781044407242189140112309618952690865863660139998683784022373373508335845708870661808139255476669493373515482824083890781083578187,
  756297334637076951766571161255216514402155511191455872718237900484695094507607572925385373060910476055549306763072103231214495411912737825721443796421874956592021482148030158676038890114744289668960209180100914944554130418553814517913484158968591267862708018557392527894445091857172198815888464322279157282217021353729164203116457485045451960896262075916074259463861321085036896868767955213023671117965540296602168,
  628485104933414959524567433606127740972186045769835459172798656305639614997137159104638598940176505783651827064189706448708865992968525631827038187601466552657216275739800492495982035560587197500564125446701457125546544958927893732720378646230678925923559402829155195262525879312355999176081577513065543499815141501611965104189317582118114325060830726334016318647668836814881207850078396033702463242353858316858391,
  712173950196435626337573940014923167644014886150433550605635288960829872484437391295596240355192964418470750030725704893346762465540876693375539460285426530622146891178973732997258844217271785033267210032961097202553041678225273938063999214746467959723295952956918987764379670687671192543035146754988497514252136677586992050270682897707115073538197142164045704186453275301779405862746774509934286651113158818484530,
  1698422936671019260578629873667130370471830686416430872429411258092582239334791831676198516808111792524438109978237586301082509656567740715994511062662225275167406925506905052256606085518887342661235212639845049773906624339530565199450618235366407930924751668422505734158778514585362209068143998256017077636345642356623459701237598013379098717019224967141941499514323654654419210071662788]

private def model_packet3 : ClippedChartReplay 128 559 38 4 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(-226392228013/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(155314756459/1250000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9481490201183/10000000000000:ℚ),(560815580403/2500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(97290500033/100000000000:ℚ),(156627889143/1250000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10686984368629/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(3204381949519/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(497771118341/2000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(355561559871/5000000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(614144343/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8766181515587/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(33579025351/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3598603238481/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(798228381989/1000000000000:ℚ),(2120465407129/5000000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8507642970133/10000000000000:ℚ),(797553128443/2500000000000:ℚ),(58423514161/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486213838791/5000000000000:ℚ),(661456139343/1250000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216421563293/5000000000000:ℚ),(25350077907/62500000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030990597181/1250000000000:ℚ),(2120465407129/5000000000000:ℚ),(26476613247/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1734218320569/2000000000000:ℚ),(151338194053/500000000000:ℚ),(251255412627/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7230412759537/10000000000000:ℚ),(254263052459/500000000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(497771118341/2000000000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7151179610353/10000000000000:ℚ),(25350077907/62500000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1516059214141/2000000000000:ℚ),(25350077907/62500000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7047163655277/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(269670516341/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5759814274221/10000000000000:ℚ),(1147286220137/2500000000000:ℚ),(484228746517/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4111133764019/5000000000000:ℚ),(1066647015917/2500000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8259661343597/10000000000000:ℚ),(25350077907/62500000000:ℚ),(49914599059/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6302989402329/10000000000000:ℚ),(254263052459/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1093625359723/1250000000000:ℚ),(200819835261/625000000000:ℚ),(331422808757/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8888767990121/10000000000000:ℚ),(151338194053/500000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584398414273/5000000000000:ℚ),(133001469079/250000000000:ℚ),(142417218989/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3701797271263/5000000000000:ℚ),(254263052459/500000000000:ℚ),(226135009483/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7846862278419/10000000000000:ℚ),(151338194053/500000000000:ℚ),(16584251871/62500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121931026293/10000000000000:ℚ),(254263052459/500000000000:ℚ),(376949631429/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩],![⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(1151231597457/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2038530997051/5000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1151231597457/10000000000000:ℚ)⟩,⟨(2038530997051/5000000000000:ℚ),(2038530997051/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]























































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩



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

private def supportWords_packet4 : Array ℕ := #[655890750197915979853544251044462784379673796318003757216828421197277827447400395453598554893114019967364580030273279680703017037855309440563210852340118732158388881147886051473511000276722059756250386732598817844121884113207017727712978580769051404144171825662239254462360176551776936863125472258867011545583937503395838940371743144109797969318260407613015913746306925601821026869620523279314110642312637926501952,
  635697462458306054245230536141393016574005573421742457483023805627068136552890833878153857948817905083441960233350641993838291076768571215883242788140479252170148041871728663804164310651174425853240254758709976835786699714713163742850324447696899206887668708062988179382189499963419636299130834473685051072383969757423661196265454148242231212937037247975854211049950440706789950614596996927925728291100030158595527,
  646939626372073822078702178041456066641415097063160363091048513351899129225989040885669991330200794996525000448750986383085418917555095420361667960380260683900577785356494874068118302701831896610864903048535246266313122324131569257550627229665402401136906043353992254762346807691365061181540136370689699014505283762047041820959007479428555834841399030521750670010428408178324066050253698062036287659391585698865285,
  685416807855888193353366133410473505590478187652464291651556713993807246565490093195059279020791400620358326260639710161948689866502846210406199878487102303091050221448641005552601995134077899687545070708288286781448691706201737846388647338112452338539020278974161230464079018504964776892596285705018634933756701072639614625725446211507063922427598428877699031874049052727307468034774255897451377541614041886033310,
  623306520838699559131995144359061374259592548196883802071611285161861599878499383022760980091270390189636372634597202841840328770876280375108269676129313757254719595470768729123938134184052858637165546385246919857991705655751141512172899241711941823073477524520245431448126869367580618051588853111478908545921760515245027544743875459732586956691609462023339574792892855464240571629335622163003217133355440925017041,
  684142229176620438066603938253715082112120037116849688387517776191356133718678745171871710036541049007695832730743272206922998019015725205464700440519662471359889195976112710478830177868842393958290697860532767079326548446359333631001314475865770528806868344031866738929409882675082401468713349195379902972003619836461109298689266195930407747582135633394665768415562494530523215808248855289837037059200086323164384,
  712891666206641170668942295226244425967797645272783978674963376374361384754651317180489119706471367917584078405240306358177601357480327436873891960627282019043877011112179314244270211870242963780445216687403775039933879830846509330296612115275295331186647720030588700637103081384436783738000077850555762027752408854653479084579401274418945548079977851123576836577321246924690803383030248089463270125729069568136633,
  761905630799319805684574837213261314405698757675503708459087933217251461267941216788387441018224570835705840240390042676997927535830074792716995739003021322139977952120713005679160245351545015081757430637409030902526284243445794064013029642697567032003883764198294373918377042014948199283087519645979488817607764407818849434455775458100460711622172248851621110672994216002260945712859308976194759135862721657275696,
  549303070645032060891115119117269785554304651917509628187535920646756086505296231875236164598209377832209989823876968772148838916996818814115586115009738947236291506362994783991981313900951820211766502785989307798065643175656482703968645856250446349272475554867472876351295538249086145634779527216138581122170079394318198485730588765318507876769594174426838980309051044077720948822075023130247511406381439518983914,
  423489962352335300106488368808405250444153956738989656495412542454384149574508373105636624664252287889350583978910415271999428259736439541774250213885940192294400622356262754938997049902678144205483534031922372665584603014115286642087113406833096888782174831036227858162062958181309212143943111254521311957982679064782857017683180786861847443206085491869725378011280224761649660523000714924397214532078224570095977,
  538433391282749528441905585539460173060781675495647219568345310181745590510965692604660250024850829010647369760709954006194450998308343480000034415866230883368689041624380581072138160377884116781606936967022295406899641983916833690718928995038542789913056453372518363272793444369145659020128448590843169234196402549078630345987257045627716180338540865541169713967981774343629520687431994457139341641159580624194518,
  472098435076268306374983079172604281285004509199388887081567347787112870460977384091673701584006874778516443772195448045316844369616454262763625983073706831256836722811930148299380543060386215102955528568083357757995553884646170208376353720017478924969583121164002380244259331342740282162661514799217120916187896947820479327137700669397857776945799105775494669318799909757928254043865740038400105860866037556587142,
  619392657715461773996079798935689509201502753545879661274734213474976286758617869047971112536390945340320879420676168649707851866356112315378443596086742177867783940256262690063703119239249743262409520577356281700270048875208942728947312243443035278447998378657212907109972496936478733716407549570435038673099457757069839782072014857765966311208674674073802216883156761786592493521360575882327086657685060860948791,
  646241264472805504279170866358507199294437800648177181318338319868645497310355658300657204608214596666977801541614063597905505290817200386230754963298194300437989824906390441919336595898657849950894405361966315413022623837373606701337621617240306552661238106022195074967410664363226771828802008570394131900605866895565190224102646843054773236311854566072195097973609749409658314197962596522294483078862526157883093,
  5641600935172079663649071338732861571632453136671711930133737959293932215798093247859934357532586051479163993568246235959559335621159443148398051292750006908517845161020809820085515055964475552722065010631365979331851694855343956056440775258704416454762420020168283920039480282904540480652957442445797975946448544076737487809424385574904227830100224115784100685904055459164944838795673760713962405926557773273202,
  723712619528502760946282900552171306081133270827867539824352811021704692452687164467131328185865099989472261635431359822608452558941314358692728956153910468477000835636375916653659130057908860564076832754406097977943192079304102702687732741559233221439248089445600459712305271680017399916658498139514822130072316214295259946966187600714962038553209115593767339294683895015993807388055120433362441339556455996312131,
  692055925020856080861682809034429227547378146672190741509737644872472381724216484317365397550559070755843353616072491937489170482487975768324511432197061464855472210307607129954288935744131413490864392741884642458129429739597330206906216231134006600683406224025958269262873084034766483918262259885148593905426868018687836189826656619744762150900399692348700525951030228663254235254746422898980045188708676335100039,
  739817921023174625232044805076967807564805904322232531930916790277800804077296477887046365339496226080307154085369238856443711170877692751618245227870543078267045423024684330514395445577450244773468657670892959430948494297501479441840943282506736397542651837645669281693830773212199966579363623813240589162331522532304927093642903608324197995383002621398208752124375828492261379488483826696537143050485562708190196,
  929430210984285464352466689528614153537044962051761668505127100071433325648338745273252530725289559710195821843511539515856782631725602677535421734823591584279061930565256606099748570728398640688593465242942094531304602110255330028954848872823023250426422514475001209770620168541504520304572603674287126918045781494986799911534541556360415128155839059654872400448871224124361029341729871247035567568570127397557788,
  430737416633192580125271590294933338250939689619329961030048693127157339471692462328791275751911241160587163202930326673379407429384814454969522640801127123963435917118198232866702832414313429430013661302866045346215705670616611218534689043876132404840330150945388551860867715784271057019147489199363213976672105657835162957531964041530485461392860816175238347364115763792330260605344934022230836161291660846894609,
  619035355592138330320900479594461807431421223118341806404480621731057038659729930558844288709220761830327351701107493544646650182877364571860506259013615585044569658232791283013316875851864392475126320341418299222433595736772428254460780152813491168704749247186345554068606247998724261246050881382572641506714890531375883794838367614363699811673788689173787306089016899215387745655654014948640479666165665921357103,
  588294785599615565956850696874847810040749825865739820734895475503513497344930773839638123079475869738627158630825691896388678982481119894680238682602449684490689742491452337236432339786181697492426864396069290777950112827794732688814913359666369798735565344278480681287255835037167873994894352133706926793521903880487359683195947600975314684701866341287116096423490560942392509722330252497850091378103277754226674,
  675412286701787030124926749607535883246656827580802243146565519961564734344969111640278177230097155784051131968845877148363200783096879673956840203725105279561308531213138328931102131482459670513300664018725621116740859559018646898950075214205406432144605864891019674107196234796545939524847464137864075140994425350004398847413416020874345116525993139176874244244335271253810628143308465087472835577444328209425747,
  651061498433774847133357343234397117252656548696092640438591384053186265739612376810844677650011432141999250182250392772164013811865146569785523564694847834490820724697466584584360720175300051646654208718686107088113358330773633371730155380739091759481218120946813252760625579477048590289957562789799367856598143408841104171056560103039181514345795904100160988385305659633234955338331196665338679553848213982628022,
  703045734104116692797084877724947959223565840765910238460572181953645373661432315189985196871347953289505440112207797763306283866606510184892691911463921958076590970480764388649734792768883099851063092999761184137131563861967954836177582484236848109907540442056948344221499594761254603297820582120996987031590569346402503840127203691309846381027047223500960119767414087381892710674947942155556915961704393421542890,
  695086457136807221049409344353791683336518142481211891587517330042013719993985694187833538913558290914843453053516067904175490650190941920454292832652440104646716870005067025843187218057028360935960206876735414163020796858078427835111081528559524107058561075374373900713613599309588985767647077535053491531232600494897336118052489540881399678556768319697967151629948691013711653602365343009182017899109870962422172,
  362211700784423243216025395022627544187296299246982836484074397912509343874608474806579584132896368865611731893229606972955048115960711948439767647930547579253214604296355510357444821862479990124618804689073005276926583573055075880698731516614918755891804895501458303779783647884477960702785832094367641390571807994631033248245850099771276613611847121494007450676666023671624566466463026169933244958609435562336478,
  673359088307173664848798488386306874032983133712174613671123154976512386007075854650906046751121857093411055779521863592269510307196662365133545843832667541028581341115484834863411851216307039230975923468239607039442023038125245636152397605206231015555731849730525654434990921650432598338197771056694567656712059804995407256089581102477833838600570413211517047644576128163238571861830692018917478773020453428585863,
  690445425011726578178924449314769320125826713974139306575466438222876272740322609127395406661883832887043250780566808629810680306219762874805180994925992602288187257197335750764394101659866246066738837910013674134980068805898939842279169198280221551468324140943746743115122351320599118362153111240966012860740939963777546148620299372160258196704561338845889202699004346336945170665079301144876238736766219679470490,
  712997504529341304650957161309551941619623509044928298114895973311431400934943078151465531009573229436842621163772067741521203673697665004973225880919076598513560134320234944624157789903559050211251119693477885481453290419437187072268397891649521882365996664418288904107995691719087795860330332920888845306177247644542703297453344657639239387038118480139698393475067431719586747231400853194981239322790627019550141,
  614415240145198467562170930032142459133103848546561207787719114838565158877659474625248412343053257189613437753468192164946529650368525620370465678225652949855082379461112498805444449925606655212732754016408979186751481342695452787527994014825947931562312552204660474128891735934716445430136998006965432688647102524575031073759112971603391506665343944146639594398544153266068774219237064978154710933903509201347214,
  790380373816780146474132839743454193752568801327296388886832916675625671770646059366802597943363245449770251423911545123297382947490102543082339907622494912526858736683957999300546287942880121675287650814634117687782530312772212600072237112989700765138785471203100971035331077017374361162910167040956974232579867030363757480261486247898274411952281431592035464533362485385500828566035992241639721790128121784799032,
  614373401463946994264101375771394858730196858667214214497455679006011674426375266076209716465164872470155659917098672647899294129368784811934163016642175768869209083722286370725853242919299551217456139692813030292889181781062578140053731851785753299280526237297283802536147573168344858460998990391337936271479673242604006358896897344644695710062462658592874723559684169199841941698305112474044477719128572268141557,
  815752079344364225235259169927171456717140364928582896795119074061056669927830024169675774360834574025590110479862458520054935871279894109236818807598727431171139692017423888410539961345349618744521116154275555645778971989315684514310312297871863340201474642613643657765120677741964993627339398136772767795136978691478106070569278111253611960542278280748305578106444395878866830867550626134943156604873924787380280,
  554847733322889648905093520982405023692397976389373900870720797140287270270095299560884268102540328663717768996099931522514017356262400305375633311502122385586847198297283218952032098225153440738499589695287223252135439027899600479055415841199661404512486387211675101216160662212975625303830859395910877920103806916242786443797245236444262528786378851133143953664091326605275985566885645651786935454328507114182952,
  38990847375995696297441354]

private def model_packet4 : ClippedChartReplay 128 561 37 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(640107398887/1000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]











































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩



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

private def supportWords_packet5 : Array ℕ := #[631737459524346767482823394451342914243992454116399669315291706230703967313536498582604500569408184384359042457077026381207752107424768973462070834159326694798176831866283161613495626588265371845696198240040762971618482831856573823356106289124709825441459628801056496623962550720332383940088008454174492201743143212854039726143715556020294290283384290285630449801853880375571784493570358906390153651398757239205240,
  505711713423474018103455113097880115320184551592906645045621403337514934180502572828660072842917452377275022153622814403077515815864236950925781075687731671230893675388739940668124849667848250557956911078165443425858791503568262615096020164102545662134688209165127615316871015314214495313733792450407930576542097860458926064877813029599965006497268885063663033239010401928157755321582225098305299392246862851797820,
  627889070731721492680970533855251007039918850212120215980962528209772792077823602881046663612356264853048618463425998476022706878943763799526133098743709602689935396457820245806707756518338978188101943415218390232639237982709329141557767566261832089443994338000216486944968931875387131402645677403135618866056715833397370118276855016277188229774315654766284038245898046763021154068419768502457096087201211454474777,
  668202791348109241569004244918298879476048980713063607950575019715140387109306335889578769654922638014469663098199617401587119807553562125177913649434434739117380950748397872067080761141268347915292114052539968215909115512984902944274224000789063169982153859545788414677679366158425681086102309480770753902940023329762883169825025370902102113669742385270797815049826935639325541159313583368101254163692618544066787,
  493096918088860188724758711357252162618716963697014664950487416683742150534401966364471450167432774824817177096107877241638331598109913390897957471878827555922939783707790494186605951333141903673943886519904068015123797995904494944082290472215369205033517401284452187948999692767979741927653088296334261001749315497714244355773462708995175281790444463007800602025916981488311439041397173341547710127189088059154958,
  570647594218676546702267947571130712095783284172294093897644848087616720847703311153101773322078259355851033465983915354613670882285140201523109145207436000034534761721512898620106151250501973067091911135415205862605299806763879907004675442042950552386258739141558290322478280608455548144948739201188426474143174100736282406698575561421788891940177315187455970848468248973687420980971851635090493016151144899251566,
  678323346224027460417170990106073494008803621289794189077726235353511115956424535502393344642785063696382871640795453228425804006956084370237361287953342502750538289773186279266809897507611135523194259242853421916267076234521061686499122360920825444437796630955050772711283889132289518666295331832030106586501743512516575444318013686914685017564990683502906166363531391305544553844634601270527912210810510129458624,
  518444966852190457551434440604914825808477686523152029947313342024763532669826312475669524361228973943517947598388694065866579127654334142688565023295465372658368387529927038067512994036146571357719926866331014001080836687641411956836841077576747382174484564164452409753795384579436316968431664593228194867880306392789922962548429974670297973072935161096289761048408665065640283277600761770576952576474313063988814,
  858876182070525801495286995616897901162501338376214788745982856433514580627450303901696433500782948947674777214474478319339714973640120737217388152359080165762782381951277128649929875818217012828484718096717425729564206904665234708877672258738767986731828237304525475373723698056159217330855084476860915972084575460654803772557058982137342007617104877464857781368439537311494725937948094090351833518823123136851646,
  447400457654472188778833510377124553106574496662926298676092947621333225904969700107897520465413905428205015441794831359800530825417497603231100536911261528051063859212101043621199387956621822912383263983538398058118592747403747253247914367572408594053707669893545321744186078873771010602266278826466114668894386951665442132159483266514217243604358185990044482269953376095495980038543894142612839656052399203384415,
  466986330234796927791517961683719179660819916332046884281506264260866446940074056079961693654120387227256790559551075221374391409115833679179201951181924290418122265085625742862237647081184317999715071967409499344828109216798948894240181306363176621170030155637643135680555959128126946101717445610213002407157177318547739519786867620439160219587280022917515342947402878142786892751848694881362391516687213291672074,
  675916805913273055329560911274782498273466910915580295406445592684044320181825448609574487346511053827742966426254596848183677105229840507314736141521637643169928688040929058470178069195993551720122282345013216739292109924857679047014059669859081748448433080339068099996171593260861376478613689839695721058743754721367447773797177405466946083121614886229108016809508361554434093410793257331866565539069074072276728,
  640198287933787444342545099628053091983384573573096960163563860484639408768927038682694116297866863911215145400240413596554702606974128177382191429244040335750370880486724717954916410977013804471944624933674070144751919084339174634481077409996246463108802901258105479965609117484977538925446164333432516439851033418046379381029892474233107571235430328749368690918643799271646781380132546139170608460209014432467034,
  157603418092980997189232691402866061182150778703619499845951123385660257161775330134015998927980130848554374105464310730446588449247939746302005066144995232516764312401957473578198428831441927367207482416630205509604852842027363737090966219648473376557711713268637395777961314230295686249498626663996593800223562844144848407139683799141724558122217622453119377541448267087713439556977800101526457427310245946271748,
  130518596277302657923898975141742974010734363835302288036344611545876971320578441118143751350230825557213052674503472098599652314835178491434134665346248934865834662360930254226812836461534884078131218292402234198665551572501602722174114856459248116657097958029078610113638574902155006505547482684279284347751221193285010864774227118947523748393759435346435802610198844543765816379645585003537929402153586772061599,
  701304389949919468603150466097308617427092726738625756497573338007758428857407773576560494254036208837284103328899228808873577449639658562841317933901655476535272881760483763953797531178976703255806447486746697823372598418894225087296440273694230988789704862824442527135651132221566446779922430349638151705983679747548527617679832724930994528569047923836356421011420541811052459353982348661151621645392718867509553,
  566571449866581081911000560738973049497722090271786399869063077894226297629384652752991279808262562919599271984394774463897310742763066905219179932463113020649513129402761652686703286516692366950659261230587498603304077735352614838066697875996179029384701759035879459933818545357593170310397313581224189852304598547839819346791358502285541083016811868922275488507593547087601695092644086583300772776577498893230683,
  527952446163728706595367281508494138499442113448858850545941817904166860157014985800465653070634490020018879511625946455224165975395965450026247199446739129986358791584304151501992659219270578993113404361255499366689203969426885946710591847125376439266328340755872379678522181441959282361275931007813091845164915537327020246830616411825082765190430468457716357210637663050331336116258940943635468969348901554800437,
  647349574000385184459704579383521088970142641367156761782881703815551872786243834874278537627442417104708607608749678082266586428475000522678152204473549374755955103444386262400301097269013121708426744525046378960082226960791894834036995069056973582844560344226548143363250880432373483307027264681205453200195269546898265702325361489501562589086257566956222300372635522737874621757051637722463223441984220485359709,
  760176629680409788332067407862831107592618882099256658724828235893948687787697666680705177969102067490425944919243006457488558414091634390744460704466164293975643195632294053144332977234078216629720768210387487520438463331032025716506534881698779960477435605653763871412970981301059166153808220009597695685695392874211663567992382986731385190052661694351705512078163744509547670080211886750500040793521430194264095,
  684063736346794545003123086238168194080854913645575739273624251892392732312710669349806516787780409688800077816915770167905146839258101701797814678144978875205506282837880201330411796707741066738892522468041204347501812800994659682610531082940794573768357039099562824707945346382761726539480117699216725179330918852652186432017105122535931057441249044728113888889716435696902314250246351642187895555310169719346731,
  671306867520116590640787943169812480148489971534408099537938593676837158741565132088282024027193158582430544859524072677344860983663160865235879826982721144610608401619524467686440851549170034772698696064719945669969614460630197382257239925353576969742838528946618107802440706217546894263087437463228425627510532063421221719972725894161096321349801107144918169019451284669188050229423461104216036707211860989564641,
  401609008301344880221213657446180344576346114912124001182781112199449722370297472258744623436842531797709578828458305648621219046099618036859785523465861368415470428984233080364215697890368598404382181321169428026743015912285780707625500172363053697629757425468048393028992515002319615996322690256615033624295613553303044599371397440739259757062462781781814967599647198276038594934665580289944717652661452095027481,
  751270323604963517930090199688092092357093111700747158955262896630432574006749644171960317961137322890512181564273223030977880704016783433090772935331163576157405261562971935110817678241591151228553653470602080041393390727572579332125128630422940650855748115373214483457145242044193529506144704844511757587210550017271836399982976723501196760790571704579239561292213035266641041065436665094230937608259254414437171,
  707427604164699872521547488891576564294840557374901248945619504857817311958458337220603993217491790887462261562822584643301806545374230891230500826597696622782673758717237771932515824887118086628412918098562947497080804638793062916001147841527545862880629834218899082456418656313063283632342756684285503305442296216249300922224289235688534525947796199647626329152817348444595319567397779510245239803594544650620224,
  681242651684423005420194919677480022110521847195347635890330743122743708379884294851176715429274504183287178312635188480468783101512811266383357345828224978900856495403960548116188436975093055413571149661312325164130106897530070489465752851461544209268934570448680071604984812458272916022303135804537366139724842081355701803195556297085785266521870996319631220892076630875621829702612592667981999892457629512779912,
  528087362771169231209355629513774884421215107801156604271837967255480214814587822623712908592887233362771614628794706345442323814244434942805727308982183155797227099187888046084785000340258894716143607129572378256335624116413712207428802377165325972035646977057318436161281323040681804662929741944771010013458324712354083975137134075600103243917772791334630267799003595004764504139936214051539818673572201922905431,
  739498627118996922568264805192337839951099774099585600857337603673522860184799142659255384110911749418728485301195432117451512408145402007321619924919486504684478435555690778688711893114022030517432361681167272603790986652409595490554643645017198393516257687593458640709382164850296342590428105640433759248071573979904351224820758968630402283513913070310858507779446370933411985471700151639913817671839891908515113,
  678832528941739419294896222410720191356519294791161483416686130761726268850190336833121410844536277782844405165438864494750619032231893773000211924724877022681353702741861983172418774460271335288182639217872628194169809097436306892963385381917773180708276167770402410758926027594356700092377139442520376454200378227500406440445084429104694115003052637236845246235204538957078626311657870211946658084255687028100598,
  331229898945917164567147265034040812780992001929047230964572449540657121051995521491392034107495980015884221529055162749421914958111298255687615444573883022710121798219821782197542332093858826874826632458923460800646023151637739001841970938169784347722504617509502072902100737957667261458854336372429826366958211172914678697225155486512503774464326123034744091916152617951417099070038431402907294090957483664793289,
  738820220084033984110074303528797837576659253731249594981851460024350372412390671808899254707646324531598185808282120746305787435695585061533258334989664924756088212586165373827964554003115709859707125661459388688432221110636805127129889370312154152125070435420014093558867033887342614601911068386661172771185417216536248124529299420326857667892706364668872884934805908883863971085890831203315167363033466958221367,
  783468243080674738077194098029641431774089913247470647615041400779981192385607772752753472872882248836916120461891750586938135361045432564194309684871699999833114940407563607346556986415428246289229687410588256094817621875231999549216945072315536670592294537449524944224988708141400743862235763520443545621443723446357087060217234827625831253926948453307994346351569157337290489918129530654792009092533499181183931,
  820878155392655333500626789328966814298600850743155274531350044290457495907053947980131245945504432821322562010502104134138801703847872750053906385828100871174053931934868998277194639181559636632233973924735546288432002460216246078667910933827788680744193162328784934998893198657314330635972023027502634789595357144351771540918800970047292962998611128765586567703470246452116867159063678435543572241598585575927903,
  107560166632672353698424145372169143759408341216860243441685399609595261456838088469750146736562823517033765070282564484619027687397789138069028853013849155]

private def model_packet5 : ClippedChartReplay 128 534 40 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet5[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(1449638777067/2500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]



































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_14 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 14).1 (representativePattern 14).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 14 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  by_cases here : p≤(497/160 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply Hlawka310.collision_cases_Split14S0 p K below here X ?_ failure cut
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]]
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(497/160 : ℝ) := here
  have above : (497/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(249/80 : ℝ)
  · have below : (497/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split14S1 p K below here X ?_ failure cut
    change OrderedChart p (((1740731983/1540700000:ℚ):ℚ):ℝ) (((18513794583/7703500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]]
    apply orderedChart_at_frame310_of_constants (a:=(497/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(249/80 : ℝ) := here
  have above : (249/80 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(499/160 : ℝ)
  · have below : (249/80 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split14S2 p K below here X ?_ failure cut
    change OrderedChart p (((291254637/257300000:ℚ):ℚ):ℝ) (((3084356037/1286500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]]
    apply orderedChart_at_frame310_of_constants (a:=(249/80 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(499/160 : ℝ) := here
  have above : (499/160 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25/8 : ℝ)
  · have below : (499/160 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split14S3 p K below here X ?_ failure cut
    change OrderedChart p (((1754323661/1546900000:ℚ):ℚ):ℝ) (((18498477861/7734500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]]
    apply orderedChart_at_frame310_of_constants (a:=(499/160 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(25/8 : ℝ) := here
  have above : (25/8 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(63/20 : ℝ)
  · have below : (25/8 : ℝ)≤p := above.le
    apply Hlawka310.collision_cases_Split14S4 p K below here X ?_ failure cut
    change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]]
    apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(63/20 : ℝ) := here
  have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (63/20 : ℝ)≤p := above.le
  apply Hlawka310.collision_cases_Split14S5 p K below here X ?_ failure cut
  change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 14).1 (representativePattern 14).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_14

#print axioms solution
