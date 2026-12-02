-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:42:03.29659+00:00
-- url     : https://prove2.me/submissions/90ff9e88-d3d9-4ed2-9191-5b81360d3410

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
import Theorems.hex_bb.hex_fa.Thm_Hlawka310_signed_cases_Tail330G1S0
import Theorems.hex_af.hex_02.Thm_Hlawka310_signed_cases_Tail330G1S1
import Theorems.hex_26.hex_a4.Thm_Hlawka310_signed_cases_Tail330G1S2
import Theorems.hex_a1.hex_ae.Thm_Hlawka310_signed_cases_Tail330G1S3
import Theorems.hex_20.hex_e8.Thm_Hlawka310_signed_cases_Tail330G1S4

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

private def gridExponents310SharedP6201D2000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231492544235, 10231492544238), (10464686876571, 10464686876574), (10699569437940, 10699569437943),
  (10936126978815, 10936126978818), (11174346547674, 11174346547677), (11414215480066, 11414215480069), (11655721388217, 11655721388220),
  (11898852151165, 11898852151168), (12143595905370, 12143595905373), (12389941035789, 12389941035792), (12637876167367, 12637876167370),
  (12887390156939, 12887390156942), (13138472085497, 13138472085500), (13391111250826, 13391111250829), (13645297160462, 13645297160465),
  (13901019524973, 13901019524976), (14158268251529, 14158268251532), (14417033437763, 14417033437766), (14677305365887, 14677305365890),
  (14939074497063, 14939074497066), (15202331466011, 15202331466014), (15467067075841, 15467067075844), (15733272293096, 15733272293099),
  (16000938242997, 16000938243000), (16270056204880, 16270056204883), (16540617607813, 16540617607816), (16812614026385, 16812614026388),
  (17086037176659, 17086037176662), (17360878912283, 17360878912286), (17637131220742, 17637131220745), (17914786219757, 17914786219760),
  (18193836153818, 18193836153821), (18474273390837, 18474273390840), (18756090418936, 18756090418939), (19039279843336, 19039279843339),
  (19323834383371, 19323834383374), (19609746869593, 19609746869596), (19897010240993, 19897010240996), (20185617542309, 20185617542312),
  (20475561921427, 20475561921430), (20766836626872, 20766836626875), (21059435005388, 21059435005391), (21353350499585, 21353350499588),
  (21648576645682, 21648576645685), (21945107071307, 21945107071310), (22242935493382, 22242935493385), (22542055716063, 22542055716066),
  (22842461628758, 22842461628761), (23144147204196, 23144147204199), (23447106496569, 23447106496572), (23751333639718, 23751333639721),
  (24056822845385, 24056822845388), (24363568401510, 24363568401513), (24671564670592, 24671564670595), (24980806088083, 24980806088086),
  (25291287160841, 25291287160844), (25603002465624, 25603002465627), (25915946647631, 25915946647634), (26230114419081, 26230114419084),
  (26545500557836, 26545500557839), (26862099906061, 26862099906064), (27179907368927, 27179907368930), (27498917913342, 27498917913345),
  (27819126566722, 27819126566725)
]

private def supportGrid310SharedP6201D2000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP6201D2000N64[i.val]!⟩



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

private def supportWords_packet0 : Array ℕ := #[964011920728561687115575024814762004734922374338931949700993529222264195710298646891351006197272325160441871149965207458473964171115108483150297529417543313421061174937185807920292533778917573968518941130948438446812080970805213701703469921821637521675269181553164579504476411465075746859997071767777972948465965721277765764048622457503188560855477226266736091911478042144260433690363484409727158605494039821335623,
  808011367296128547853792088664828260970831178328174995265748010105759268797238335272137910045289530754883730205283717406829446345162161776132065017090352103945114938257396106158315542080452590763390421422599716918177082928226519888766885723553898718167797379464926491235530911594139560748930354635246439411544846493782061932728250935184961290057309478171911883132211699389380186758078102063446900140867547152360048,
  416697351723485265777633639616614563700392488776631988610950172920361564531760671020634140660982718256319944886023920008447411828358402342084791520776295029964282946616617174645592208749903491594891883181460298407292399685938686589122155183259425895938340928628638655618089083113808889721408714967624790425652061557651685442790045601593744475714129487826595280241319662744273658362974184757372125157751484090767711,
  941111324057752761011542814917235249353197816837376516091139615449817030050988684290514674995498813809916350962633812090049374537564059794458327318013824175649722054107608373899350683607062327482096200968759226537660077848485099161664230966933495743154706241014843326027460421187493729924413784235608715156161783469908856586205785307786449925140493900265985445762996438944726899698866810638604479202166736502422449,
  1050635753925361257617193159194359251718347996011582025012266111352159561870842960290301894939706794338795466375637525378718090440964398436062559587358513617903093082046229427612709893997615576789117190913332536989703926475906977347244864787311845668339142850461586210298564755862056286147546959440071418844827046105319582410707940815771778467367492625273381483444039138505611091000088140412894749801095922236322561,
  1025643859919360191954062592342581348900574862008029757865100058250755905759146322748791255982789843896031901494603161252572134009309793712197592485981760359137481885815739172772121487075123263407208449857613560475285803134298392670302070250637395829260474955592654094287138113585231772014267417870307762673815808171034254992198354085258731388164069596150283629219092672988302230701601067878976890003774922100757118,
  992713047344058143423471087817496651289200102335003464373838385337184370593063376354351249185171835567231785321791160098021193154092943167895712081205524090974537865356147812729970395462698487572439735742078078329869312072738106503101131488437074288743071925521390420174380630571109643331581201996384649020381518659929495568950954857444000722005906014524726401637667338852134797509776985324210410131291336045587150,
  563868457751363150532519569615167924449399307050908862982696188268297481558371431343513031031219546016950653484113386173743465460805092983803659926969617481937106145220491626265099172810724756141553787701429550200316729095613105415346996736813238487870426293557613888628679857680086440625016555881068887703531478986588894571978645442399576816606492247764823107609144925357093283060269911439463806585452124972336715,
  420728843316329514015520328820243126104897999424889046095483047577265496887862397865321949943443754580576850241521893150731186581907584531278068267967176830824898508097668903211303245982265162576805797328724950487729659513955118445979482703269205677238956361305722469345401564035624713661504335722025594648667724026554749470679864730272324998751240905196141778106405128793081500159984704127286872276456378881313297,
  1040687915940571194982589869630491984035199187350061756406935686945332398705923241413361031265329538430737778770393496296316999545322956038299921198517705448790449419117885840926225167570149520036082120434148454483374083689669817900333030625641284315733197200737914015328408643217300448695352949921207184550048211555895677529234064266094759285842681584606882930012145761631985040951046975725196888625160654259127453,
  1189337565244662569516295435361880426919615036652447840039165762853353197716916433429848914925579131763313364868651661505367130329918241511975940190749534054028797996180800459557272417122262501825923512591437805800922993634437899530836652887858258664316238830191568783054931247131565888531658455725884898021456976152529671931452820507023046311663115346382681525810097589436050982714457156970984214012503495179269995,
  628325776335949711913643157434960783303159688924764786401625406004489535122443489719238735736760022189998473523785136876857849549587934336587998131663036167395359642202787548685877425843159716283579181387532640040784933482854088237238960485989551681843104654859806347015903098262122148969723266005858946154832588017001626374638008599698832060569814565799352528536962486273991339688254671157499598903470069440588204,
  1089073413793509980766026513538636749021015422931544720947922162149996635508146792052445609863451975665310639822627941260865637065067888999239692363280251356336030170013531847297657503691854179819871425965298345095997015158951153898500814052057373974519480090938814543382998043892095244502451601279149792039255631002870224882001373878053516332620697787682013406164578425511666017923384831373922885470022997359037923,
  1174183191870391188264143928978828196155582510779806814225145472212936381865565693798996979244470570462332959578889334356151085704626460358522003607089373686025841561143310525469617354724119750272723675678183872254542258251768119811176399253976523150253539312751591253269179247438518468548122832770876084662445990587519922429473035839948503707830895180009135365714376843852759282352534892249807345272694136258623897,
  660507441729294186241591694034021905449458588712570983513161375423915525491226215145576966066356283636942511807072100785664442124601607891278742531898395574650274597869046568723852001229085835510959319229963111962081517843801747642317010198542024920657256708459439648212567457469003664065202078015611121616446718739285816834061622891564091225703207082858719645082337163695089862611468573811367157126787965040782651,
  859607686121015778910506791320663560482480603514599263909253745276545865629348555166890461937272628895449392546383982985131424429664574058349146357248058816188863935641653656927712794145862868657236614448200051176666992465504161546007564731770463718484740128648107583262258876989951734779930609453056908587373016950983564237258157787954202481907170829282645571698003933638799028914913879670804333215675305884048455,
  717729421988854602536708795095184508740204885070593513464007642314421980861741144969239525576387315185024423555371504670995076212145627322298737795889872292442390098339297237999276900512837203631791117775300935335642914241842558697286708786976688798624033663881056314152959341246606491347266117268168172910776466915439965089230014829959250317093229725980531433669817182657402190411543366131357440050695150797721332,
  912570450036116963926825798042520383169194066423517794329381625159522524884247570526267010449624577864528227670200674625558256383360379218126186509424877065313538666211690757056723782907269620667665435096539579087523795734966932917813405222471023250579774577299691511747536119294736942831648506768647192111025191985592972627160061414588101263292218822949596605408665714221211273260564828108063143923996381840508027,
  1054762326372636229643012789234208126830569919404308748089152200323784600646613151391986231034259545890713819701161629342885361538422987378102993527369325153113162895809154930675913272031324681963436062980510767202364182154344187032126834298815671395468489983877177222840832108454808458896514085779360614899202318129201077415441518728195996643803650917304207428597070919946422069620213113644216285756574970204993319,
  1078234863877986348075614322055301739964377202444284971444550901181089303498841287768841663886000058695410499380764712128980175347346807617829093441698828246061559142178239575854356923768792771937766262815552747884690924078066318644220156074704595934274995991684182632016280615236007485788924115199756355837118335165054460733672879764396922364831893774572010628701940704454700296420824661500981022246074260317089701,
  1051141692638739667612389375654123208290525781154897603933765857666523921728897603123515147322677888660652695828031398336477134625723287627893353177635438462656562317248560216228414080898068965556477464117671813832136186902728827217105993835955817682254289221895178659409859029816613701591109603547920707132252959355064883355576244447065647299758137971556829857655286601787104027665315986681391145451956177452453854,
  538301021507573668849138100405352493266298127744248950805739863978344636690131460986047968233887600910042649346455164558262682704145929554630317801812658608387757310220239442549801097035333547650465168920730058396649519285936665482526363428435365770328860440161071816209485600251118472700509699677682068367621779409225125343753869966330433027928924380578706191524600780729971494463878940320704716397819814061547270,
  663675059634171404156262809769291368218168587853356659340938807767512371076588984356071159224485997323997540319657669900434837529451255895666596101426476160612264934874656094896284569654060664950705603708969129684700138638544334134254191083535368739204762668712785434067598727201547493445869393316735456858061776112491307551308152931044699481451921547176665626601274105043626362239521960595118882735464789624894002,
  445010759736481732581440667492438526813203646697807422496705227824222624863224768385107613522714807112597707423217187789771018634764903153203034117730954606680308635811700668724808944399300661670364905676882162381078853951051710806464899432775477135743529770070118577872517211047766896942902796013672925868865495015254760283934287892097554774362806141805228457909627427741044435584696318729582414573499901356922983,
  602736690085612403486660713933544425929751332388358447721313538107170454002703062621013856598476112160942556525198287092195821912915061623386802615249020276499713408324113463230217426286109898893301772609347313179395048200489873565975215707425718721226220951624404961581445902489725890474000592303014948105791122843755494852997272459312514323394023934588234474574796379891861328245206270732135138200381986544753060,
  813989177002768469357036223171808132182017801144674515134585622898246349988903497542438550898464235627861183323961156204085389024049553086385772637810077610859602824164672830938918668271817779960377292544554591287453724271324368295432542826511004556294166749561544386503720420981606780720768651564350456501814628340848542548600176808887139693643452521868183041872153515558475302723793001565536259094530322943785197,
  541904151547679189279939567050921118831268379922266619856269274176633859363780095299096811815625848340084433495463087943974184196112537963764910103475145723985766068241523224677028615151954783295536366229856489152785593733560613138893569007119737902394973417277118431311889786555336255987482025316164398200965783926881961073608295161972639641229837823891470752249721674481821384102758798817274541475484875545871159,
  765651809434417104257922479050354250868675994281264228556842039148767884765823623372479904716132735884158536891454591146112113128798833674439266472619332895812946787935558968250843473333318858776107574865277150721722455749093637508378146601653670815073042345410928254955991384359516503191514127074094802778400690219169833311554230758094611404789531174605675995060498175379270104097372728937842387232632885787209204,
  1003483118425788164181417614057287071385540499369073811725898031259071085811086921827864196148953338621736540470768932558806690572681991602290262481821241108551090110526810436928325715652335669862692903920352449432640707267251281874353916030154220510969938219526505047433384384478398277710848951940651660662080063398625806898747333930972904638072577383607687189686003800119567261702470976590388402787960263440788010,
  693232604148483469790957557508884285694788752419627185880687485088947089998037689812341791755750872714905890003208910825150493700411743122946895825947810700564760850698792138238912311860264698160284158405811148143371073256433846621955418347310294008436635567930611756288058738641790313076050650743051481053521190934381028482201854668297177913472923393410432597479744667020565575701613959895372047600917454444743035,
  529883045823903016035872658975611195542810244153241341795338883780164889060749554610184825967906888224886576450322433792432534006466751461408952931956064841106616981738550799611926286981943319708930750017171754691209524195459957256886360823632959322974416795010825181891574587183293567502868380457633419446772343030125704641655715936639637593280404479583743826326380441082972116240835602236584512710197149565941260,
  657178267729883711917187336300631947363527547037426687168839572760064193012416166121102270057013459879025609561627524095666097832746760623054443587472565111395112800350502911815157011141183080424805926243402614480230503916427531397431310081726120472971164073112829220416556615326069771077209195954996152495599491026580892461495784027226844535924902212659528473809534786831697256914377671199913590045929356494777309,
  639632995604610167755574547434258094490789371699578749219619987891178874170877405921914378361668476326750540362298535093752160679710399812285836048267157447584192502520330056181434812131674782031017547806851557276113226249950802611370184651432513805402199786431257900525602451988526300353751301970161916272600789082514813121194647528965128276955450790472166421979252683480102556135282857739393418166361359411520793,
  1046043313225302280484648930770241853154881246615003171216924492150337833709318779430757996106973416943752338844623098301747862760469723385546089302451555962038290716486063534157362790097112759382665390908815189601539853776188419217480468310488573844832711252673846925987274306237382292999843159320077276683674210737658987830540290156763994714423952427160964601643300927432557709018800310002505389799715009603519961,
  488105916042722894613731850623156106447022674569367233159752335920363714129294638796541523314017968398722959037733710368096193442037973847129410694462411700816424401612540718152447144846130774546917491596339783104769150154261934727683112097720654064652108230188072001415224099788314195511771574199837342400263959466214765071867174522917894102166552580894181254573549108909315350846869894136794162485502582225280904,
  1068522134538880861522503669136883271665703253079681937794328073491229503745010873685069873876867358718582850455985352499499696795175463876022636586331377865139821204160918199879888167007085178125238635172365341923668277215347408331562894252577527306592634313021204145530775833245566286941235360000315252435016325525877434401094760041933455062076426978396698239086285315224935301518163149072857157247515848651548052,
  1854518686665525450731134261954751673180510917532981578208630337392513914691036307354810683646291210198047260607732009397683187796610745083221155900449045807989288555995224760605319644175110994895146254532342591477807059598098020803261753652433085429598582560]

private def model_packet0 : ClippedChartReplay 64 586 39 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP6201D2000N64 (by decide) (6201/4201:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]
























































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25003D8000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230608703418, 10230608703421), (10462892784408, 10462892784411), (10696838752936, 10696838752939),
  (10932433428045, 10932433428048), (11169663926317, 11169663926320), (11408517650921, 11408517650924), (11648982281229, 11648982281232),
  (11891045762930, 11891045762933), (12134696298654, 12134696298657), (12379922339029, 12379922339032), (12626712574183, 12626712574186),
  (12875055925634, 12875055925637), (13124941538568, 13124941538571), (13376358774467, 13376358774470), (13629297204069, 13629297204072),
  (13883746600653, 13883746600656), (14139696933612, 14139696933615), (14397138362309, 14397138362312), (14656061230202, 14656061230205),
  (14916456059215, 14916456059218), (15178313544351, 15178313544354), (15441624548521, 15441624548524), (15706380097599, 15706380097602),
  (15972571375664, 15972571375667), (16240189720443, 16240189720446), (16509226618932, 16509226618935), (16779673703187, 16779673703190),
  (17051522746285, 17051522746288), (17324765658435, 17324765658438), (17599394483235, 17599394483238), (17875401394077, 17875401394080),
  (18152778690682, 18152778690685), (18431518795762, 18431518795765), (18711614251804, 18711614251807), (18993057717972, 18993057717975),
  (19275841967117, 19275841967120), (19559959882898, 19559959882901), (19845404456995, 19845404456998), (20132168786426, 20132168786429),
  (20420246070958, 20420246070961), (20709629610595, 20709629610598), (21000312803162, 21000312803165), (21292289141965, 21292289141968),
  (21585552213528, 21585552213531), (21880095695404, 21880095695407), (22175913354060, 22175913354063), (22472999042827, 22472999042830),
  (22771346699914, 22771346699917), (23070950346490, 23070950346493), (23371804084823, 23371804084826), (23673902096473, 23673902096476),
  (23977238640548, 23977238640551), (24281808052009, 24281808052012), (24587604740024, 24587604740027), (24894623186377, 24894623186380),
  (25202857943920, 25202857943923), (25512303635073, 25512303635076), (25822954950363, 25822954950366), (26134806647016, 26134806647019),
  (26447853547576, 26447853547579), (26762090538573, 26762090538576), (27077512569226, 27077512569229), (27394114650180, 27394114650183),
  (27711891852285, 27711891852288)
]

private def supportGrid310SharedP25003D8000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25003D8000N64[i.val]!⟩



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

private def supportWords_packet1 : Array ℕ := #[422086275968620520760734827870223143845781852585735855146689118307984395850823614155402329610158952349214870451358371876112111126235924946425974327742706035508884013625016933502273080976877686296926026316854717461547928955244462248778064354198059751551627319458125242907842928891655628096332108960096148709926056797014197303539968452015766013993185635121922055865846097084837201289478191741823503610614894539296217,
  813689140415978594780583917566874150383850630220607622525356523279724260683438015863735925675660025163265000440287198706447835875477143493469879769051716909295493086921475062480014165573697395250087521266437703907906201627378347421694211455483356429440301264117655016024023244775399850090644208257547000759786340106527589551299309663669705600021189396027578162320662089181316488222538073484218888878354227465316499,
  969057052485819031981074235334138308083581293387703761002684963561645913714138189489294712689712418801037961357513711096065233446228806088537007148052424018867425147472667772484610543488067075767782156131723276967745646788346899815508546479818071703915856284658741828877806872977130903218615711493051013091007093984031853939822003304666954685511442056009729207575124240141523056520022988097557939216145619238404571,
  383124831097502822444941111082721500420362148330928907214785586483475447294074750218602574341294315748950242984603432384065648641389920729224290912345854948170280792414163159248572909620126511216436071451315200116211482213593016808390057599683462403356102047703071868333875746484616043729927138041609174677361600473529310111300874464786027402025204236561862179792475392299479885761587778883277532250799108112082255,
  943329042836657263160579937712649519162083592554677001184770328811556312556779123264275754235840981903104113351824191926097505783772810878309743443965344685289682252940541400078743346087299099908003955439785765386274070087050574215672317530738880090706266677029097884120924891064109715901889065199158043806962848249558337114752726325627588990771363120051027367974134365148879774683547806776030433865147249581204299,
  820843166550316013417623025191651240630663891358158935135627228292198966933023852245759455130731465377613976564635657328080425090863276276574745929779098302433571373906584958757316845428898447995929002613736542737803134836357970649371544794143455780991457322979121609109258765762277806271028625753197485195467940789189002307869351347138257064965622431662350439904901351723760524601541868859132495831311018766871077,
  736390450036663683917357603155383501461558538323447634689927036326321728584130612782558031038907273721111243657284353407147692047779624330262164540017366608945069617940769871410524900780011885549236724191551633803880108699261507674465446701698371169360918436941837525334941200852065773761231477484171505326455528847610424039198614759111603628706449176001485379750671641336846373450672093549247478971682073049511383,
  532911273313349219003099611519586787823539007470852581344956925477208380962523923471434927628307399937327591470756320843827785206732497662943248297785978736558645327640746377416904448226669866929029266307584741219102247070807009620271102595291119263632006347637163435325619137325559530763590059257889055231949369554322356473626755241119058429063440200852018551457420515786366837532266624797250537294620785210093116,
  1169378342293155066042609947964992499274283702667095286779404506748891220642281784185385439610577467882181947108006392347234535615797638534337137708295590167449074231807847811999563738134463606855146624233996574644537266950995676754459661022383060909809646849006205150063753092841935170786600474826998496951640346283688327736278596187322742877994422502239003796003189598298582139389612322125963945134293328525379062,
  776670812483921678182661426379084305197483055622235501505670498273806417862301526800734505573688021524403589448040675208832604136835024410043851347711575086574295605686806544254541748503980316046198624976936405637559402652616330661884267916006667772982371745087147755389396647180846563162467745277143751060769264592390242814366110613751654480341151432964901539881434798469559368420830646705807748626016076138748858,
  713001485528930530698720600005996866313470519219173532100195896778147288954118066965101660324144955425348152228740949374189691671453811600557234940454292063573674267948214593631425013950153072836778178850495267993343233736614574066958196370132544396249490063539044553595605317401559702580968266849478867073966283910979948290459221778647279340257631159052071756272628179425979133007451404220828517044103372367291589,
  678692303635365855236297973024167032994126413428977181181915793824103009478348725457557200495916601719316867491033461162012593396452730779068790384250940510899969149151866756882316686324373284440312321366168212383626074878225778351094326896407463441588329861867357336277816311436126544678430833918090204190058801784398066641103130076238901219034259466724441626720599595760272154356627539828319707491928833751569234,
  862208523509682427798296673868187661861030168233860946375586486689949991496791497683571769861526872259120094644248330873592495654361979679535908307091680815523218814754382281443032219329972216091566207224562355646518627973764055965000011228729374240338129062467433403874008325249575968075767050525965121350309698577431150990215998979920247390002751298263992055450159566210259982645640666488782316463005771462395851,
  439799420819084435428329667023876747700448815281704332453748614354501915238629638304856991208548951751613444165238781676610934563339424366965421359024013957214223400111841933143769841154227128355574967946161810763517498947557837627752873943971453309766806863273624155766290774937161218306915180278033985887273782275156040004932428681081871702295473827032289026789841167703924602772062167265763794029139431846035714,
  757868527430622908624294220027460183364525951410876772036158407269806100178910221520866404054679625175087613319199897621143445555481229689496170988149232716536279084316465587812823735299634673833390476166664363767235618326113091059426022656547494845751471405048805454095496672603283700104142833131399274950055440609309320634434921743403284040772587823889705055547171126153558525826887723044575362520900718263600245,
  979085725059336577534916773951879124896808354760289804232719196233817536879696859322829292170929692227555337790389436608759072618094230979148865461022705261921230411471566291707733310725938370583727310624273477729260029050567758517629857144112524379140177617449492331478073312088459208076432606812703658753609536380732501648212159262517577799467389890255686492406387920303317390335359645830352012958489155826630512,
  668428018855085007732764000635577689618553378000029003777241632615001180092394310913729352106385242356289690198617193069848177277338857374497015512055454275869737744886749219171291838511205240685368251044489603682028028104233343154887300948313241843966830267532253878749209928535130635738628908740199354496861692121771790427480596437843932294856630705645258175662078156830496149029014573706290031304186013831632949,
  626893856805943878557289280830076113956063634361688031280834373406609734586100135633413494936687917475954598948225055543657542280396526247963449087225809156367559990183493280844422565372686176467467893193044666593842951124096556332988557247119505143394234336627250491514230272982798417563266729626815321299629016546779297127131845699195838013474328005861516765509391989365141455289540511832392590786565635263733291,
  1088776448904603404313769041217672655421432003646274960428511493629350161852658022657112566262261934393247278601954088950661447549338507110033954842554175170788666259405897110157259548126559746969024898352573634085813706107064075384821280693801653523591418643831709737078106803114154722301621461619258417459129102951386564694893317555840852704243953257385606590444029222762926123997901492212258364970229604400084301,
  1056307304657412113498533879109083786054055310021339066323322094792099977206570461825507859025421852256968246738904017947717463508782959402879056178862141716581979467918484308070619716639263012855279749460714933149811550584006770441890543870566098630979559580396177805068868126642085994770581232406545182164301339736476886801271164712324520479609208325953961903542003200646721250654436590641833457170326700419829032,
  1170919080309993370682488342219235878940303788198380238127216735490506161739532506700340427335301947022599892751742359739672061189899586773505592053282020183454474262909554213581011801571729978131864528855166442691195249218765720191359983634381094732097900326015910629376512559818543864207741868880614335047471058944267191894035742734279143229671124061882667781863214516107101590685507509956962272365071002070786916,
  1026477813858486015271300204623446366109361540748559910454407457781588583491000163137949717971464982734375399707654327740087918693892341436054304324324533748982163790216011623222497705366918666385649662616571408297707274889894537410726439964066173546809061308481500516381693462146851526781143764762192459183348031430503574324043521135903794365975284404160607802372514413567043159217562491579983745492268635481938704,
  613317391109547149069330299597862932155711471877972949850265738394630535006769382381371102191083469360766493088917291247068527933482514475627807072210615087838599883997482502290190147053539214381662267228990963573133362966726059326155517499417973385622372430793144662107842617441758124463327850806052453618152390376994620355294065092193731407533616827337748583883913475046622044022502246174618460684253716879829379,
  798522073942240833373760083161051005231049312644210359151211938401800449509033704215403805744883745995213208707136456562738753090106378460217981407027515920131774106172592985529621042548961616689227599232743288153664208924460512410998751659636173159258705735026548186705407991667512065605863154677447618890622347303409072022581635698884490770080067571163920136614453408899686539014643120649970022142619520485228780,
  455022782628156476376537200190170052198553068803862951158925211739826401678220093921954047966501817406192688244669463727301200009590192503822875817057777998695144087728034446737488945739810095964241813714042514269197323155251109880994076707184383375663191663227629678804979817943500773047721598323521942710304990104490165874698430093189074825855436669492658674067610174592611098244413484522314164870906929168184188,
  977526137986638271141677205378388895729271866932987766702190096353003603544065685093868109293732594632645848429206299240095998615573302587406727392396465384186568089618071526792195733289329099172583211005108780348857753988684185192680260725206242035132827791595077864663066421114215077811869390399387236266202739242998535124948975205758194213028835436126905464709526373657743293727477508528930282533646350376384276,
  731318783737571451930505781729564142791468306208856372117466607001553865807648656237544845349292868182068561165264129368888571714250718252989786718889850858217100415631362697990531620383910896496471296721029295204226072857125465157561745274454890985828854293221780256435219797043174199909071316431106073568213015062116559352048338300277322349967447541354944481681265073099094611899405452986785646783268350081451305,
  1039067880755398977113261421269298181149884387736410223816247922586424275893857078069893480398609302632736809044483281193859575115482512019119849717242421354006167802020464000077693174522200388963199086604028360293125082409857583303195254578227869733725063860440739698019740461367128800536090440936252957251928292682790329261559313390213474181990581971433289250130101145126689226055439285347986814397076158918757650,
  732390740132950291141242651394823808722485665940090170027163817035856645621284945580692093892578513296702115089589061917437710108531483692633987313768566847183141518224069177586871490846962118803145761630146675259792737724777951841460587409819740535247790126138077496403852406687696156209625680395710808470036597285771237743965878697006925226524130074717187661699882019298643795467268053015986059292234607848920676,
  941772595455454155537872237069530227651202075695690501250544748129586240479795932438658017099077243914988652169851821818043211302246089538780708077080005457483124129896511015648199352820572223454698513851696400879301043955973707469804942518462674756508137297739773545859527446755347050287155492328340881655493026007768889479110973237770459342191519937461986534440974605209389670024736337187018390728814191066657506,
  662162674984285076942883193809082168526328094202802027872308898719277708394248220206967398411355273034652453606607849730011348699046423486327495580101182709623615317622855940160894193852156970086920585328972796853435572301583177260213647320115501595088234343608569501309822375140563482411060978774899930515957928833588529344086805140251572605692369108123270530719335131754097529707551086448226703254208496005464573,
  1012810660066121622411283741486081218194317632187090992404985432632713295801070666720203817027840589252788883782769789866904629238988415238845122097872676130194983736921143352030183060729240418215428946292672551878010597803432232686600991188174020577994953556612516831846218801176937033991147142745500960282957491449111581739094748754191638840721253033382258323220017457214003349212265269806667004665124785090334915,
  1077596281918435720223894766966989999678789111597931717539119371190855181650648722784583429152164557831040548117987984770858204097237071302898259433395274067095306846126932549845867246675819539977807237459975031416122833348451004797483505419693342112114857548100973385838044003384625776530832049106300264169303013571593258378004268882345370108186949878786548666627931979813109573400376658203659332677862013803011485,
  791813108518003402981829192228118221281724598752969180186028832049891722001647154094768919887998253364121183331596166003705490765809075020407029267919283560952086865343327664533489471863499865511815117307771637944435137325781188391492308999418994338264786150274582675900989560625265853543198858021718838460695144538127833547667495346899172265964346411721820264563636894653692560208888898048193017296742906537878473,
  578902291277045467539853884566906232139932384135562451918039099570216110903989567773478138587796700297360551289339090868521816087392677146821322007599191957544225026589321311288237495451210817535654881850322522751253901649463213774548233068636490027418938713777521899848120962108272419125140410918857523980588306231535582067707227906558390471449131346622921877701584916769219678192177066819750588316414554997152892,
  1017656445332785391908478977415143354904045009378017004783975813657871389243594284264396368770644395621173042452952369484365063263535008043817126173649754521773775357434170416127246191490566265316286981909655181336655034209763217951182351705994417557304023952086030572883458577338006328441183375147536607722605113876096321221295101074809299096099695089935601981223797316634602729401852670381595115084520264042794319,
  567050986266905808701909854462679552848539046478007388710318217735021173237826518162687311265958024596698198482838052205125875744585372378135890464456761920540208568807079815690255278079778876981655753000482821933244888160651208031760405817996226627211535977112129790700695186338530766123266337987387788675787184924546413070268731136545773076325928105392765520503306311154048427300014805635578006790386936702673735,
  580632809466934217621370340140546750141642152210084449778420818858463675061437534453164447071206660345354025006000811426469920890733106920201843683069753989363801795774656183226746533097183674325270551945241940591205998184448331337424373313092120392782140439306053112740192505556630008894663048735330467625633607192817072410278029165826609121606511342651399556613199071462844280611844905036268996383335996399972186,
  1114673614097522455228304591058270921006396319085109895030478708907834296995452744905723847805919153870704313716537356744977946749610470442429389065031850933475764976615533629248396792269403539315129060071397449682339746899407717815514439828031625217643330137663361914714450236086945080341083287367465676807322244366441881680217959385095613660002494830061323631548677700697973447356035088263651813122756832185269321,
  997490661997701414713862490056495272477017418804888816527423404969371580146824191130117239873098524975851478205788589626316834899853508176128203695845150706461215600170633867237525778813825656863714301196169486241828679494598129708950588927966414723115473078118875813704484525345121892202740461769728193348752838685197644618600378822473084107667384564304780827462219827913070219182034085861254312872156117654232907,
  530494208988000367564888979831070215410214904940918426172800396854816245168530310010802531052225828740423712283225944358600644636632556910845630151565446440207816091112010704014475863476107684698015190931370466473925864790906153601864191722860624481636427882729944045673658093332737299946259590378168784264649504082982871511050301194877423158393914474261893846842323568598271064163322227513266743063763931246236605,
  803848688932035762509808195317990218218457527428662078526868449020562844331105350856639717104742730599052126334926643582764976012981739134653528880408372565737969151574318719724736403720318490441753242867105315699276340993033145146322036588437023492818685031198346158503137604014546760485929609328395264637729115936778080988708178005590405712308815149526143182317483880756732682533876089891276250138725424420710950,
  641068435630632706650912052128770454397906892244414942176962629215287955218072715531079700862683806140711490994237357563121861637254158742995963045719552423348707866563167940685276862534031224060044441221827735913335354204595787685788134812048210782838213118947593101199902610113548131937367301162028548917054908521341943837058397820695862098109761797645773712240896629109859117140782683575353345692796247533447241,
  479605171894227783978274348835515682362906403329978222566807009062766629579984865294252928201315144335116928879505265140027579174538602779289513263732742857513842880480364759906539048569847650877606040337136347051178362262453860483808977543575698471349749808617889804328230553764283069699896548016927777094677676389380388779888627982463821826989860460067866492363701328444060141018124304849175428349848216302122246,
  655071739082630949397996234394301576667646569988071844855009736343822563216419185306213855883320943082906898075325124552679371480242409653472841117085242953904238300595642839102022775177814493050082910271119802291462745504708242526645424731098047386203074154521928453747061897225418645977637748219131478503604648695429341990712840024311326028163732784611863556428207898165298373218627991671255145192976110387841549,
  391292608370602134455295660268719795856739732065722958912596496541205247257160242676179778548777597341913365774660020477105804513054727879317795848377361081689938177671245536515198540259769721035538794203096022305501248316805060880619961421680885066204062605407280284098982432251976717716311178811042806622429205595129678056602726652897919190834711175232915636669057548009412164981302365431955551090159116093499173,
  470069794243487836926896824146570828000749762787348201481583318163626530702192871545102910902283253556142079980866926574079825415518881579543022856914983222489095130452570662040136128427312467648231057611352586858033720310005993033401427648541848669586770483365477015671348679399481048760693228790663431094800940825020915076082952688110646424388602003279623516272064462935622196194586329845278764158905438347085149,
  597140493950952008557412938597054719864504518803399910413349686250283235639438201760458732656234168034221424224191366434638789071138105221827420005666837532418850193030945665173491558999503968459558813631100136973327715199287704541444771597093794715818258860840225249164102052700868926410492999202742017993910127189304140996522503695266209015689864176734681959611116980540936168494158616465711340388808945460334876,
  421495345459182728163783531763124942348701890451997557170554365138114401530082754863369348737550633757528681861119198437082047776557370288387375510334523453285671780802030473023897674423708801327667742853578842995334075240479531257337415057008274659998608212339625246570532191679073531846601336144650668869991980581784942613651699624868357292646386190563008125103055881091750856978850740763274705323484093374649771]

private def model_packet1 : ClippedChartReplay 64 784 40 4 where
  core := ⟨⟨(7226999213/6407700000:ℚ),(25723389271/10679500000:ℚ),(877/1250:ℚ),(501040854989/2000000000000:ℚ),(109194111721/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N64 (by decide) (25003/17003:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1277158427/312500000000:ℚ),(2551580231/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10910184967/625000000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966576527549/10000000000000:ℚ),(481651327/15625000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725201540129/10000000000000:ℚ),(15921959987/125000000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45259992451/625000000000:ℚ),(40518422843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737199999203/5000000000000:ℚ),(157855796513/1250000000000:ℚ),(148387588997/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45259992451/625000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5349686770223/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218955604273/10000000000000:ℚ),(267890541917/625000000000:ℚ),(40518422843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498491753583/625000000000:ℚ),(212995512713/500000000000:ℚ),(148387588997/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218955604273/10000000000000:ℚ),(267890541917/625000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10910184967/625000000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725201540129/10000000000000:ℚ),(15921959987/125000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(888510494281/1000000000000:ℚ),(381071323227/1250000000000:ℚ),(36247913091/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7407968840749/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(28827596313/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432301264939/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(28827596313/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45259992451/625000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7146437018411/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(189560627129/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7146437018411/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(189560627129/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9785954199/39062500000:ℚ),(109194111721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743174054483/10000000000000:ℚ),(809452942563/2500000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170518703853/10000000000000:ℚ),(1333671392773/2500000000000:ℚ),(36247913091/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743174054483/10000000000000:ℚ),(809452942563/2500000000000:ℚ),(40518422843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199627444409/10000000000000:ℚ),(663197103817/1250000000000:ℚ),(27349214637/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170518703853/10000000000000:ℚ),(1333671392773/2500000000000:ℚ),(1082074993/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249350672733/5000000000000:ℚ),(100445114937/312500000000:ℚ),(148387588997/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2190212530921/2500000000000:ℚ),(100445114937/312500000000:ℚ),(1082074993/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7232046499519/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(203271555867/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3485809877047/5000000000000:ℚ),(663197103817/1250000000000:ℚ),(31919613119/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649058804137/2000000000000:ℚ),(212995512713/500000000000:ℚ),(27349214637/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332187218817/5000000000000:ℚ),(381071323227/1250000000000:ℚ),(31919613119/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8256378923709/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(203271555867/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919145784889/5000000000000:ℚ),(381071323227/1250000000000:ℚ),(2088744809/7812500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301792933493/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(2088744809/7812500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7046257110509/10000000000000:ℚ),(1150231495713/2500000000000:ℚ),(136080244011/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1514856016671/2000000000000:ℚ),(2036451505003/5000000000000:ℚ),(136080244011/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5762727915677/10000000000000:ℚ),(1150231495713/2500000000000:ℚ),(243041010247/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919145784889/5000000000000:ℚ),(381071323227/1250000000000:ℚ),(2088744809/7812500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6122104594221/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(189560627129/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5762727915677/10000000000000:ℚ),(1150231495713/2500000000000:ℚ),(243041010247/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7923909371/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7923909371/5000000000000:ℚ),(7923909371/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(7923909371/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7923909371/5000000000000:ℚ),(7923909371/5000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]



















































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP12601D4000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114665625749, 10114665625752), (10229745385610, 10229745385613), (10345237572372, 10345237572375),
  (10461140498868, 10461140498871), (10577452497581, 10577452497584), (10694171920277, 10694171920280), (10811297137633, 10811297137636),
  (10928826538883, 10928826538886), (11046758531475, 11046758531478), (11165091540729, 11165091540732), (11283824009510, 11283824009513),
  (11402954397907, 11402954397910), (11522481182922, 11522481182925), (11642402858162, 11642402858165), (11762717933547, 11762717933550),
  (11883424935017, 11883424935020), (12004522404250, 12004522404253), (12126008898385, 12126008898388), (12247882989757, 12247882989760),
  (12370143265632, 12370143265635), (12492788327951, 12492788327954), (12615816793079, 12615816793082), (12739227291563, 12739227291566),
  (12863018467892, 12863018467895), (12987188980266, 12987188980269), (13111737500365, 13111737500368), (13236662713130, 13236662713133),
  (13361963316545, 13361963316548), (13487638021423, 13487638021426), (13613685551201, 13613685551204), (13740104641737, 13740104641740),
  (13866894041108, 13866894041111), (13994052509421, 13994052509424), (14121578818621, 14121578818624), (14249471752306, 14249471752309),
  (14377730105543, 14377730105546), (14506352684696, 14506352684699), (14635338307246, 14635338307249), (14764685801626, 14764685801629),
  (14894394007050, 14894394007053), (15024461773354, 15024461773357), (15154887960836, 15154887960839), (15285671440096, 15285671440099),
  (15416811091888, 15416811091891), (15548305806967, 15548305806970), (15680154485943, 15680154485946), (15812356039138, 15812356039141),
  (15944909386444, 15944909386447), (16077813457186, 16077813457189), (16211067189985, 16211067189988), (16344669532628, 16344669532631),
  (16478619441937, 16478619441940), (16612915883639, 16612915883642), (16747557832247, 16747557832250), (16882544270930, 16882544270933),
  (17017874191399, 17017874191402), (17153546593787, 17153546593790), (17289560486533, 17289560486536), (17425914886268, 17425914886271),
  (17562608817708, 17562608817711), (17699641313537, 17699641313540), (17837011414310, 17837011414313), (17974718168339, 17974718168342),
  (18112760631594, 18112760631597), (18251137867602, 18251137867605), (18389848947347, 18389848947350), (18528892949172, 18528892949175),
  (18668268958684, 18668268958687), (18807976068659, 18807976068662), (18948013378949, 18948013378952), (19088379996395, 19088379996398),
  (19229075034734, 19229075034737), (19370097614512, 19370097614515), (19511446863000, 19511446863003), (19653121914108, 19653121914111),
  (19795121908303, 19795121908306), (19937445992524, 19937445992527), (20080093320109, 20080093320112), (20223063050709, 20223063050712),
  (20366354350212, 20366354350215), (20509966390673, 20509966390676), (20653898350230, 20653898350233), (20798149413036, 20798149413039),
  (20942718769188, 20942718769191), (21087605614650, 21087605614653), (21232809151189, 21232809151192), (21378328586302, 21378328586305),
  (21524163133151, 21524163133154), (21670312010496, 21670312010499), (21816774442627, 21816774442630), (21963549659305, 21963549659308),
  (22110636895692, 22110636895695), (22258035392293, 22258035392296), (22405744394895, 22405744394898), (22553763154503, 22553763154506),
  (22702090927285, 22702090927288), (22850726974511, 22850726974514), (22999670562493, 22999670562496), (23148920962536, 23148920962539),
  (23298477450873, 23298477450876), (23448339308618, 23448339308621), (23598505821706, 23598505821709), (23748976280844, 23748976280847),
  (23899749981455, 23899749981458), (24050826223630, 24050826223633), (24202204312075, 24202204312078), (24353883556061, 24353883556064),
  (24505863269375, 24505863269378), (24658142770273, 24658142770276), (24810721381429, 24810721381432), (24963598429890, 24963598429893),
  (25116773247029, 25116773247032), (25270245168501, 25270245168504), (25424013534195, 25424013534198), (25578077688191, 25578077688194),
  (25732436978715, 25732436978718), (25887090758101, 25887090758104), (26042038382740, 26042038382743), (26197279213046, 26197279213049),
  (26352812613409, 26352812613412), (26508637952158, 26508637952161), (26664754601520, 26664754601523), (26821161937578, 26821161937581),
  (26977859340237, 26977859340240), (27134846193180, 27134846193183), (27292121883833, 27292121883836), (27449685803328, 27449685803331),
  (27607537346465, 27607537346468)
]

private def supportGrid310SharedP12601D4000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP12601D4000N128[i.val]!⟩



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

private def supportWords_packet2 : Array ℕ := #[974372927324094105401443682014516079227193658012561113103796216270910313185218129267846312046280916429318429288858653998324402683353614264388993911082851885379439190009797979555504684083496232907133428071586311320134290490955622029988778494418079720947421965426185727446133646827870188442639462862474939319704597017435875325398575257430126584577340399430435245211253950333121474534648758506268881206569083973743888,
  436571803193978929830988900518536355838691268989638515538208164988787688865006282979318344044835550549371266912455702027446549921387705243075494276489435364525769637444083054103058768833719347277387241583624945711142382619283797019569056066824437923384677580898721253851133922044305865576384719182034079323552741716865130403082178472215802412198333804604683203724386315752389407069136691492777778778067688976963801,
  1007967649816450464675454255167700458285579216343592500890301290264910971815892450693125504997669353248153473338450595006021605385344037592399517389797940185755035323312879557017695735823643168752531448378880114811024725151696135490541348788098740461545340852495854013355635841474752768282225510075161227152994864605950681414198524810919562681911097074653523559484252351701173923296384240161358358213379097983936694,
  765632867979904594093614339778925557693735270939855395452302613659036032899624803603043048241460884636913110093998782373327489518028952299267702306664092956636054407576973656302870770192829984535457221063514355941552358551134373672932862720218105212753971393798625730825618071403167883961215148885502131955745555349302712789428620799554909556510328370902208885048022536779115141777477665888827607583972675600611373,
  945186436263418909562797663560680803710578309365070968631841516108192639323297157597277617040682506667218665260195823841796747522777608290026640773053410023516475369604430463029385076160008660344999049145254511768835719926020717189900764688534637673248242488217483318976133465991443825457467210059736644884620227732024075037298001402050232049531872821473086463003123649750724562490158677500048956443892061114441133,
  452355359140140026952565710640146726852325888006770342070701470547129203078645839539421939039982738895113655039177702758127197537503625431172274854467448335337253253032786527012898336118390220958296480577211588755885038496240073823793017602122755991203684511658452722987692124607424297146529978906682652199104696239014557749339806491742512476983563084361555129211093498663767721120042980920416007924373067679010417,
  1029746784895229128397891627141720780575214849844163802844479448573174866882554326360046288181538798557912452155075206085002797148695449027349742898852948776972869011485493487494940189703257419924592405271327277904972542118687256905177874132725769515517007047069720719120976522578303980889954961063680206578577495469805574126680099996038490099422500355172131481349308850991522987855124808525534829649385257691514366,
  988956263317879134882847383367651328229443825361896704039680247809199037604625644893115447295444081771736680441050523547158137011821183236641038518558275727344924659768350411189991638807524689902018717658818298791315328639524567074644265730185329159563714243611118110379493382372496317294898239362593133905716793091405581882676954551524555748315080979548442646709353579719232672996008499501297118456327368141954428,
  945432609010107012321607151106631795456685814258458509083526024557833598330318834732725382169322050113853336927057442068030348342659905469772347530412568502800998669174740423505988681470089360302759465465325870172003550326044684472783116154062342217849412418455786284111523077135536363303447063732178737012631379214004495012166208486388436136655934102749464441337752584946454453237152672204056012933804051277057502,
  542590581503238726678597029064503101097838541389294320664917228561877116254591539714374566771551600715064201923494902636525727362325838357784086963386068039129974826633387620846729236400165246924494763019499266815038613144949534223848996857692613552847750785380093839715291970222152367196365688752315393572691970449573119962599372852560970938332790049094363577050837539202165101552466367196096220991585883228717326,
  936633138626216062739962654723303223136720939932163044094875064803199571905632834613775374742616495672725776059491422875170872555923040066779916044990170584760075522035140141362425650832594165147928648626319041397813297262454901763669505926932069142980808677742806450924397499889486023823070202370133578283179707213391442719884796610694898163105010179868032566981869521564939748264456404299854260712114951451867308,
  392009166830694016721986711156240543135142041396689478833111061503558745663731223937414056890697772540929811154638409790789483215998816833255495643762027089194017409086748800901512993431133296029871557853333620634239011467774280511210912906964793730210380726176459115762855612085241724692289316605644300293433573308122824069106103822895637302855628531070708696278468503795085843451823264558985069399239145674758334,
  723489134208498151508513489191861504734945695851141674018088185228770996292147480691836949985722783000482030201204236116601408319125722240811982620731972343974231803504446797445777727491303233687083869174696255672362209089887140851244943184682501910604419405343026117813210332406416670448714427124499948881250112939300484731830772260805991426024114615886392297478343897602566366077150048896313839843341693436112348,
  736873208754493330665656669671254180137308712108506089903155152026285215104911995644832010806890355592234127044390904080635241366470531169255240366295049624880880780125315939429515075217122287719250707921606593530570003815560390034123334048034967818556455217872931275909136996480705145949839239386395933524238130093191322350644235917152062024253897184578040384605359251211905256732594009942937752546350600702114991,
  1073782667221527299309463820845265221894855599018123209947847627707901071142176135513687579333641736650988256161769462195711712213891952765219920667708607173538576739582183187968007080220122627299407592505144569281050265186656099877971915680526192950172580575797102923735415977868279271169279868031946910651952077363749913022295334018488789275658151092780519768246921876681717927382286763121429475456645926950143056,
  590656493036424020908300586492723810064408754636198652256666328974393883263810297233586477803645075792269522543311735688546475071353256440319622691812169671095680134858932792021482348928415670250281973378799021372429305645323091239204285792187674691405736539476043939630567620799418217981361031611646105458461841004775097629814840945848316969698326958858680111304806696611766715819855715162238261702165463784907997,
  1034694206439207450629715133109869567208911578084207975733446129128436959643616675028322134542677492047227135657175607403730402971600854322964036970060504544389625755413181557786898643708269748565544601375969923854121291449238759053139402625050785150477937058043815834940631719197901257425771422867615855312964761835787726637791518118546525665852195768968531581708779494328818747785195893778385515366642417403210271,
  795836790589980217465535475387152283259043970225365725498686248885957662978335763641416476360741648962812493764263635304916925478654585837358397992183909639819161801812877364893453895433529777593123768673613322556074491795468338477129112765528532808677215259406545710541402775818410228529754971631275021828889606145604117695255902921045016133690353888497548107865110328811410804403536769330234435232650840848801638,
  667546272716908847546182635709963278761454278902744832964084981382867334749468102272871292289789725504795712700584385659819608580709096804888600455677783325921513150170015132951528072899279750756761322672233044654183003655416170714237012742870592369077906567463812604228267415501422732661071041354537711799640452458417838608525444772866096285433194091052642251540233093742776925470680809205092370155640835352774119,
  1172480098947054428577357900162309255065773269401667448088980269193726618258021240251427259690757334791895126825876781820598109039344348185450486516641954499448179121778033980279118289540804420952639715262758019044283843173021099485653252422305806161623393914480346423921343074314738975277981703026517881365209756639770646118011573878128322753947303737116258287225090698829003289084170506775159080179493626588477787,
  709413783090765361620726026182951728581850495385189668080274900468683828034496081994139730832183129528263934557495637152439734100428703009326829584236960462587605513403695846203877868916256401518163668171611844084540926366698624929201526541538911271016817246127231366178882055939859393323551871847809461173281417111458725532013426769196624129158201981610301290922453026182861757089583954895862862080012438123765719,
  724156985672337339994421519097272902179019001237527298606999791277624792867212575460149435598609548873459821971419848556044967725796351471190321913153924254083770926617618133960459428356213107721062882675203723106623535708337998986794010388019655202415683155067909697979420672556498188204260088879647235562256375994745542368359383166647882258856685880549749512890145354468506589892188967723282691625661006211298073,
  649357079011407678756302622894868028425273339927334579298190741584991001911679346421175075505184878332426122138669905897622219718005053474585621699094687997423064958708873775669620409583438274219598196395081749637753388325842938887476207089318846367868720472950056700285280079702298536467123965626510269537604154178952718006316564329823377855132657867030556279141718265040639285537309794197691000856317017167941141,
  730954077424873333766834289141045480677971245051649473123242082237514300473305072281309988303371695937446267650135751728763413949749824072144737748720617262691741671649545163543406256518930425339325087801563356857664564883165314309455518888115178526279446561509699703491158842955067441638573739510001128720494390519793978183956288620280449972609846622191441575272765576211618153819391497971383837654452541368500554,
  1050650603542724876479480586268617113080645378846646770286983125824085693450222835818663773535602202335955869347589276669624924128444635406101235725275415799542721353072674772065378912547455714351874984927342217602447694380250020894326311563085201105709770129852740179313450986248433276960057021072975471600897508636004923004564039509184937037583290608908234981590389971291752115625321424204768464298069019079719882,
  680629413160278546473416313050604588405325331235599376763547341176509251176850062535626716952395733168663047619874483518736254685400746580131818991619492672442823666840359494050044950706270719143069331192790352097917494781648041493653924025994139779797446950078905167644620399984175779514080166087387784296016915733559666369194084617401293981722900494643602511858051748529145546290332674645968880044705531682395746,
  552140968382311393564466115950706841765682970850812371127086985533834588507013686563917674715195569129251435686060428369045068954458378111629847273330950463397943452923913164689067501674052314599441775817316212326110442980555781718639921023606998862886043289346528500938916463388118432866586331183401937541352339534772596558325698924601662816446041943774024107524780113114322289180485443778847517045536329990562423,
  1083737478740681043891099985635055943309110698483601228280229180678103514713429714157891903086271928440118506445222786690803793566884937525134398425355531541907041143459497476810927640022601259996670912084438592555018735931001300194834541616330401189914330863265235309832728106598057991241279966603784352035311306801701133524115702194305496386643774527847793899756361258250908408153277808084067338358296326375581161,
  778221307009593226583216362383581414075064990196522302869713520945793803425472008528142401209677448087407178379767866405934385513393520201635530586027799009651876089088528209839373772898846325491502304940584779893061719554011902034308318387625699248478034447535550352396020067970896278376923743881075045833105971101184911803237737759820765634380903292559206083142235909323703191174341311276051804986419112589883805,
  826638303958806555368204265988160182744256016008842627381386763509086542166746911568183362084510872715361329989033531015951999693641643180111179415533090634822026718072919779508233809511067227339963494958752101368428361062911385546910046592510029128472133159829003009024619781594676209970175108464590970498870629854154943294392421507688583744832635445278630197495001207370238511432478455047357378442506854979885281,
  1085858145246849595798786658306345448659683466203891547089983700800350339011807841032809938004014506461703192636050089973786460967782476564973316335705870574001474731826471910996144209654496014788589676073917667254248401255574630294941261042367723088435041523243986898639576091100003830367237093127980367986097323071103035562760251458799015608890037968959427052514497293109498893742831474159047396782341455013974579,
  910408049762183518691702502395620551930310651135423583861909923073147608414716650854960147316458324023977916596313141381864158464398462054774013348461725583276149791253684239286509754788843273858075022501846162556240647142266429960992844997393939333639944262658116562816226715017911404987890712268787950473141633572990584931174820221890962638445251821717976254258140400209469469564783706566731981269764210292913038,
  1056737747669483542384106920722626328711954924927681331727889215122065533614671695915171233638899496522785712961951292080790933418405565868903859083235635380561657308729770741643866401583188886607689834758574643591217223008668491580659851395019927003409496761404160714890429523933347524656895388244902828505808192385803755431530127694844119747684826619153955349912338669521821496583913253820024616590331068914885494,
  550887298025197151659560434722299616906865128613364968720924901388529246009407041140832281620475521747689268907513906394783852310438676506514950752940254756009194476018904846793165914684844646495150730049653188626018500737845097867493705247860217861410221671657864130765053253130210312835827475274929395658527781553685534207792487428730702333986497757516524404020130553534856920891066544350787524670323239292915471,
  1021949844259272816194965404064767821157066099735940829018112632553048613138648724852029410345955406780912350316365259967027684009252674841647006031462180765419529856725550510848729780151137937975516791676796530959925050296163497818922724014555106969770552635721505787143413671418936679930505816903941381031989762014306801842903367687209365133660847849983246103423457508548274937300922245859065191507417623840151033,
  787244056579872799961683750983245872399316721203423558856320705507109155028771462467675872582028199336271363131933983879676129814615853355807316974065148939855379097890685451947575651287975166998999975303726796686861186483932113154114486903446052507759349512422415629172743376716813911040212870948994375191593176417875358688722475316420061212826258099089167238871872468392697233900882721529312996539775733545864109,
  949050774566886034100770291330260026869385128976237478497405855637587001036727380132829371496200693542279242953729358337010647290003386629495112741452728887320108538214116474467588966907406317293864504594480265459802563503394554998939359396148537997367742433383636384929198032140143910501971631512266304196705663325967950256934566532044533742208919737550636187367281071985611281336536105365693362255919954697801728,
  1102558545547858209005183326541575439431058102782289083213540362155249441630143439370397422137277642453239532668500082709337355865044967393012334622116112287500556094308009818502278806497044367368139088349898194844111320668928334669255185822958004581316087010767853629338997375903756033223102351355675334927884709137631525152957201055768918376961215410708212084254307421090867015506299824556191910475215478010305615,
  923450518479619852922631257446248420192807558021269132981121983510018928021959194515829797017026709421810844825850395255480600105423595957312418452590487990600524537790664019221689138932494961159332417742598199190052596475946457261610925509960695844727608754670241346564959247853807682408377358519710821171079850511410240967630871326560967073187060117061580660502637282408139999508632306562251799842752487707989102,
  1090085590936854578172029839538848509968561093350191714094346258826419821138244724896006217216321416664767503990258972910137886573086111819237564181969958577593771918610273317197070210916686893130963642103589575956515171556871781244901683374730288921680630017640867051426977039812027537253780776564930841562525686833998463997786242674140475946222970891119602214777148758036750737688655390228113408425577836119264765,
  774953048481971290408504828089913483531611247914348774615412207637616863740157390283324226408542614720328337492201889150912540439054353705564237640855186888172489234843264108845728033888400274100508621869776830428711895937205364478225767106216099613566307438640227184317649668933328466750161181288887696936576408382051376741303793060646759844512232568454551159719775007192028960257541955944845571144564093923381493,
  427594303291167583268980143277819185870525474992570485714540390864122307459951578538250067340792018974830639303279358451482908249391788499435858733605396772298878773574120178814812712620426682289375450285568613921484293658491284830056251370067417948971198332268823337443766066860623006745128368563478415265224516334312122865814024318863700093794246167091694033986371714559500046714536751393899529432587547776179241,
  26749475414441210251331129673433123661229460323418544866096809210735179363962069613435977874380290494797928416000961282957332382418742810273749698452683988356540705493940249164373675714427402647178167581850757714615041144238232984959]

private def model_packet2 : ClippedChartReplay 128 681 40 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1203153149/312500000000:ℚ),(961539471/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10457919119/625000000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967793548717/10000000000000:ℚ),(925476597/31250000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730436049579/10000000000000:ℚ),(155697813449/1250000000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(176613651687/2500000000000:ℚ),(19437084147/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(296376424967/312500000000:ℚ),(308805242829/2500000000000:ℚ),(290445387067/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(176613651687/2500000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(667659178671/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1027935167467/1250000000000:ℚ),(2129745963639/5000000000000:ℚ),(19437084147/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(998077149103/1250000000000:ℚ),(1058519445889/2500000000000:ℚ),(290445387067/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1027935167467/1250000000000:ℚ),(2129745963639/5000000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(176613651687/2500000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10457919119/625000000000:ℚ),(41464552363/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9730436049579/10000000000000:ℚ),(155697813449/1250000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890109881407/10000000000000:ℚ),(377361478101/1250000000000:ℚ),(11319642597/200000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3701017738579/5000000000000:ℚ),(158779305933/312500000000:ℚ),(56132748847/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216529229841/5000000000000:ℚ),(1012478701833/2500000000000:ℚ),(56132748847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1430584163899/2000000000000:ℚ),(1012478701833/2500000000000:ℚ),(60186745423/200000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1430584163899/2000000000000:ℚ),(1012478701833/2500000000000:ℚ),(60186745423/200000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2482973267013/10000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8751124410099/10000000000000:ℚ),(400525723319/1250000000000:ℚ),(329319555361/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(716819519901/1000000000000:ℚ),(1328694517001/2500000000000:ℚ),(11319642597/200000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1962496752483/2500000000000:ℚ),(377361478101/1250000000000:ℚ),(3307784841/12500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726268073/5000000000000:ℚ),(158779305933/312500000000:ℚ),(3307784841/12500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523755148263/5000000000000:ℚ),(573112410367/1250000000000:ℚ),(53754734147/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758788438621/10000000000000:ℚ),(573112410367/1250000000000:ℚ),(193424258821/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121897836971/10000000000000:ℚ),(158779305933/312500000000:ℚ),(60186745423/200000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4124447741729/5000000000000:ℚ),(1058519445889/2500000000000:ℚ),(26167096433/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206521541429/250000000000:ℚ),(1012478701833/2500000000000:ℚ),(39672779791/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8768125759269/10000000000000:ℚ),(99423041281/312500000000:ℚ),(259430093/19531250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3598177510447/5000000000000:ℚ),(132165456153/250000000000:ℚ),(26167096433/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(716819519901/1000000000000:ℚ),(1328694517001/2500000000000:ℚ),(259430093/19531250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(867353292029/1000000000000:ℚ),(377361478101/1250000000000:ℚ),(249784013021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255443712053/5000000000000:ℚ),(99423041281/312500000000:ℚ),(290445387067/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807459668659/2500000000000:ℚ),(158779305933/312500000000:ℚ),(39672779791/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486369052153/5000000000000:ℚ),(132165456153/250000000000:ℚ),(249784013021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758249477213/1000000000000:ℚ),(1012478701833/2500000000000:ℚ),(53754734147/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758788438621/10000000000000:ℚ),(573112410367/1250000000000:ℚ),(193424258821/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1962496752483/2500000000000:ℚ),(377361478101/1250000000000:ℚ),(3307784841/12500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8751124410099/10000000000000:ℚ),(400525723319/1250000000000:ℚ),(19437084147/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3009782603/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3009782603/2000000000000:ℚ),(3009782603/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(3009782603/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3009782603/2000000000000:ℚ),(3009782603/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]













































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25401D8000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228901884192, 10228901884195), (10459428575513, 10459428575516), (10691566726312, 10691566726315),
  (10925303296879, 10925303296882), (11160625543901, 11160625543904), (11397521009511, 11397521009514), (11635977510893, 11635977510896),
  (11875983130408, 11875983130411), (12117526206209, 12117526206212), (12360595323307, 12360595323310), (12605179305071, 12605179305074),
  (12851267205131, 12851267205134), (13098848299653, 13098848299656), (13347912079979, 13347912079982), (13598448245594, 13598448245597),
  (13850446697415, 13850446697418), (14103897531376, 14103897531379), (14358791032291, 14358791032294), (14615117667989, 14615117667992),
  (14872868083697, 14872868083700), (15132033096654, 15132033096657), (15392603690964, 15392603690967), (15654571012649, 15654571012652),
  (15917926364907, 15917926364910), (16182661203566, 16182661203569), (16448767132714, 16448767132717), (16716235900504, 16716235900507),
  (16985059395121, 16985059395124), (17255229640906, 17255229640909), (17526738794627, 17526738794630), (17799579141893, 17799579141896),
  (18073743093698, 18073743093701), (18349223183096, 18349223183099), (18626012061996, 18626012061999), (18904102498074, 18904102498077),
  (19183487371797, 19183487371800), (19464159673547, 19464159673550), (19746112500855, 19746112500858), (20029339055723, 20029339055726),
  (20313832642041, 20313832642044), (20599586663096, 20599586663099), (20886594619157, 20886594619160), (21174850105153, 21174850105156),
  (21464346808412, 21464346808415), (21755078506488, 21755078506491), (22047039065056, 22047039065059), (22340222435864, 22340222435867),
  (22634622654769, 22634622654772), (22930233839819, 22930233839822), (23227050189403, 23227050189406), (23525065980458, 23525065980461),
  (23824275566729, 23824275566732), (24124673377084, 24124673377087), (24426253913881, 24426253913884), (24729011751380, 24729011751383),
  (25032941534208, 25032941534211), (25338037975864, 25338037975867), (25644295857272, 25644295857275), (25951710025375, 25951710025378),
  (26260275391766, 26260275391769), (26569986931364, 26569986931367), (26880839681123, 26880839681126), (27192828738778, 27192828738781),
  (27505949261632, 27505949261635)
]

private def supportGrid310SharedP25401D8000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25401D8000N64[i.val]!⟩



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

private def supportWords_packet3 : Array ℕ := #[425999309655009110404610335089089386164451811294702412994316931676777661481960242430942943178870703554493617617068842045131199934074580024020099415961386239150668495384515526001928068092246337445066060951903288608941107241840390380257831065352024627473550213471677833723024904160829216409181761454945455625210163102897063284658455594500074646728178899678406611374978498654842460770932272513842474527486958683184879,
  436675724867900792315845097924748643684929646564031861360158599352400419661299355731852732454966952279418445301045223154495776785706450948382925043860961058259515758684647966595449533835908844394832556549526203484010075624468135439302728973165948223864346218136979895466670703327098031237367451340183720096875465451604365486762489724509573345916381746063213205198590982180579225393268686999450763349679157718351908,
  995063292849586991885605071084070512722429285828860179015166315019366051788916981525097073064460529015876574594701196446187171416123460479978348255163468669227733928999708022762884482653024304067813885577693964812955867820349418634145559394882721580252926178460661023353377642877635158821452781118221773945860017134904683070082450105846774718198402415024969144937889163134636514446633381752711066921433661026998000,
  418433847941874312650867157757106181102850806373933757457754199705815241679081682382153023027503994242520003710027569587689347660424268282676235837658319917182300723900386931974248894552120332699765266678622869549033943705681711920628301794335025552640964594908125738919914582584417753163990561638444350026639171062333428757048373603959065034077655634591345848956892464398307314082351400038473870910352681229469792,
  939554827381211428620087803088994457952168862905711971841394820606799301937216858096536720673125617460174869030486848954427158944560418471924249623752935493929738239084957963556666534293147852964223486376654425562518908714953975505000784722818324870270665541674229237340543367636470972963901095482610811255193054998680669570933037514300950193497041390013922175671370547984067144544155105047053075218550950743371457,
  819930025870049005903556474597164006706671351668342463499548657442646583459712279425859751622133187148807858986430599939735801662465247029100351929441092674093905472205782662456513121857534246362372342258800721035621019620970873863220146707185859754619805008185269222500592337786259309947103963078320079125648262775380094986605851179284737594136100101650884515768585978873987126898702440906909317303353757348134705,
  737955584782993594437981933420786051589129241404421704446630871631883038344508713795803950461168037107317184796326187117296854626944357834715285967343880066363178560661600192257956109104335611161274422044081906712175615353587211305981807151790315780869752044309703016301713332972896033366402256341446768485787638000997325662841343221616017951105262495893241048701123484526853701397414013988993868007506284931660226,
  968437839977879706014866596918317089250140633966729811775468181429474188062606465164627351362603982895535095565326660629285082972654906293630567434875833711198225772550389318860734161583755613326102878026623901831891190809044629840873163745952568290884529919035230171992746406539808517846272548977148288470163762456059282765018721307180804736955724762697672954830201602351111151238759586783099125640045205897920736,
  1018053711692230302017069494930632053440820615698141075028158964068456920838074290627791338202965243695750108872727184034201510040203620105499371628605005921675123226819498362532284954212647367402282293394716151834800702261660155653394309643870215719588190857913356075789885817921580691133136617532173011958325916113553086512783872831786271120082892030749392587674601632719417148564388721569814909917879854820863054,
  575227659485580081879546063551738965380294654004625247655798508473242640224923062922039954824385577941331516936258025783861430413073754836144777844787606047243290859562183270359504349494101566341699052370572813337221684412960183712359343489406659172216234566519020519478454054146372653337239989620529031927987740824191019134561675518910629071716900390019027597093064298594413197858147009341080928975032766774254177,
  702630845933822656226924505764296134904345016798743099217013208580562044127380312353569239546970843730089371269892780733988846568794340543608498264855179595243082495422442384376247174769151583761509179193894455542824792181612952307179735749974369372122976416404988232766404409849008370900902644305469380772468290250642871847948159371365153819223563033517302531928345877537348108525239337179958048473582600508216383,
  1144152670910603686657353391807710995611472985410428310175020898148234080715488241675399865532586213153260927126863743248495180690459126903607116602425118831515425474009488933107475111542472180480739539381660646147828645100415674076571420411653364634423886283346163512181991991539306573995771623526298953622614094801662747123752136702048907078157895049854196458159655863322855316219304385181046919335053105737948463,
  577460774586191961416383413945455704024558844182278518481288355709695831803266666714586065296880036002227377500425984488635306324704434382520703583343174926598681905714879656611719060854654206225402323827312818354355422842308710126335228193193709585744474036966080057552089522942076865543841812395006359884760204557828080978746715851335295063220420711551901208486355857215953953766959728188887008529986045257423234,
  1110286202479880144664994767718704595741385816891347538773375358722810076822879540541385732622617261602969259200541783950702331755504704374714535806453276586756857750363004726021830082448604955933917385224074393638309916133612532587206059959896476939764476381046447543641068420778514476776775970938817510097343259364639112058376243345588621110379582156940137523605944850558980865139322282618263076046654854294299110,
  1172045225295726625913097981627788181588789885798906780527732443227633672139398545393792543825528430355474590647738528647049438403499696708927942402050293257592725885377842841672063168992135027232681875137039539023995731463858465047761908970186280189201496315592205838658325693554626592306629668852857658751754469146899919034532711817017629997203235015646363915599363801577676099601667086746589606506433210123739156,
  1152292641330661401565168066752097130376092838998233524643255971886690748378936555849563054915976365693466648574424731678898136704698076894665506593449412225275260426492510329935070333695496573579660857631620135210547398110846157120917477456642728527155156748186071050148669068444547749471960837960865801109369398185684382341730488852198937099449752631947765384287745207841921791700042886380411501380010800219899146,
  792232148781719426967867763328447256328414166786535565752658879932003362960173556749409975582434570369210899705081978942293642664577708290982689255439106345320128095325156058052106241870975697942334443099059705143422008308071642504411592654640300643732212927204750485011716033340184294389850144425449355833043122582857043122355546555049528713084278800538025967677303491376124514155642460192894786234246474369590287,
  993046310850580183779874159145400007109888506518619874823209699724053346476902909289416025540594325998260084336518622156097243292437963235185146008400429948231307048288007646548065297935509559785999022254717935868407097371145022109852942248500365565221681436320493118049217618141257847788538535509813929368804513044350781709604409511988657522152818675069326422439345466281494312053362782131628860547786963822823211,
  966062896798384410447846913679971612636961551497406344435098442873022942283269787921538270728725157694102735893745590666806462415738851148984891728947114013389541542875686854767290672025146679406722689466307554465780244253961419334175545812148458991518973867355137455030504960669594297036985268677871253492149823976807071537502359275269206474517743763685570154519822014312397771135225940708917997631331158064082185,
  1041298114284153798007611613752863294870194247890262603090193726468112985360948963336167303010377076241258076893255417376031624387383312149495415158964052413125924913250955692594271346967924195773435538985791592997083850146046307258382647039432663967036717458644328094890197619722019655496283605694626783084404420713942982659582870065020756653330302464784332473381543228970373478880007697797022926541927764002542850,
  659240328704617135540911529817159435461224378486341270127316442282964035602169729122521525680482653901573216836713414603497641782837065144955305219218136138872185875697766280613950807223817843778858206756682110554216197688330507705437723145514331723724643221456960783695118759688072579795396406647033990315817814087938535153244180395833257817487630292073970084345367076798418884801078412718525058839319967437237019,
  690023533200076398616896595815255656561357826912372455550967030525674205145908070553806861722986576479907821517780466248263577864620696224041587205056409510189340368259422918465507662004743344078412705466841945038567479912879234649054067044329172022829999836441407819200165775547830951902379308293945759275525750476460569792944870753677358684162386273068051458881311914274448734508520290601253625274201031569880754,
  1006947879969179182392628622445837436950109287732890450365713256558739416762769554447593567071592375403229155073821473165224695387401582656635813187191933281853039235573170809934270584859661353062891317646495221580996761671200423791318953160396587196600253891406542182849665518957863512078261820805102900051012009336600577927592572059827528381558797136907524358154365725833489375214726002873441526952070449650442682,
  784366166381517902112087678502571232361789189183730769728403693645973900835294517994915805486685600193562861380524121406587313528994220786563536371769940717456621700222319093659215442822879250722887585829097006018186931945426075916134112795177512159673121817068496820301223975085087067680347645864234206353437497800990976354803017440696711167442340764949628895763416855787368013397726701240308980456418277109311712,
  1041234513034879425473223372804600140024716092663353679046067000101945833417387561708250933670148356224375969978265014383937262157545399346502644956640583362149434320471928121203861790238014499335866149211242285589041581751937518496965852466301191514823766060313790602703998391156936602505233423468644842854769672395712547078087218806465656730920958645903650594957389234331514508909077745042430608032392580092640864,
  573635351304431779813737183488258617428248046032704164345784530429405702085148326370069384799225250365979944068363786986912326363906877301635813845533393012327252436890917830525711402471428245392008409497745281392731757882733834657546870987069667659711601934174289880600219878860584440435997327842619839477927338936972502628676060103349267586144040881662089525447500359291113347511735212935796343464726456555230031,
  776812481684065946364976233139937427175817812923841889792940637608417574574202598273122017391281907003957038939316345449219077735313581872955360116798411525987880449614435559481986647661229536565575654972761153005370523167488936286340670660513091790507496112957573218378117592492894662394819759449113702980930402799310459925237870244071905810353022090540212940896554316866463934846780289594949149871659535575856741,
  793298115348084385514834353797881921278545980659703610882493399009353921440500658379330252130597015581667287657205419316032838144816907830538066499039243310790811275124451510176857594330648645160672095071523437688561636383361623128063742038061789651685298447970250335546897974891208074055298963909781375671817619466314829364183670932954259944778748485224682731765815355305185264788015745949541185824696550737379123,
  593949167145990217622582788534523226280607692662160628366840358953729686840035833146729244287139090428028861305605602603868782680140978581027281928291918822707482835596237586186940109503329496148158077726873893981292833599453355710637567018529066963595525540118742877727197042681383453170731117797697205960411756946396895999684543072977323281884353516897701253479248221008495609228326981307413209562500461304474149,
  874213563323802330807825130218596890242519814577397697577438672427740484824432919852411513970941729880221826720282445316843035082613925822192257779088510359017249874588576526761641133131169789416958386952849370099165617148534193607599248425587042438182334671233462307605208254455204425010565136710274911755517447770609330157728473962313019685725154207155189191204482062984091769270633177230527201282119835447779185,
  551737071552711915701540636910295622999489309912503589729874124372315669860333413508493373673047614577912504385173372447477412795271817531680100035395388289597918531426661120169377668789372207921194167541511766553620906365073036095950157905770250308826573900856549046297451175466540846598763422117354442798929667795851100313890396504091673385177159203530723576413785652588919953378207013006392396376929350379632533,
  833155941853883649566964542907108211793804511524356576540991483841384172031878512579816281586639174864751233973445508677443652472554015213929650900233345110802436694007270043762294571482429864081753600921203371548556537114092083214004750330570573221917126514076992258589700930844830111001372950505505227791778202212130025105931265727635394452240686741454894933956420986053497350286356061368162404910323639362591611,
  1072907340629265114650048037025915476858751491385663154334078588060774164535045133544873372148103724340945705530866964001654477380176594383438884058530869052515449361431398598355151741176322040339742131307559325434871600373739946804504112438376928378025485546585274854192009352386103176212842882235659644749730448572440175930722033878814403604803407195416559353550463714683480713505068601495073924251914026636580532,
  884596761436752510209084787740553707995986036010315408884766583113476502505246324398763224722605498116823416547275553858130444390571448532807106754979009798272843383670609396019817652829481294573044983518242586837254310506903571488207669081514909233418022910473046802938266608433212611309149284402884006825881364785462126679629126353517601412450043539912038167454722019311636583737650398657143174428094357809329278,
  646100746518271073478088821074291385006537268143675224502217162789925960645452949781915192782860847699628862860483879498068209020069990710096643751203578097537246660634299687134414823653488327959513054024237113147405254438475987696066177422856556303019349489877417803913801148355098197018868680526503886592691897292832869714262060683584920236296784825229031506480848725927120663994918973809324743548995627145881574,
  823716345163417611090351913173519642957715351872087473519560964395373453368035878584008553320239500462339105038948681050034894840483483021105864532684133046421342737197357220716416080644885807029757760985399236657046164250999633802650751500239492979157695099779743831272776199831484273518222270173044726598732959094502346230035427335800576005049430337699111420318776880699825895360885530932245532596630123944280795,
  863839144040617915744714566503199517701567939374306338276745637183894183464488914627575922504987973592604529015687617258213291898518216160489785567139637262564022044136063475918603855775814514974545160338304672208005797039600749662470060719822089290763156443302475127589855844035676085256465103583688565489450399425208262643260579407811651479967974135889432613769348908902039457212001902970823386367717699862893324,
  9010464224816655749476130386490855792370708120767388763752886472956497534669307418591149878956153093986]

private def model_packet3 : ClippedChartReplay 64 596 39 4 where
  core := ⟨⟨(44714367239/39063100000:ℚ),(461496993039/195315500000:ℚ),(877/1250:ℚ),(615282982513/2500000000000:ℚ),(85582401867/500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25401D8000N64 (by decide) (25401/17401:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4534026561/1250000000000:ℚ),(4529612509/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5012499133/312500000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968968060059/10000000000000:ℚ),(35565966503/1250000000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2433897019983/2500000000000:ℚ),(304511913133/2500000000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344611906197/5000000000000:ℚ),(37298698489/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9493552627139/10000000000000:ℚ),(30205207327/250000000000:ℚ),(8882932219/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344611906197/5000000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2133232887139/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344611906197/5000000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1028511485293/1250000000000:ℚ),(1058260011927/2500000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5012499133/312500000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2433897019983/2500000000000:ℚ),(304511913133/2500000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895204282119/10000000000000:ℚ),(373692676579/1250000000000:ℚ),(13809472363/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(924539606091/1250000000000:ℚ),(1266203770331/2500000000000:ℚ),(54655407283/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216976841537/5000000000000:ℚ),(2013589123489/5000000000000:ℚ),(54655407283/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579774451999/5000000000000:ℚ),(2013589123489/5000000000000:ℚ),(93314150513/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461131930051/10000000000000:ℚ),(85582401867/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579774451999/5000000000000:ℚ),(2013589123489/5000000000000:ℚ),(93314150513/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547444689713/625000000000:ℚ),(158549687079/500000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895755697027/1250000000000:ℚ),(1323771588459/2500000000000:ℚ),(13809472363/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1572356134559/2000000000000:ℚ),(373692676579/1250000000000:ℚ),(163701632073/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530478017413/2500000000000:ℚ),(1266203770331/2500000000000:ℚ),(93314150513/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126306325117/5000000000000:ℚ),(2104259639909/5000000000000:ℚ),(1564894659/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(826540868303/1000000000000:ℚ),(2013589123489/5000000000000:ℚ),(48395828647/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547444689713/625000000000:ℚ),(158549687079/500000000000:ℚ),(37298698489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1755093200389/2000000000000:ℚ),(12301533019/39062500000:ℚ),(3184837631/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028511485293/1250000000000:ℚ),(1058260011927/2500000000000:ℚ),(37298698489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(89916072791/125000000000:ℚ),(1316961526693/2500000000000:ℚ),(1564894659/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(799339713377/1000000000000:ℚ),(2104259639909/5000000000000:ℚ),(8882932219/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8523060547247/10000000000000:ℚ),(12301533019/39062500000:ℚ),(8882932219/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8682711587479/10000000000000:ℚ),(373692676579/1250000000000:ℚ),(4886821419/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(895755697027/1250000000000:ℚ),(1323771588459/2500000000000:ℚ),(3184837631/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486991533437/5000000000000:ℚ),(1316961526693/2500000000000:ℚ),(4886821419/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1806942962171/2500000000000:ℚ),(1266203770331/2500000000000:ℚ),(48395828647/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189770453919/250000000000:ℚ),(2013589123489/5000000000000:ℚ),(530878577723/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1438771341601/2500000000000:ℚ),(571137909881/1250000000000:ℚ),(192429566097/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1572356134559/2000000000000:ℚ),(373692676579/1250000000000:ℚ),(163701632073/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576331355319/2500000000000:ℚ),(1266203770331/2500000000000:ℚ),(163701632073/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704889312469/1000000000000:ℚ),(571137909881/1250000000000:ℚ),(530878577723/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14290280993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14290280993/10000000000000:ℚ),(14290280993/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(14290280993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14290280993/10000000000000:ℚ),(14290280993/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]




























































































































































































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

private def supportWords_packet4 : Array ℕ := #[1017728822963359351804092582306676878698381368196271052942388269479045207813391357363299824725447202563590284127766899046783791920594702608297455843543950494945560836837400726158683642748159248036278046869098426504806221696706011353840721679414688729229333732806827069049258001148270773926814078940575988225441307312275512228850557374777293931830021606680007519299189156430921695485364426053778881864631691647573720,
  807812229646083646195050329964765462707436014827775918826627663034482444363536302439172605974148604558205383983017525557463396809091661912030149919713748984062080078624234125556784162066135004516001689108868462616740769733479292478885920011677791014661557585547290347156966968815709670413991199432675933747777389434014859055380048363679431022833071059887635100338050333533977584281156410165873256874700056832675318,
  422733477931042517869651034605149737593548948714442209495610420950208471314333665621203861834284066692554204475279595996548578422504714468736470410829597337983440191625469419451106315191737749582299510873592599238818529978897149244058916424122654090996155946375836879649316906250544669735307938436433956350399402959440457571480022890750555142706287878092916920751962171402556260933035984982768860134167056080002024,
  1055781219090014850395116588245539459487579342986042393740967222206455343166794062933299882091283009877634724337563369582120334211839851420096567445093687463854845870753579554635661707638780333537781042269908138258529090086857062205404003830878498499515445586062593231675104369118240838039373429211023795996960097653903654366918175713524966150612142604629212754090205929567523771660330790368535569963253196382781867,
  913788240908578799748587373053467106188880272512773378613279125200394386954113223151798031787182935104212623586764901967088670289607439091696332191446948798253199043184626951327438241840088410636637039390560486421516565500158382949676459499430440108927786156242956063378351404659570062273787153407900116340087504173267691382222733788235898488361987341609654253753794491595981396747696502321556667366535665204743156,
  458718720403598731888985924542453871439892593090601885267360986270183222152766819202884997691146512208460037032763309621077403879178323847380811368055455329099808494376212499113598697107912699398119168273453134939333798641974387667544583239904822313582100094086904196008953045450489698016142876445570692201673387022717918174805115502684785787281105895486720916045878075312744660937001018486724944591148263712010464,
  739701038918914735651008348180713177568690838361217244283809959067580937303007383708149949563024255569066218119434110815335369517513137685641220815187600078834648881962197056584314692840951627864406215543272171620846032588140167942258372539674481997299707022424234988527288754609323485685523805381287829192810101527797351680363467605581840042259419955018310012086249592919204973564996546233639474825829602273093560,
  1010613410636617469728208914721212378564257010850013373933627443204327451834488296302166179216128749273095693640267583840272159392265256518709973232909105989146929836566132279180851311653050070582719629278545782922552901951749508833748530226266498308462152008061575053794016045797653323218317017792140520888945203832329829148141109355516748457030404043843171014351589858160186836631766156168041760622592711610284246,
  929517308209998617445321642082624885215378000418234630252990438644715380214416221026476261325498516447856596312417016843703502013749223431097373028985282460450790233510943181389967901837854818222039326441871022262611324107459104140888292422913434596426825382257984606210212584269581454510523799056686051729107444654086418955964622553536905272980124209241678900281386180530708547087547963652737994510919011481762383,
  1006501337989551035245313953323817391480132575213535796926405065154096108087104036028484501539993042674898251989803388505608345678772488017200476727344336624811061225579887769404562774990141905968425385245365555286294973099583391487316353881713673861424971897070157890996631926579962941597561205500953388707697701111011939675329001022086146283445929288836400040453590782440352702467856611081337300330023264125102781,
  759271669749373801908522093420697033382616471071581769806024609599948407555592318833451041808802798719466139540594312680603811981782617507907801015023796737943094257210321090815236610559479213200462731141070219581140819177099347118997340608570742703514236578252153514134398662126505942184695716565518874882811688752083573641366664042805839928961025843913775460040704390088741405731725132595369982536966279997996715,
  1107585713820198379051717849215471189268778911950025311309290536548844300591368600567296104598313360172167432287207899745854686884140066938968926866213505727720606267962375668525903183324372365219022198187633952225156297888028284813913711716949798195179202311837501533707181086777831031596403100605138645565053310590775382226603334469707024237011145473229201226689880916706748231447263461872326218880308763015391183,
  1183226098140695352878863673251467248491038744969467372332425309794707285228916810655933450611586542909624274585626741370108444353225861420796573693424050814167394583038442022907307683526011882756460980982335992167559527104511791893770375385456613865265838507072605425815397908343354508738687183404572933796752313461951438899816832687007887505748392085245686172606820862772168487430743599555336244115004121075511091,
  613639176671709360267173255736591266711055636787805153844414399655021098809323584063613037442892012363950320330587778156290208680033754654758191259654535097332056229841853557705744280879044673721208140096091028280253599022084606919522325884413181360926680528089731961807784856935095866275900868399760526474983127264821462235604445694715782986206852894639683526531777551520030234569236268542329328402585190705533114,
  794537686454234830580545149321688192057718581035813918319448270541234921058601055246865309238445909237234091558012050470277563622181545738854183786984938382715338809095729331301601839472291142280282358160854901895494212959892511835590082854056851445182801003379824710282802961341959693055424750651409816114473733258261074846270115199273213013971690284934927195941330592688468737899567913412638746111276296408522036,
  997006891080242640794160111473430523929652773609159406243316081737785129216254340411923663534034063882561640773358049289351888491462325419260504053663572402978038875360817412522846290362423771301089147501262590056134889523328086240288669442177495705927005788883051038806098477241080384205599427809069885742371568735993743799094812663622323836241996997976360106441252292930052954497461461282639928027770195683761611,
  546661338057972853994870751806268447374810516405836821197256641435610652591701844825860353633465631577681182516756577587594953266419877183052482523864707299686244898235118780108926221183224221857448905778130113441655786396656649539708754983926871413684061801630147707538587358379866999823716910333221908581969149823567708606330208034794537567527061814664951854259090383825848606349292981007822595653898856963988276,
  592246922021469555823707330698639555620152723883475014818393173018141915939182660648604992424640664765271992530776142196873813994841573694047840275153000403329017077018223536799357653988829653988935359131282107677711832603065670119698077976852805811698172281793070333509118456340008031007292390294314035839925828532360602549295495287606347663238354763862395906578545277540876642712678253558931481232831326247713775,
  983745514148925741040556261272020226459795674459796495975242290602709018380144732205255299231691972752082477561861789114781969513025368045741358452215539789085053528320447746061451855250651602104878265915111935751910248418556812034374429067203068911835955483455562771064243954804091097659741280863759016800148868954090948486636866138750622271443099888815061183489608195436870667416757263442392019115306822695473525,
  590606913000956319336684990923817188718757885658828730009541866604412079029407092005107634755100710612476020227154995452252567227751363153130135609633139923349342665130976473837246421197114186781285328903838579944747218963107974099123695741114774043601749103440230009604686933754775120116469182423815098758842934199858969098924869624098417478791864301277446594705811192076745540516087719969199894620943056571985363,
  575458241116348389345066030760693651254486300527482247744100743732325475559101979306897448781899397035578346241273461059833377954643853263280220152082883612576680738145356997928330323659500682649105291387614308487819328598045823421502544786796374396988999339549948494824839103462314275877310452183363861940957129614197557294220692268692027389165605201900527078961053311942676875848539317836535321092401328116293741,
  497795686612973115404344723730097712517759566276789981693786269900465443330546982088886179223389021555049503545017222709176286710854225094778922254226256284528430978330152251994305345840199418051165844880344253854642146205008905031070119016701391883737385035306529573483871608708834174228304815164532157906918586331806068201278319205178135729175862928450160100021042939214435772311851694523540840597623466543663188,
  984946342529074712813328282570648309028990445072987322260911027014929472438489784722531880091966338084113499781206141356355224867092482060035238254402484914897344844137778290438503898687987360350846588988436940847960115230952972098385542384739143133133375710453992933021963783481635507990531606631427046840784147467059724774448284986783851942020138421856778839088370864580541175061564957690324456923612296521269585,
  1024459336107127400240050280616414733340359674559909378766637156903167315074234773756493736758170643663884805094261664202411032732736026085940560478282260960116102384712330079651589203014275144086026853372686874931773227564180372444094774234736820690409737916124656636034443082097383812078096655017198112176023939823756564319504721073597852513509316916163973439139103861225388436385351522841871302317829659740416721,
  853185861003719796026613140100191184631482312540845272954482652656137375914199833744445109336433522873993052662268857029888340480249782872945108549091068279745000791828720368049008512845279325219156779463117471415510813850361956340522216487894585080778621978733474260976690459968732727352553459634735823490032527613353056631182902020880956523764752149471465772843294258548765355430792255811207243163591006557176189,
  562103798352969330476349200250327427603129369989756657173265786237076265017691747341109919864937572974309651783457581123604466931655931350870960565686981024965490089828180443445658065488666787106303478041481723539664759477661547950558282047092461934237000487918527750490424658326067128235718336328965198983125029162378632967843314730940346540297894997525432826984068817249071956234146703682716198307923971628852693,
  984595993562193133014235300620949543414132870492165202620232068680573412901020871235077469358585908570926539073102689531046848705655302191489577341940821419847604985719937637681433943724149271997726211602147425402788672939070129797534249244024391617868185004614844053041418182092864982412105752325137623708043636737979149407239534912792064211710355226749052042058207433638832107198620146691876622021498149340678468,
  539568841757958387418450582529643309856936492863157150200683978936227556313587198122775446662476324962346530279766322241127902298080066788124748218729406835058720129998966570376279278075232294683613188649376329248971803829281135932909047068862678595730936497393766497860057504591671427422835897313620532600289414638562942294676626724611545336482062136290371273246145563688303629863166188802455102904262596019805861,
  686361238907838265018335483080416886076712696130147212426893458720180892128996796274471138241893799482646839347613080514644508163609141023611323029443109523475456283109685576636648266447135825693671785530053842212767635640654275043445762453961841712844417445479876044262600533400452430125563006843615550304591481601055143923552789216856142820793578731433115709322768832622553957465919194222105980136999323238042449,
  460448987275865537421634535162194841211189148574785169702290764840967847391386216095257747698641261444352559722241229854092471485466522435788846754139446122427608779191017194444587554788400838428823379399982512209822005783437315362176735054825008058032546779257444506578305884837964986004291056227732542163418443219999834563578815911098483195328362621148431496723205003831572114212406758149737270476331208962474892,
  383662188891157253195380208524208170664522365659727366650762899972414306587549046809218339898067640167204722741598278073942907228877977293740771762683121271729127470010319151088366104034294717055077524432859498802082961429708750250305555703386194648137346584666480346475464386921719399601830154002980134983948658625844984005969787893183303319203664825922234108336449254661693448810107526439118620184308742243948034,
  1091744903834967284743408355386889538684771890335895517877481498373844897711301670737701553150467503292079145822848386316181947935505743304670483457125374763673673553944309127009077533927086116801696567553569587342554307338527436178600038769889069882788923296527825405894612257197666837288083528182441107848033116570040055847541143688014756331982012643217985016314145846369732578970923192929361003944252337170616032,
  422923209715402420157132161358381869220765379678827096906648242006543037366232204176050869807976765745356607485384200145792398142216682594220994762446635795811112537217338383934858556505866175223090831194717114000642850712911729843664132673117322871041315237444267818371306359099874893354348710708914441870115018245483352878758157305312020315208092556741456750986459155740857152446192055601998210138132418139101948,
  1087498233238834723924000443110042952008823922112415732220853915364687256886048342717342946921650694794231168404142777379741991370329128159194588551730460179457651409544835219354935995327542969955852281215660831701585974898848705297792968479516899979322257446151501932213309700766684701187997677989339869654426240854687230606950379082676394559898892085775262780659166671585567428730109906857613147529446538785097381,
  393430347721776456961988728398515953028735514079188640152225659350961867699610567777668862244607612980885576631013298755658504186314034047387284266860335504439397708018735068727494663577436586393532947976477953828198012944808632844246402042404623406940974771967882821840360451981426978143194477926472411720765791616899144673673698333954254737201021198993089281010566595120387358700358931119565001986210490529131552,
  130624007199409642968738644551830397688452350906767675240279994589133386913880]

private def model_packet4 : ClippedChartReplay 128 563 40 4 where
  core := ⟨⟨(30260368813/26247700000:ℚ),(307156657413/131238500000:ℚ),(877/1250:ℚ),(1219835070157/5000000000000:ℚ),(423610192123/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1067957159/312500000000:ℚ),(4267864729/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38442249307/2500000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985050703983/5000000000000:ℚ),(34170420671/1250000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(608791121307/625000000000:ℚ),(74446077099/625000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(336226557703/5000000000000:ℚ),(35789011797/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9502920987451/10000000000000:ℚ),(295448641173/2500000000000:ℚ),(34774662463/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295448641173/2500000000000:ℚ),(-109440856423/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(336226557703/5000000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2130042573841/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(336226557703/5000000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4116391487547/5000000000000:ℚ),(210344358261/500000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38442249307/2500000000000:ℚ),(1906233951/125000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(608791121307/625000000000:ℚ),(74446077099/625000000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4217491286219/5000000000000:ℚ),(1001171891969/2500000000000:ℚ),(212886512829/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1791578707401/2500000000000:ℚ),(1001171891969/2500000000000:ℚ),(1481554255663/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2439670140313/10000000000000:ℚ),(423610192123/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1791578707401/2500000000000:ℚ),(1001171891969/2500000000000:ℚ),(1481554255663/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1095892748027/1250000000000:ℚ),(98067785843/312500000000:ℚ),(313986311501/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3695404117627/5000000000000:ℚ),(252443095253/500000000000:ℚ),(212886512829/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900383921429/10000000000000:ℚ),(740128307673/2500000000000:ℚ),(26957233243/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(143281299137/200000000000:ℚ),(659450647933/1250000000000:ℚ),(26957233243/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7873666164283/10000000000000:ℚ),(740128307673/2500000000000:ℚ),(162036261197/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(306107024621/500000000000:ℚ),(252443095253/500000000000:ℚ),(1481554255663/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2064110083797/2500000000000:ℚ),(2091614902563/5000000000000:ℚ),(95841327/10000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8270016723109/10000000000000:ℚ),(1001171891969/2500000000000:ℚ),(188926181079/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1095892748027/1250000000000:ℚ),(98067785843/312500000000:ℚ),(35789011797/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4116391487547/5000000000000:ℚ),(210344358261/500000000000:ℚ),(35789011797/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3595207082571/5000000000000:ℚ),(1312313993793/2500000000000:ℚ),(95841327/10000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4391433059069/5000000000000:ℚ),(77930090877/250000000000:ℚ),(30547633823/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8535216452257/10000000000000:ℚ),(77930090877/250000000000:ℚ),(34774662463/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(143281299137/200000000000:ℚ),(659450647933/1250000000000:ℚ),(30547633823/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1395069959657/2000000000000:ℚ),(1312313993793/2500000000000:ℚ),(239024698607/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1738381371329/2000000000000:ℚ),(740128307673/2500000000000:ℚ),(239024698607/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001101683617/5000000000000:ℚ),(2091614902563/5000000000000:ℚ),(34774662463/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(289033695437/400000000000:ℚ),(252443095253/500000000000:ℚ),(188926181079/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7599244298913/10000000000000:ℚ),(1001171891969/2500000000000:ℚ),(524312393177/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2875806080123/5000000000000:ℚ),(569191412327/1250000000000:ℚ),(478620931243/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7873666164283/10000000000000:ℚ),(740128307673/2500000000000:ℚ),(162036261197/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6307404658507/10000000000000:ℚ),(252443095253/500000000000:ℚ),(162036261197/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7050400568173/10000000000000:ℚ),(569191412327/1250000000000:ℚ),(524312393177/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13569892433/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13569892433/10000000000000:ℚ),(13569892433/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(13569892433/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13569892433/10000000000000:ℚ),(13569892433/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(12257002369/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12257002369/1000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(12257002369/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(22142269413/200000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩],![⟨(2005736594593/5000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22142269413/200000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(2005736594593/5000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2005736594593/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]











































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310Goal330Tail1 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    : signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0≤(1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1 := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases here : p≤(6201/2000 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply Hlawka310.signed_cases_Tail330G1S0 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(6201/2000 : ℝ) := here
  have above : (6201/2000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25003/8000 : ℝ)
  · have below : (6201/2000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G1S1 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((7226999213/6407700000:ℚ):ℚ):ℝ) (((25723389271/10679500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(6201/2000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(25003/8000 : ℝ) := here
  have above : (25003/8000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(12601/4000 : ℝ)
  · have below : (25003/8000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G1S2 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((8006942047/7046300000:ℚ):ℚ):ℝ) (((924517999917/387546500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(25003/8000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(12601/4000 : ℝ) := here
  have above : (12601/4000 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(25401/8000 : ℝ)
  · have below : (12601/4000 : ℝ)≤p := above.le
    apply Hlawka310.signed_cases_Tail330G1S3 p K below here X ?_ failure cut hEscape
    · change OrderedChart p (((44714367239/39063100000:ℚ):ℚ):ℝ) (((461496993039/195315500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(12601/4000 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  have beyond : ¬p≤(25401/8000 : ℝ) := here
  have above : (25401/8000 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (25401/8000 : ℝ)≤p := above.le
  apply Hlawka310.signed_cases_Tail330G1S4 p K below here X ?_ failure cut hEscape
  · change OrderedChart p (((30260368813/26247700000:ℚ):ℚ):ℝ) (((307156657413/131238500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(25401/8000 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0≤(1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1) :=
  @HlawkaSchatten.MiddlePrimal.signed310Goal330Tail1

#print axioms solution
