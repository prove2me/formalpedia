-- Prove2me | solution 1 for Hlawka310.positive_310_box
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:06:08.338165+00:00
-- url     : https://prove2.me/submissions/02ed0997-7438-442d-8e6d-ea3aa0ac217f

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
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
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Theorems.hex_54.hex_e9.Thm_Hlawka310_positive_cases_Box0Diag0Min_Box0Off01Max_Box0Off02Max_Box0Off20Min_Box0Off21Min
import Theorems.hex_f7.hex_5b.Thm_Hlawka310_positive_cases_Box0Diag1Min_Box0Off12Min
import Theorems.hex_e3.hex_98.Thm_Hlawka310_positive_cases_Box0Diag2Min_Box0Diag2Max
import Theorems.hex_f0.hex_e8.Thm_Hlawka310_positive_cases_Box1Diag0Min_Box1Off01Max
import Theorems.hex_da.hex_28.Thm_Hlawka310_positive_310_box_0_diag0_max
import Theorems.hex_a1.hex_8c.Thm_Hlawka310_positive_310_box_0_off01_min
import Theorems.hex_de.hex_f5.Thm_Hlawka310_positive_310_box_0_off02_min
import Theorems.hex_b4.hex_c3.Thm_Hlawka310_positive_310_box_0_off10_min
import Theorems.hex_81.hex_29.Thm_Hlawka310_positive_310_box_0_off10_max
import Theorems.hex_e6.hex_91.Thm_Hlawka310_positive_310_box_0_diag1_max
import Theorems.hex_c9.hex_1f.Thm_Hlawka310_positive_310_box_0_off12_max
import Theorems.hex_d4.hex_35.Thm_Hlawka310_positive_310_box_0_off20_max
import Theorems.hex_89.hex_2f.Thm_Hlawka310_positive_310_box_0_off21_max
import Theorems.hex_db.hex_8a.Thm_Hlawka310_positive_310_box_1_diag0_max
import Theorems.hex_83.hex_99.Thm_Hlawka310_positive_310_box_1_off01_min
import Theorems.hex_30.hex_10.Thm_Hlawka310_positive_310_box_1_off02_min
import Theorems.hex_19.hex_f8.Thm_Hlawka310_positive_310_box_1_off02_max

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



















/-- The `p`-norm is invariant under coordinate permutation. -/
private theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)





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







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4




private theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]



end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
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





private theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

private theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

private theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

private theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

private theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

private theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

private theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)



private theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

private theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

private theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide



end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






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


private theorem tripleDeficit_transform (p K : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Matrix3) : tripleDeficit p K (transform r c s X)=tripleDeficit p K X := by
  have form (R : Matrix3) : tripleDeficit p K R=(2*K-1)*(∑ i,lpNorm p (R i))-
      K*(∑ i,lpNorm p (pair R i))+lpNorm p (total R) := by
    rw [tripleDeficit,HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    simp only [HlawkaSchatten.tripleGap,HlawkaSchatten.pairGapSum,HlawkaSchatten.pairGap,
      total_eq,pair0,pair1,pair2,Fin.sum_univ_three]
    ring
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  have hr (i : Fin 3) : lpNorm p (transform r c s X i)=lpNorm p (X (r i)) := norm_transform p c s _
  rw [form,form,ht]
  simp only [hp,hr,Equiv.sum_comp r (fun i => lpNorm p (X i)),
    Equiv.sum_comp r (fun i => lpNorm p (pair X i))]




private theorem positive_chart_conjugate {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (r : Equiv.Perm (Fin 3)) :
    PositiveOrdered p k A d (transform r r (fun _ => true) Y) (fun i j => r.symm (o (r i) j)) := by
  constructor
  · simpa only [beq_self_eq_true] using orderedChart_transform hY.1 r r (fun _ => true)
  · intro i; change r.symm (o (r i) 0) = i; rw [hY.2,r.symm_apply_apply]






private theorem positive_chart_eight_orders {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) :
    ∃ b : Fin 3 → Bool, o = fun i =>
      ![if b 0 then ![0,2,1] else ![0,1,2],
        if b 1 then ![1,2,0] else ![1,0,2],
        if b 2 then ![2,1,0] else ![2,0,1]] i := by
  rcases permutation_main_0 (o 0) (hY.1.permutation 0) (hY.2 0) with h₀ | h₀ <;>
    rcases permutation_main_1 (o 1) (hY.1.permutation 1) (hY.2 1) with h₁ | h₁ <;>
    rcases permutation_main_2 (o 2) (hY.1.permutation 2) (hY.2 2) with h₂ | h₂
  · exact ⟨![false,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,true],by funext i; fin_cases i <;> assumption⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false



private theorem averageOffDiagonal_transform (e : Equiv.Perm (Fin 3)) (X : Matrix3) :
    averageOffDiagonal (transform e e (fun _ => true) X)=averageOffDiagonal X := by
  have form (Y : Triple) : averageOffDiagonal Y=(∑ i,∑ j,if i=j then (0:ℝ) else Y i j)/6 := by
    simp only [averageOffDiagonal,Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
    ring
  rw [form,form]
  congr 1
  calc
    (∑ i,∑ j,if i=j then (0:ℝ) else transform e e (fun _ => true) X i j) =
        ∑ i,∑ j,if e i=e j then (0:ℝ) else X (e i) (e j) := by
      simp only [transform,signValue,if_true,one_mul,e.injective.eq_iff]
    _ = ∑ i,∑ j,if e i=j then (0:ℝ) else X (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (fun j => if e i=j then (0:ℝ) else X (e i) j)
    _ = _ := Equiv.sum_comp e (fun i => ∑ j,if i=j then (0:ℝ) else X i j)



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def positive310Order (cyclic : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if cyclic then ![![0,1,2],![1,2,0],![2,0,1]]
  else ![![0,1,2],![1,0,2],![2,0,1]]

private def orderBits (b : Fin 3 → Bool) : Fin 3 → Fin 3 → Fin 3 :=
  ![if b 0 then ![0,2,1] else ![0,1,2],
    if b 1 then ![1,2,0] else ![1,0,2],
    if b 2 then ![2,1,0] else ![2,0,1]]

private theorem orderBits_representative (b : Fin 3 → Bool) :
    ∃ r : Fin 6, ∃ c : Bool,
      (fun i j => (permutation3 r).symm (orderBits b (permutation3 r i) j))=positive310Order c := by
  revert b
  decide +kernel

/-- Every positive ordering is a simultaneous relabeling of one of the two checked classes. -/
private theorem positive310Order_representative {p k A d : ℝ} {Y : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} (chart : PositiveOrdered p k A d Y o) :
    ∃ (r : Equiv.Perm (Fin 3)) (c : Bool),
      PositiveOrdered p k A d (transform r r (fun _ => true) Y) (positive310Order c) := by
  obtain ⟨b,eq⟩ := positive_chart_eight_orders chart
  change o=orderBits b at eq
  obtain ⟨r,c,move⟩ := orderBits_representative b
  have checked := positive_chart_conjugate chart (permutation3 r)
  rw [eq,move] at checked
  exact ⟨permutation3 r,c,checked⟩

private theorem positive310Order_cyclic_move (i : Fin 3) :
    ∃ r : Fin 6,permutation3 r 0=i ∧
      (fun a b => (permutation3 r).symm (positive310Order true (permutation3 r a) b))=
        positive310Order true := by
  revert i
  decide +kernel

private theorem smallPairTails_conjugate_iff {ρ : ℝ} (Y : Matrix3) (r : Equiv.Perm (Fin 3)) :
    SmallPairTails ρ (transform r r (fun _ => true) Y) ↔ SmallPairTails ρ Y := by
  constructor
  · intro h i j neq
    have H := h (r.symm i) (r.symm j) (r.symm.injective.ne neq)
    simpa only [pair_transform,signValue,if_true,one_mul,Equiv.apply_symm_apply] using H
  · intro h i j neq
    simpa only [pair_transform,signValue,if_true,one_mul] using h (r i) (r j) (r.injective.ne neq)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem relative310Box_conjugate_iff {m ell u v w : ℝ} (Y : Matrix3) (r : Equiv.Perm (Fin 3)) :
    RelativeCyclicBox m ell u v w (transform r r (fun _ => true) Y) ↔ RelativeCyclicBox m ell u v w Y := by
  constructor
  · intro bounds i j
    have H := bounds (r.symm i) (r.symm j)
    simpa only [transform,signValue,if_true,one_mul,Equiv.apply_symm_apply,r.symm.injective.eq_iff,
      averageOffDiagonal_transform] using H
  · intro bounds i j
    have H := bounds (r i) (r j)
    simpa only [transform,signValue,if_true,one_mul,r.injective.eq_iff,
      averageOffDiagonal_transform] using H




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem positive310CyclicBox {p k A d ρ K m ell u v w : ℝ} {X : Matrix3}
    (chart : PositiveOrdered p k A d X (positive310Order true))
    (tails : SmallPairTails ρ X) (failure : tripleDeficit p K X<0)
    (first : ∀ Y,PositiveOrdered p k A d Y (positive310Order true) →
      SmallPairTails ρ Y → tripleDeficit p K Y<0 → ∀ j,
      if (0:Fin 3)=j then -u*averageOffDiagonal Y≤m*Y 0 j ∧ m*Y 0 j≤-ell*averageOffDiagonal Y
      else v*averageOffDiagonal Y≤m*Y 0 j ∧ m*Y 0 j≤w*averageOffDiagonal Y) :
    RelativeCyclicBox m ell u v w X := by
  intro i j
  obtain ⟨r,image,move⟩ := positive310Order_cyclic_move i
  have hChart := positive_chart_conjugate chart (permutation3 r)
  rw [move] at hChart
  have hTail := (smallPairTails_conjugate_iff X (permutation3 r)).2 tails
  have h := first _ hChart hTail (by rwa [tripleDeficit_transform]) ((permutation3 r).symm j)
  have hiff : (0:Fin 3)=(permutation3 r).symm j ↔ i=j := by
    rw [Equiv.eq_symm_apply,image]
  simpa only [transform,signValue,if_true,one_mul,Equiv.apply_symm_apply,
    averageOffDiagonal_transform,image,hiff] using h


private theorem positive310Box_of_canonical {p k A d ρ K m ell u v w : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} (chart : PositiveOrdered p k A d X o)
    (tails : SmallPairTails ρ X) (failure : tripleDeficit p K X<0)
    (canonical : ∀ c Y,PositiveOrdered p k A d Y (positive310Order c) →
      SmallPairTails ρ Y → tripleDeficit p K Y<0 → RelativeCyclicBox m ell u v w Y) :
    RelativeCyclicBox m ell u v w X := by
  obtain ⟨r,c,chart'⟩ := positive310Order_representative chart
  have tails' := (smallPairTails_conjugate_iff X r).2 tails
  exact (relative310Box_conjugate_iff X r).1 (canonical c _ chart' tails' (by rwa [tripleDeficit_transform]))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem positive310_all_box_ready (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (cut : SmallRowCutAt p K)
    (X : Matrix3) (o : Fin 3 → Fin 3 → Fin 3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X o)
    (tails : SmallPairTails (1/4) X) (failure : tripleDeficit p K X<0) :
    RelativeCyclicBox (41/50 : ℝ) (2688657/5000000 : ℝ) (522299/625000 : ℝ) (1681/2500 : ℝ) (2419/2500 : ℝ) X := by
  apply positive310Box_of_canonical chart tails failure
  intro c Y localChart short negative
  cases c
  · intro i j
    fin_cases i <;> fin_cases j
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 0 0 ∧ (41/50 : ℝ)*Y 0 0≤-(2688657/5000000 : ℝ)*averageOffDiagonal Y
      have lo := (Hlawka310.positive_cases_Box0Diag0Min_Box0Off01Max_Box0Off02Max_Box0Off20Min_Box0Off21Min).1 p K ha hb Y localChart negative cut short
      have hi := Hlawka310.positive_310_box_0_diag0_max p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 0 1 ∧ (41/50 : ℝ)*Y 0 1≤(2419/2500 : ℝ)*averageOffDiagonal Y
      have lo := Hlawka310.positive_310_box_0_off01_min p K ha hb Y localChart negative cut short
      have hi := (Hlawka310.positive_cases_Box0Diag0Min_Box0Off01Max_Box0Off02Max_Box0Off20Min_Box0Off21Min).2.1 p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 0 2 ∧ (41/50 : ℝ)*Y 0 2≤(2419/2500 : ℝ)*averageOffDiagonal Y
      have lo := Hlawka310.positive_310_box_0_off02_min p K ha hb Y localChart negative cut short
      have hi := (Hlawka310.positive_cases_Box0Diag0Min_Box0Off01Max_Box0Off02Max_Box0Off20Min_Box0Off21Min).2.2.1 p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 1 0 ∧ (41/50 : ℝ)*Y 1 0≤(2419/2500 : ℝ)*averageOffDiagonal Y
      have lo := Hlawka310.positive_310_box_0_off10_min p K ha hb Y localChart negative cut short
      have hi := Hlawka310.positive_310_box_0_off10_max p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 1 1 ∧ (41/50 : ℝ)*Y 1 1≤-(2688657/5000000 : ℝ)*averageOffDiagonal Y
      have lo := (Hlawka310.positive_cases_Box0Diag1Min_Box0Off12Min).1 p K ha hb Y localChart negative cut short
      have hi := Hlawka310.positive_310_box_0_diag1_max p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 1 2 ∧ (41/50 : ℝ)*Y 1 2≤(2419/2500 : ℝ)*averageOffDiagonal Y
      have lo := (Hlawka310.positive_cases_Box0Diag1Min_Box0Off12Min).2 p K ha hb Y localChart negative cut short
      have hi := Hlawka310.positive_310_box_0_off12_max p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 2 0 ∧ (41/50 : ℝ)*Y 2 0≤(2419/2500 : ℝ)*averageOffDiagonal Y
      have lo := (Hlawka310.positive_cases_Box0Diag0Min_Box0Off01Max_Box0Off02Max_Box0Off20Min_Box0Off21Min).2.2.2.1 p K ha hb Y localChart negative cut short
      have hi := Hlawka310.positive_310_box_0_off20_max p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 2 1 ∧ (41/50 : ℝ)*Y 2 1≤(2419/2500 : ℝ)*averageOffDiagonal Y
      have lo := (Hlawka310.positive_cases_Box0Diag0Min_Box0Off01Max_Box0Off02Max_Box0Off20Min_Box0Off21Min).2.2.2.2 p K ha hb Y localChart negative cut short
      have hi := Hlawka310.positive_310_box_0_off21_max p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal Y≤(41/50 : ℝ)*Y 2 2 ∧ (41/50 : ℝ)*Y 2 2≤-(2688657/5000000 : ℝ)*averageOffDiagonal Y
      have lo := (Hlawka310.positive_cases_Box0Diag2Min_Box0Diag2Max).1 p K ha hb Y localChart negative cut short
      have hi := (Hlawka310.positive_cases_Box0Diag2Min_Box0Diag2Max).2 p K ha hb Y localChart negative cut short
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
  · apply positive310CyclicBox localChart short negative
    intro Z cyc short' negative' j
    fin_cases j
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal Z≤(41/50 : ℝ)*Z 0 0 ∧ (41/50 : ℝ)*Z 0 0≤-(2688657/5000000 : ℝ)*averageOffDiagonal Z
      have lo := (Hlawka310.positive_cases_Box1Diag0Min_Box1Off01Max).1 p K ha hb Z cyc negative' cut short'
      have hi := Hlawka310.positive_310_box_1_diag0_max p K ha hb Z cyc negative' cut short'
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Z≤(41/50 : ℝ)*Z 0 1 ∧ (41/50 : ℝ)*Z 0 1≤(2419/2500 : ℝ)*averageOffDiagonal Z
      have lo := Hlawka310.positive_310_box_1_off01_min p K ha hb Z cyc negative' cut short'
      have hi := (Hlawka310.positive_cases_Box1Diag0Min_Box1Off01Max).2 p K ha hb Z cyc negative' cut short'
      exact ⟨by linarith only [lo],by linarith only [hi]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal Z≤(41/50 : ℝ)*Z 0 2 ∧ (41/50 : ℝ)*Z 0 2≤(2419/2500 : ℝ)*averageOffDiagonal Z
      have lo := Hlawka310.positive_310_box_1_off02_min p K ha hb Z cyc negative' cut short'
      have hi := Hlawka310.positive_310_box_1_off02_max p K ha hb Z cyc negative' cut short'
      exact ⟨by linarith only [lo],by linarith only [hi]⟩


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  ∀ p : ℝ, (31/10:ℝ)≤p → p≤16/5 → HlawkaSchatten.MiddlePrimal.SmallRowCutAt p (HlawkaSchatten.DiagonalConstruction.cyclicConstant p) →
    ∀ (X : HlawkaSchatten.DiagonalCutoff4.Matrix3) (o : Fin 3 → Fin 3 → Fin 3), HlawkaSchatten.MiddlePrimal.PositiveOrdered p (HlawkaSchatten.MiddlePrimal.frame310K p) (3*HlawkaSchatten.MiddlePrimal.frame310Q p) (877/1250) X o →
      HlawkaSchatten.MiddlePrimal.SmallPairTails (1/4) X → HlawkaSchatten.DiagonalConstruction.tripleDeficit p (HlawkaSchatten.DiagonalConstruction.cyclicConstant p) X<0 → HlawkaSchatten.MiddlePrimal.RelativeCyclicBox (41/50) (2688657/5000000) (522299/625000) (1681/2500) (2419/2500) X :=
  fun p hL hU => HlawkaSchatten.MiddlePrimal.positive310_all_box_ready p (HlawkaSchatten.DiagonalConstruction.cyclicConstant p) hL hU

#print axioms solution
