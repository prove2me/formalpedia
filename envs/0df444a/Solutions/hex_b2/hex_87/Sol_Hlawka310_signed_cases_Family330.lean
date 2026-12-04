-- Prove2me | solution 1 for Hlawka310.signed_cases_Family330
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:12:40.062565+00:00
-- url     : https://prove2.me/submissions/6e51cabf-3579-4d6d-bcdf-7f3da6299660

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
import Theorems.hex_dc.hex_00.Thm_Hlawka310_signed_cases_Tail330G0
import Theorems.hex_67.hex_d2.Thm_Hlawka310_signed_cases_Tail330G1
import Theorems.hex_12.hex_54.Thm_Hlawka310_signed_cases_Tail330G2
import Theorems.hex_8a.hex_f8.Thm_Hlawka310_signed_cases_Box330Diag0Min
import Theorems.hex_af.hex_50.Thm_Hlawka310_signed_cases_Box330Diag0Max
import Theorems.hex_f4.hex_a8.Thm_Hlawka310_signed_cases_Box330Off01Min
import Theorems.hex_da.hex_45.Thm_Hlawka310_signed_cases_Box330Off01Max_Box330Off02Max
import Theorems.hex_6d.hex_0c.Thm_Hlawka310_signed_cases_Box330Off02Min
import Theorems.hex_47.hex_6f.Thm_Hlawka310_signed_cases_Box330Off10Min
import Theorems.hex_0a.hex_eb.Thm_Hlawka310_signed_cases_Box330Off10Max
import Theorems.hex_06.hex_20.Thm_Hlawka310_signed_cases_Box330Diag1Min
import Theorems.hex_dd.hex_f9.Thm_Hlawka310_signed_cases_Box330Diag2Max_Box330Off12Min_Box330Off21Min_Box330Diag1Max
import Theorems.hex_2c.hex_9d.Thm_Hlawka310_signed_cases_Box330Off12Max
import Theorems.hex_8a.hex_24.Thm_Hlawka310_signed_cases_Box330Off20Min
import Theorems.hex_ab.hex_03.Thm_Hlawka310_signed_cases_Box330Off20Max
import Theorems.hex_84.hex_6e.Thm_Hlawka310_signed_cases_Box330Off21Max
import Theorems.hex_ef.hex_8b.Thm_Hlawka310_signed_cases_Box330Diag2Min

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



/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']








/-- The `p`-norm scales homogeneously. -/
private theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]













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




private theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring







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

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal
















/-- The average diagonal entry of a triple. -/
noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3























end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal


private theorem deficit_nonnegative_of_relative_strong_mean_box {p K m strong ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0<m) (hs : 0<averageOffDiagonal Y)
    (hDiag : ∀ i, -u*averageOffDiagonal Y≤m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y≤m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (hStrong : m*averageDiagonal Y≤ -strong*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      averageDiagonal X≤ -strong → 0≤tripleDeficit p K X) :
    0≤tripleDeficit p K Y := by
  let c := m / averageOffDiagonal Y
  have hc : 0<c := div_pos hm hs
  have hY : ClosedCyclicBox ell u v w (c • Y) := by
    intro i j
    have coord : (c • Y) i j = (m*Y i j)/averageOffDiagonal Y := by
      simp only [Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [coord]
    by_cases he : i=j
    · subst j
      simp only [if_pos rfl, dif_pos rfl]
      exact ⟨(le_div_iff₀ hs).2 (hDiag i).1,(div_le_iff₀ hs).2 (hDiag i).2⟩
    · simp only [if_neg he]
      exact ⟨(le_div_iff₀ hs).2 (hOff i j he).1,(div_le_iff₀ hs).2 (hOff i j he).2⟩
  have hMean : averageOffDiagonal (c • Y)=m := by
    have he : averageOffDiagonal (c • Y)=c*averageOffDiagonal Y := by
      simp only [averageOffDiagonal,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    dsimp only [c]
    field_simp
  have hNormalizedStrong : averageDiagonal (c • Y)≤ -strong := by
    have he : averageDiagonal (c • Y)=(m*averageDiagonal Y)/averageOffDiagonal Y := by
      simp only [averageDiagonal,Pi.smul_apply,smul_eq_mul,c]
      ring
    rw [he]
    exact (div_le_iff₀ hs).2 hStrong
  have H := box (c • Y) hY hMean hNormalizedStrong
  simp only [tripleDeficit,Pi.smul_apply,HlawkaSchatten.DiagonalFailureBundle.Failure.hlawkaDeficit_smul hp,
    abs_of_pos hc] at H
  exact nonneg_of_mul_nonneg_right H hc



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

private theorem deficit_nonnegative_of_normalized_relative_box {p K m ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0<m) (hs : 0<averageOffDiagonal Y)
    (hDiag : ∀ i, -u*averageOffDiagonal Y≤m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y≤m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  have mean : m*averageDiagonal Y≤ -ell*averageOffDiagonal Y := by
    unfold averageDiagonal
    linarith only [(hDiag 0).2, (hDiag 1).2, (hDiag 2).2]
  exact deficit_nonnegative_of_relative_strong_mean_box hp hm hs hDiag hOff mean
    (fun X hX hMean _ => box X hX hMean)

private theorem deficit_nonnegative_of_normalized_relative_box_of_ne_zero {p K m ell u v w : ℝ} {Y : Triple}
    (hp : 0<p) (hm : 0<m) (hw : v<w) (hY : Y≠0)
    (hDiag : ∀ i, -u*averageOffDiagonal Y≤m*Y i i ∧ m*Y i i≤ -ell*averageOffDiagonal Y)
    (hOff : ∀ i j, i≠j → v*averageOffDiagonal Y≤m*Y i j ∧ m*Y i j≤w*averageOffDiagonal Y)
    (box : ∀ X : Triple, ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  have h01 := hOff 0 1 (by decide)
  have hProd : 0≤(w-v)*averageOffDiagonal Y := by linarith only [h01.1,h01.2]
  have hs : 0≤averageOffDiagonal Y := nonneg_of_mul_nonneg_right hProd (sub_pos.mpr hw)
  have hpos : 0<averageOffDiagonal Y := by
    refine lt_of_le_of_ne hs fun heq => hY ?_
    have zeroMean : averageOffDiagonal Y=0 := heq.symm
    ext i j
    change Y i j=0
    by_cases hij : i=j
    · subst j
      have H := hDiag i
      simp only [zeroMean,mul_zero] at H
      exact (mul_eq_zero.mp (le_antisymm H.2 H.1)).resolve_left hm.ne'
    · have H := hOff i j hij
      simp only [zeroMean,mul_zero] at H
      exact (mul_eq_zero.mp (le_antisymm H.2 H.1)).resolve_left hm.ne'
  exact deficit_nonnegative_of_normalized_relative_box hp hm hpos hDiag hOff box



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem relative310Box_rescale {m ell u v w : ℝ} {Y : Matrix3} (hm : 0<m)
    (bounds : RelativeCyclicBox m (m*ell) (m*u) (m*v) (m*w) Y) :
    RelativeCyclicBox 1 ell u v w Y := by
  intro i j
  have h := bounds i j
  by_cases hij : i=j
  · simp only [if_pos hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩
  · simp only [if_neg hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩

private theorem relative310Box.sound {p K m ell u v w : ℝ} {Y : Matrix3} (hp : 0<p) (hm : 0<m) (hw : v<w)
    (hY : Y≠0) (bound : RelativeCyclicBox m ell u v w Y)
    (finish : ∀ X : Triple,ClosedCyclicBox ell u v w X → averageOffDiagonal X=m →
      0≤tripleDeficit p K X) : 0≤tripleDeficit p K Y := by
  refine deficit_nonnegative_of_normalized_relative_box_of_ne_zero hp hm hw hY ?_ ?_ finish
  · intro i
    simpa only [if_true] using bound i i
  · intro i j neq
    simpa only [if_neg neq] using bound i j


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem relative310Box_in_contact_units {Y : Matrix3}
    (box : RelativeCyclicBox (41/50) (2688657/5000000) (522299/625000)
      (1681/2500) (2419/2500) Y) :
    RelativeCyclicBox 1 (65577/100000) (12739/12500) (41/50) (59/50) Y := by
  apply relative310Box_rescale (m:=41/50) (by norm_num)
  have ell : (41/50:ℝ)*(65577/100000)=2688657/5000000 := by norm_num
  have u : (41/50:ℝ)*(12739/12500)=522299/625000 := by norm_num
  have v : (41/50:ℝ)*(41/50)=1681/2500 := by norm_num
  have w : (41/50:ℝ)*(59/50)=2419/2500 := by norm_num
  rwa [ell,u,v,w]



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option linter.unusedSectionVars false



private theorem exclude_signed310_330 (p : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (ordered : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 330).1 (representativePattern 330).2)
    (failure : tripleDeficit p (cyclicConstant p) X<0) (cut : SmallRowCutAt p (cyclicConstant p))
    (contact : ∀ Y : Triple,ClosedCyclicBox (65577/100000) (12739/12500) (41/50) (59/50) Y →
      averageOffDiagonal Y=1 → 0≤tripleDeficit p (cyclicConstant p) Y) : False := by
  have h : representativePattern 330 = (![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]]) := by decide +kernel
  have chart := ordered
  rw [h] at chart
  have short : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
      (1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0) := by
    intro i
    fin_cases i
    · exact Hlawka310.signed_cases_Tail330G0 p (cyclicConstant p) ha hb X chart failure cut
    · exact Hlawka310.signed_cases_Tail330G1 p (cyclicConstant p) ha hb X chart failure cut
    · exact Hlawka310.signed_cases_Tail330G2 p (cyclicConstant p) ha hb X chart failure cut
  have bdiag0_min := Hlawka310.signed_cases_Box330Diag0Min p (cyclicConstant p) ha hb X chart failure cut short
  have bdiag0_max := Hlawka310.signed_cases_Box330Diag0Max p (cyclicConstant p) ha hb X chart failure cut short
  have boff01_min := Hlawka310.signed_cases_Box330Off01Min p (cyclicConstant p) ha hb X chart failure cut short
  have boff01_max := (Hlawka310.signed_cases_Box330Off01Max_Box330Off02Max).1 p (cyclicConstant p) ha hb X chart failure cut short
  have boff02_min := Hlawka310.signed_cases_Box330Off02Min p (cyclicConstant p) ha hb X chart failure cut short
  have boff02_max := (Hlawka310.signed_cases_Box330Off01Max_Box330Off02Max).2 p (cyclicConstant p) ha hb X chart failure cut short
  have boff10_min := Hlawka310.signed_cases_Box330Off10Min p (cyclicConstant p) ha hb X chart failure cut short
  have boff10_max := Hlawka310.signed_cases_Box330Off10Max p (cyclicConstant p) ha hb X chart failure cut short
  have bdiag1_min := Hlawka310.signed_cases_Box330Diag1Min p (cyclicConstant p) ha hb X chart failure cut short
  have bdiag1_max := (Hlawka310.signed_cases_Box330Diag2Max_Box330Off12Min_Box330Off21Min_Box330Diag1Max).2.2.2 p (cyclicConstant p) ha hb X chart failure cut short
  have boff12_min := (Hlawka310.signed_cases_Box330Diag2Max_Box330Off12Min_Box330Off21Min_Box330Diag1Max).2.1 p (cyclicConstant p) ha hb X chart failure cut short
  have boff12_max := Hlawka310.signed_cases_Box330Off12Max p (cyclicConstant p) ha hb X chart failure cut short
  have boff20_min := Hlawka310.signed_cases_Box330Off20Min p (cyclicConstant p) ha hb X chart failure cut short
  have boff20_max := Hlawka310.signed_cases_Box330Off20Max p (cyclicConstant p) ha hb X chart failure cut short
  have boff21_min := (Hlawka310.signed_cases_Box330Diag2Max_Box330Off12Min_Box330Off21Min_Box330Diag1Max).2.2.1 p (cyclicConstant p) ha hb X chart failure cut short
  have boff21_max := Hlawka310.signed_cases_Box330Off21Max p (cyclicConstant p) ha hb X chart failure cut short
  have bdiag2_min := Hlawka310.signed_cases_Box330Diag2Min p (cyclicConstant p) ha hb X chart failure cut short
  have bdiag2_max := (Hlawka310.signed_cases_Box330Diag2Max_Box330Off12Min_Box330Off21Min_Box330Diag1Max).1 p (cyclicConstant p) ha hb X chart failure cut short
  have avg : 0≤averageOffDiagonal X := by linarith only [bdiag0_min,bdiag0_max]
  have box : RelativeCyclicBox (41/50) (2688657/5000000 : ℝ) (522299/625000 : ℝ) (1681/2500 : ℝ) (2419/2500 : ℝ) X := by
    intro i j
    fin_cases i <;> fin_cases j
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 0 0 ∧ (41/50:ℝ)*X 0 0≤-(2688657/5000000 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [bdiag0_min,avg],by linarith only [bdiag0_max,avg]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 0 1 ∧ (41/50:ℝ)*X 0 1≤(2419/2500 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [boff01_min,avg],by linarith only [boff01_max,avg]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 0 2 ∧ (41/50:ℝ)*X 0 2≤(2419/2500 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [boff02_min,avg],by linarith only [boff02_max,avg]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 1 0 ∧ (41/50:ℝ)*X 1 0≤(2419/2500 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [boff10_min,avg],by linarith only [boff10_max,avg]⟩
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 1 1 ∧ (41/50:ℝ)*X 1 1≤-(2688657/5000000 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [bdiag1_min,avg],by linarith only [bdiag1_max,avg]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 1 2 ∧ (41/50:ℝ)*X 1 2≤(2419/2500 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [boff12_min,avg],by linarith only [boff12_max,avg]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 2 0 ∧ (41/50:ℝ)*X 2 0≤(2419/2500 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [boff20_min,avg],by linarith only [boff20_max,avg]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 2 1 ∧ (41/50:ℝ)*X 2 1≤(2419/2500 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [boff21_min,avg],by linarith only [boff21_max,avg]⟩
    · rw [if_pos (by decide +kernel)]
      change -(522299/625000 : ℝ)*averageOffDiagonal X≤(41/50:ℝ)*X 2 2 ∧ (41/50:ℝ)*X 2 2≤-(2688657/5000000 : ℝ)*averageOffDiagonal X
      exact ⟨by linarith only [bdiag2_min,avg],by linarith only [bdiag2_max,avg]⟩
  have hp : 0<p := by linarith only [ha]
  have nonzero : X≠0 := by
    intro eq
    have sum := chart.raw.sum
    simp [eq,lpNorm_zero hp] at sum
  have good := relative310Box.sound hp (by norm_num) (by norm_num) nonzero
    (relative310Box_in_contact_units box) contact
  exact not_lt_of_ge good failure


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (ordered : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 330).1 (representativePattern 330).2)
    (failure : tripleDeficit p (cyclicConstant p) X<0) (cut : SmallRowCutAt p (cyclicConstant p))
    (contact : ∀ Y : Triple,ClosedCyclicBox (65577/100000) (12739/12500) (41/50) (59/50) Y →
      averageOffDiagonal Y=1 → 0≤tripleDeficit p (cyclicConstant p) Y),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_signed310_330

#print axioms solution
