-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Diag0MaxS2_Box323Diag0MaxS3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T23:03:33.714175+00:00
-- url     : https://prove2.me/submissions/1973a2c7-513a-49a4-9513-a6df948d496b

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

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩

private theorem supportGridValid310SharedP127D40N64 : supportGrid310SharedP127D40N64.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[995770637674563633857099907364263805093474501795415879603403630240459332777385707290872260602444422118013747748972934685181671775959664869584831830052666743513948794540010688039245502366996314665037944974802351192681734492338636033309108046909424010406662370305536615159823841295590467228023111742750313603507264689570412381821532849686522570110826367505351141327986571767372204031615724287396546602827476561555241,
  975394714346087204351892484123223114238797830305162666557695262073909209475411475876057924671498052583688977565220879363927307311261187117084022659431425491167606519868827713565917327208988434069468975127314253583528894675522585543782336616179428700150147538264680323678630703816413806252083193945788546644042929242494934829250828801086616774790950604623127432032926785563792369265006179485423453473559726113271609,
  857494668566874723888601539679745635213898767878631188964167423122610072444434447993465718542855820956611227651395204844878793601762406090287546431101690216297624945008218338770505960486710688701552443716508514556010740009851831265357189194528466205572580766457881571385425234477164938545665726594589989774633735814233423142075589504849290593759422757995575679224804612365347172379131068013706822638253316130792967,
  437057031248595084897747690968064840723418516561513351683843761527220597450881506761660036802185054652434847147817659923791640912499771084626792797185429148537668292887629932060029503521778485435547549900574488448528424092552827966901957206462601027243783792367061218851139571118573656409223433868401460798046793344437155441206317724004270084956808103443959869104869308164203404167766927401349637142034825520334287,
  963501237040411700902426499007397061488372691017172892020379505104470238293733597335068460845767337494967660592265033246533906083515339239685266706120647767366599437107511472193778884992520122245719779912610105088586683877574767862562211523734163507250227931068959803177563845958255987588231761671628295128775518802424446539670677755672441390082200687050004360595591210037832454936080550150933851913990625193985917,
  972747741483036372395260378467073916515745655797779586752343980062987854762437374369837649800973467682124541463292167138301813971651210300358224112997347342818940640318578314877836247091525454294047171168885883065046946321375532851914526015524366010931066435369282709468733801110412778230319190240580091203871011715984966630085700926433234521316423583746638936183980006833376506555490575621654181976939603339740174,
  873817277796316983921296622785777985935735542561412067658351880443817252623272106612074815215142116393360950579942802394258975094370615916000968498359053368783656681133215518829830912079311086205162151827304607379173462107442460632981036707649938198086577289772498438869449265328244423046268154522269227581503330690542893115915274160826432722162551887052212417956466281787072738143624283141450799203639048420110206,
  966485465453426743209661899124030911941682814661073074141710279030976761395735643186926252925650003021463370634802493040387803154458582239521184052011803041911054367427560133960086209840411672715198074781009649486673927213371067288265321540769238192138658604551863281120479757749775479191624419458098190931238047090096154831955773791689973274304805113303749058393679335568628021454439243626963440846723669629209592,
  867753179018457093068554156700663306815487855010595821611304635619620857600883299894180701939708191310215293565667108192271915673406420477760647563769155280363652451548908910658203071305012251882446588397019677809618354373342939491122198868626341651707528996356716834913296359183426635037811070396033283119465684619612418588638009563966011757726768277135456925870494475566982673642868431840235843673784001223051449,
  1011692931841081369639152376888717514839665382432513177201218782753070957863297631623216272815176825349914399365247589419625587942115289610863771895850697745286478829349671176898751612487048677003274993187147185155680748201739978802968886025365463097731298353350731221346794813231461292415827367600403112358770007403514416891732770571102685820633946041101567201015730765887773369308540441298605369440671885154663290,
  22690299830344115046403378]

private def model_packet0 : ClippedChartReplay 64 161 17 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9965449653509/10000000000000:ℚ),(35576396509/1250000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1988932811019/2000000000000:ℚ),(11931621047/312500000000:ℚ),(63366479/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1000906906757/1000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(1990058901697/2000000000000:ℚ),(35545842311/1250000000000:ℚ),(11614358387/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(996231546363/1000000000000:ℚ),(2972924841/78125000000:ℚ),(-203298379/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9890106448149/10000000000000:ℚ),(2972924841/78125000000:ℚ),(23663075069/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 161 17 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356658019389167124801748535861866425882576999477704950872623331108370390869764761680699080475453878126204131166164388640007563736585501092320370370779256860386415256781331204583781702577172231424231783510562001802836778987742256078687239877771520 (-52433825897141701741359/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357841044965444435114943585411157336177579715551482830995000625750686348581097802740721290120888760112504682097985622243468632635401621776761664170943644030783798960620136593447708288146885893345959504903913667246989615137660817677341701079122176 (-52452307021053406491291/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357818175759693534735542227031175191089627894794307071654372837132007404426271252261351273099635279095779546274063607992638589832385988526591827452733943457456969910017569447252748089470974348917359811352296273288759799646137468607091543753703681 (-104903900144536685750427/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357355660399206697127463833738326763130352747127128505296769713567238677436463672253123872490229504102076338390703582518325461580159800518734001344021963300806402400413586559188730035971455682946432501001335408446263860517854281540252255941640449 (-104889447631637728864863/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357901005001477221786523857737245469422097383083512402639743683092181519529435134845285473261595444123627877775073890657127348615071938814754885040749103507211532178667455449126160549961422870952192890954757852734616636528935577960307195067580673 (-52453242196548953125227/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351534952644067276024838745021830701145022171510111103980659257653219792066767840675302382828054955011258013608400328589667996737831673630148404372460235169441484677089497459865458094314425499185910505262483446414320864130857403663684595773423873 (-104707598913566767076373/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357886679189218722894958619033620356923344021706938844178611940164827622972269308815179122500732040689355869894847768635796045928028186595970605831094976300251898239023974112938162638621563450110010066973552624596115444549806216539576194426798211 (-104906038139161171834077/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357869644496097958871266429754846394412185911009077616510692988749396617295651598540928352091361929419316123563529530865881041194238441713012155959503165616809743877549365298002160463727006555949601810690908571800230472467088769256298513504350336 (-20981100979127051277297/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351805814683472142834940152422144836640530856545108063552077765849054604373506474472891007608736373149026218882327266152996291684066252967742402116719416414962435081487313306756006192348873857718009760266286421915551460920134829262874537385861251 (-10471605984304926794007/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357745296445697030712317118374720811229029658555445533351666658145938185794113247525256865506231778662754593375922677902206085425873810437924686360803715607511472454816840163433889140076336770034299066473098832923502566641494855308911193779531907 (-104901623419254749406153/27125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3340397206645853679941353720377695217653117453936485437863064386756714361799490284702437739570703263401005030080376283203905517215608220433616078995209837703125489159533829852026985524679805695273438999195027930157074027135207625604672698550927616 (-104611137227715819574323/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355590746375935079621499960442501357154164935278587883378448370747337370891340581403885655119755109966913635309015141846531532197451939482895669892184303766315423002572162789891911157138111391450635032702596941626228880770619661309646783425888512 (-104834308753567434750753/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356872541915999944961370338687679349398288401650421923870627556611134835960164944920486157521655623788031282128238263595458830454911179017976414964703176428562395235302480484845538111751496044652675457831547646963595288559038184064110966046277898 (-2621858854136276097909/678125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356748167818667885237604461491406427217086963963167937779770800256232074679984352119688747942081337103949110306387761386236475983268590610222059738732460245544927388276916557887245109228544071065329900283458703042696541820685839223762114355634306 (-104870467032845343651243/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357776761138802452755558776058800920035619110525022905565548085346121587605633406518206310053765841842636111741712541553520308864092685331942715860209619380301480868186151453317225851605734453005857153381629449239080427706205012114679188121669762 (-104902605010044533420829/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357296455724183877351661279813786503985225652144654179145631888290744457546745960534631867823584370353200818395237650913375904838691759498885291028365287016206398124243969031811007594789719745329396856275754163657708346755170602984788921190183042 (-2622189975701884831179/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357830938756069076672390483674028413101254024917338004765674062006311512084303983975964448674345217143781222730337119460935596709735135472595605170512452727250240973779606932080253735264919574065405307971918513808725385219129359644952029792411778 (-52452148745820511254267/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351403754250714336789672171239332173258414319674381957960285002163057990370688472985391666120998069477941102100190269827309985798243685587059397124427656956393978112706987753678203946461432633920750869365950157470401432519105795855663375791739010 (-10470350062034604178923/2712500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357892774171161623681796869277650094599473427853757386398176642316715792228464857073542052913409514393985674277562099283330727034108570072444821503969547352264869268253963651785577543384802354016685532170890633756490581199248881831026206558548237 (-104906229097565186683317/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357661034622687783171825440313727751103706669621558114986164207656398201631586366153821360476308940794164244278005242287446700519253727308713111952806717573869784457142889035295394457094027426039156526084040456101628791098776646636294020937367821 (-52449493010889095953959/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356428259407478015235414697483793045989752467207267039413880892312013651012028814908999666941838445949642413697154343319871781583759972468681689384429094230400073445976596070395126059709386781550923962939144329579743058068337431802801281919435023 (-13107559267427858808213/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357819608340919746808932545148064707614194570986546960071968669071403361102558222731706746872226093156059867690820646167680179019543859397592839775310763241142549909029353228262928849010028958155295113386730142933388883350799745255233722337542416 (-104903942840780192894661/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3352507076216973596875954175665736481151042587477368609951699486363119999698802730308206929404931957921914033934193495632840147937742487730039663184078566840051226558817020020973735903414094430249840229261215459588405184912196802926178055255048464 (-104737970749828968461121/27125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3342876457762178797487646673428739063343758517704186655561084575683234222234419365270065013357161505551632616897979408952346671181304771956235311850703847845891982640456784556213699817310000567009146867087483149184709704713561800974284187763032330 (-20921950687412083840089/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356217435544900230014626147921800686805991397771713116957847795359573733264561939932494581012844210002173721875769849024470316332533013162128319877226305881693270663993440588121744799694743696802331922596734946445697715978972805383866993709760778 (-104853887977465472651451/27125000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤161) (j : Fin n) :
    Fin 161 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough161 : ∀ j : Fin 33,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h161 : j.val<161
  · let offset : Fin 33 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough161 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3356658019389167124801748535861866425882576999477704950872623331108370390869764761680699080475453878126204131166164388640007563736585501092320370370779256860386415256781331204583781702577172231424231783510562001802836778987742256078687239877771520 (-52433825897141701741359/13562500000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3357841044965444435114943585411157336177579715551482830995000625750686348581097802740721290120888760112504682097985622243468632635401621776761664170943644030783798960620136593447708288146885893345959504903913667246989615137660817677341701079122176 (-52452307021053406491291/13562500000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357818175759693534735542227031175191089627894794307071654372837132007404426271252261351273099635279095779546274063607992638589832385988526591827452733943457456969910017569447252748089470974348917359811352296273288759799646137468607091543753703681 (-104903900144536685750427/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357355660399206697127463833738326763130352747127128505296769713567238677436463672253123872490229504102076338390703582518325461580159800518734001344021963300806402400413586559188730035971455682946432501001335408446263860517854281540252255941640449 (-104889447631637728864863/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357901005001477221786523857737245469422097383083512402639743683092181519529435134845285473261595444123627877775073890657127348615071938814754885040749103507211532178667455449126160549961422870952192890954757852734616636528935577960307195067580673 (-52453242196548953125227/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351534952644067276024838745021830701145022171510111103980659257653219792066767840675302382828054955011258013608400328589667996737831673630148404372460235169441484677089497459865458094314425499185910505262483446414320864130857403663684595773423873 (-104707598913566767076373/27125000000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 161 17 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357886679189218722894958619033620356923344021706938844178611940164827622972269308815179122500732040689355869894847768635796045928028186595970605831094976300251898239023974112938162638621563450110010066973552624596115444549806216539576194426798211 (-104906038139161171834077/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357869644496097958871266429754846394412185911009077616510692988749396617295651598540928352091361929419316123563529530865881041194238441713012155959503165616809743877549365298002160463727006555949601810690908571800230472467088769256298513504350336 (-20981100979127051277297/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351805814683472142834940152422144836640530856545108063552077765849054604373506474472891007608736373149026218882327266152996291684066252967742402116719416414962435081487313306756006192348873857718009760266286421915551460920134829262874537385861251 (-10471605984304926794007/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357745296445697030712317118374720811229029658555445533351666658145938185794113247525256865506231778662754593375922677902206085425873810437924686360803715607511472454816840163433889140076336770034299066473098832923502566641494855308911193779531907 (-104901623419254749406153/27125000000000000000000:ℚ) true))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 161 17 4 :=
  .split 0 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 false packedTree1_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 161 17 4 :=
  .split 1 false packedTree0_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3340397206645853679941353720377695217653117453936485437863064386756714361799490284702437739570703263401005030080376283203905517215608220433616078995209837703125489159533829852026985524679805695273438999195027930157074027135207625604672698550927616 (-104611137227715819574323/27125000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3355590746375935079621499960442501357154164935278587883378448370747337370891340581403885655119755109966913635309015141846531532197451939482895669892184303766315423002572162789891911157138111391450635032702596941626228880770619661309646783425888512 (-104834308753567434750753/27125000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 161 17 4 :=
  .split 1 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3356872541915999944961370338687679349398288401650421923870627556611134835960164944920486157521655623788031282128238263595458830454911179017976414964703176428562395235302480484845538111751496044652675457831547646963595288559038184064110966046277898 (-2621858854136276097909/678125000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3356748167818667885237604461491406427217086963963167937779770800256232074679984352119688747942081337103949110306387761386236475983268590610222059738732460245544927388276916557887245109228544071065329900283458703042696541820685839223762114355634306 (-104870467032845343651243/27125000000000000000000:ℚ) true)

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357776761138802452755558776058800920035619110525022905565548085346121587605633406518206310053765841842636111741712541553520308864092685331942715860209619380301480868186151453317225851605734453005857153381629449239080427706205012114679188121669762 (-104902605010044533420829/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357296455724183877351661279813786503985225652144654179145631888290744457546745960534631867823584370353200818395237650913375904838691759498885291028365287016206398124243969031811007594789719745329396856275754163657708346755170602984788921190183042 (-2622189975701884831179/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357830938756069076672390483674028413101254024917338004765674062006311512084303983975964448674345217143781222730337119460935596709735135472595605170512452727250240973779606932080253735264919574065405307971918513808725385219129359644952029792411778 (-52452148745820511254267/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351403754250714336789672171239332173258414319674381957960285002163057990370688472985391666120998069477941102100190269827309985798243685587059397124427656956393978112706987753678203946461432633920750869365950157470401432519105795855663375791739010 (-10470350062034604178923/2712500000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 161 17 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357892774171161623681796869277650094599473427853757386398176642316715792228464857073542052913409514393985674277562099283330727034108570072444821503969547352264869268253963651785577543384802354016685532170890633756490581199248881831026206558548237 (-104906229097565186683317/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357661034622687783171825440313727751103706669621558114986164207656398201631586366153821360476308940794164244278005242287446700519253727308713111952806717573869784457142889035295394457094027426039156526084040456101628791098776646636294020937367821 (-52449493010889095953959/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356428259407478015235414697483793045989752467207267039413880892312013651012028814908999666941838445949642413697154343319871781583759972468681689384429094230400073445976596070395126059709386781550923962939144329579743058068337431802801281919435023 (-13107559267427858808213/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357819608340919746808932545148064707614194570986546960071968669071403361102558222731706746872226093156059867690820646167680179019543859397592839775310763241142549909029353228262928849010028958155295113386730142933388883350799745255233722337542416 (-104903942840780192894661/27125000000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3352507076216973596875954175665736481151042587477368609951699486363119999698802730308206929404931957921914033934193495632840147937742487730039663184078566840051226558817020020973735903414094430249840229261215459588405184912196802926178055255048464 (-104737970749828968461121/27125000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 161 17 4 :=
  .split 0 false packedTree13_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 false packedTree12_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 161 17 4 :=
  .split 1 false packedTree11_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3342876457762178797487646673428739063343758517704186655561084575683234222234419365270065013357161505551632616897979408952346671181304771956235311850703847845891982640456784556213699817310000567009146867087483149184709704713561800974284187763032330 (-20921950687412083840089/5425000000000000000000:ℚ) true)

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 161 17 4 :=
  .split 2 true packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 161 17 4 :=
  .leaf (decodeClippedLeaf 16 3356217435544900230014626147921800686805991397771713116957847795359573733264561939932494581012844210002173721875769849024470316332533013162128319877226305881693270663993440588121744799694743696802331922596734946445697715978972805383866993709760778 (-104853887977465472651451/27125000000000000000000:ℚ) true)

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 161 17 4 :=
  .split 1 true packedTree21_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 161 17 4 :=
  .split 0 true packedTree10_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree23OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree24_packet0 from rfl]
  exact packedTree24OK_packet0

private theorem numeric310Signed323BoxG1S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG1S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Signed323BoxG1S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[977454653164247086444138204963613659698440206685823372868208958333986305377562342518061954021339982989027174570895909542569683877574921859542523606031858357104855642177511490505402094870856392701695937144280430003149241921355564673746160860917206028896684889360920876828362719638131702268189026052470204555537132649416679643725707305100785327890890357421541834953906993114076765662643160704602054799771660847371199,
  966396854025875196429996510661085442970762090932082780178971015942415973650710992929814607850211819456074706631257697074027238535754225130079761505231023629508648518217008918614252128727717090330298577136874995525633828283883940255736568253586530063754713693352178814826240326058313221739265505816958101165379430049999713562804114286125650095718178405019264169459334065773215771419907668832179738146489648050478070,
  430252068812517309851021071695627881595567033950699473236699900110934702946957789730895012637506124170965848235419395702224808047164141547058673531371513151401558899752519926266834683458575872431832108761634328458253324045248130760360548695111242483353814410037954712224787520743505202369405359615578629684626843383618403859824975210864762066669855127896843437026268983547601188815652201601351171940924255197937611,
  970659705189489906734409336791338740803174613096465906180814670450194712327624349923468647351402947831964839439210976376276240507893647679288640154777518621739985742086592310967977798158931021768213141162247164223753393564358469659823930821868682723633587265468806278029984131044873628107749512788562214763076686711764556855197352209838934372195009747471187250047063376513841072515226590958706787927298053196506672,
  972814118639389273910979171657615036658589849586679948460497806221014123380174626088452314167476778215999457990762305836560138421100816617829065987851971874001387164105013472748640421337270342833438998865812890442573055284446251289535803700489597874755089724048062118274460670539783726757178665207246072773668708481873864234529858828271293672808612947840179921253740352026040742328331840402519082256232424672916678,
  431514912282745583005218724780938504893633009289963690349560627914276597203623778538585857864742647676508551863887320273764832483510340399267365374060780349942400164995908188698792039336898291185194303308941200536110307014379172415117218044792349227158001115126177471196502647559832611105197049629771648296031275204360413166424369406753624398857747384989253211647319649658789969447875044425611416327017163336247549,
  956562119555047734018163423804923089127715898401212347314297849895243576164331678973054469268456373879505762187593485553020403632369111888716637840749863292209258858991126015749027098766076762011362538047485356555004147654180485191702105087042628814953272813587282216178973374612805815259624325386899486376889709609731396472411039745267799258749353674516396265847399607038488468563769870958684100242954568208838425,
  971473863798758720796056257350390736923083026096517555954921500671386463778481393871382621929888452570125870722753268857880742190515011813102685869408638217218172766026496282457872113355160502227695457534422453673823560530961348291889901333723905614943433147912266402744256093003216632240486464606549488326425458524208422614055251970849097040403867107955983493017405756415964912552404866361062436588156570138391595,
  947781785125444730487784621225058616281321903451194911882285500884980221323716144998570669736050675446506702798328925605275080525688760925819648743170716970664685345275090399353279197475946154682765868673602333372428418070579327391727594440803027682819891844889515037802691245304703194107897522900217570543658244212594774974106290521950683886304102341941289208091781747540716501381068695957663761084582045954751612,
  965710731335257074621306568768694939695792419388147066526652646240299636381594035772891280056101584738618847735132844261449185568458219007161009146898775452302444807637561835056826524455010169006657047056714424302405147287755888603125149922469272068483021648777838959862212545010770261193312125313641710660782841413338310187118461937766787836701755163728100418141392179125889449983358679824111312756144063668204934,
  957659427638585463020398016838850081255623204168677333518264562202779296192324467823770060092876874432461888081120774553482986639869550967910717779739480241899897489857983686175333415128697435193960511873113197485942854593740570856792035403811214096849947109018962162228401643250288809965275737881126889824590499997025160011074707352039413277814688493310151510293699403824258053286263408926694011437589675551640791,
  980171769378450395786890513096950266135899478789727166735765130470665323736471347219069318461168843330603024729977574250857696975565028886247088760121394474063020176077164063411619223969978228359469960553160175218565765117309968466405411697088295202714146490932216263241281577567831865108135452319588922776833236213245275712852052995130005064194080949413996973708892131917797770696224754777909575709551999272686137,
  444576549616386114414607772825843199365179912814228286732797641419853784652491096073107586056324646941264778704073156606153133623041283258270047274992329536813322780057506942633526107888253595870440298503008910864538235975070904940913584888428691547755142650923578951939750581325989088851059332433769776766801723817697700321434947617087323183550153561865037883781170811458911768224861139216549102758398160926335550,
  28131226426114673030536866350184508336650695381376296824704788402618925434559830595854738953478397393877169333795478177078981824583595735504790841293442908146380827635924082466386512718237612170672901875587376780509949290014943748117849207408967506653329504316340407386071830323399445592043671336746126588416413]

private def model_packet1 : ClippedChartReplay 128 220 17 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(998189250921/1000000000000:ℚ),(11190298847/625000000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9981895954161/10000000000000:ℚ),(1118915053/62500000000:ℚ),(235865029/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9946502421951/10000000000000:ℚ),(114934973/3125000000:ℚ),(235865029/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2491693980949/2500000000000:ℚ),(8543449751/312500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970158871411/10000000000000:ℚ),(3414576447/125000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9970102802343/10000000000000:ℚ),(8543449751/312500000000:ℚ),(117345983/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(5004271123879/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4981938314109/5000000000000:ℚ),(11179938079/625000000000:ℚ),(11152871691/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1236718860771/1250000000000:ℚ),(34555185429/625000000000:ℚ),(11152871691/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399357717734299880133624936428488012822232495026584290744716780408281774477851168241176033678696103164085343271765639383149873260366002277909467703862115618010299265408725471963236857223627783443334844847184885634496895435736298634680740713419008 (-770720633909450494844547/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400865209934757605396438745184682492261164871807097708160934768769242852492242137891164831802007177520686359677665507713198780800325576900013598406975467178206747081857775880171986406456948130071118169463344514846612265451449239234657554325393664 (-771062412534662614696773/196850000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400667044880830558937383262369781157431072986776582888791391668593347285383960078697861314581567322019559679274296196201329006587966361272957963615456808549466068633002184088431465753001725574663766838522258298373188977094195048548416722353869057 (-771017496606835776116883/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400211614285678559888235826702748314445507131802124818693791163345725057231172998553677659062833691713853306030408239077881371759987094548440713859887620359688618744580265718829626915981086096465777305799748607077681569324427930486005613629886721 (-1541828471767353967141413/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400843617028645572052519583459974806118615830531131489087771099441171521793903078872483815465489549940954393539528398749876465430960602239642189827621324325514187674729018451763222257259282369292267200640094119512708522491297215264772646068793473 (-771057520665926772302901/196850000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400447443202379369554770112731826868353013437049258546319377312038819633588125412310845554030081697712284045418043429323856763757917862494929079342873857699045311631680581126933299515989076826925319119695274348225150992469392655768851790716031233 (-1541935407938414136370023/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399542937463331306555288559297582645364206801744439788318638730929977064210037096695987901816334815336657214442038824314921508401167793561570788798494128941392567123633050336655071966367533863688542863028968488756603598173039735756063584167743745 (-192690657103944438498783/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3394488374147757781201033273158829929304971500100643496524196727152793784764459618078413703313119253492173245437289915699654685769215041547110983444638154851657500431265873632255052450292235692460940794467645021864305987211818462149415521663668481 (-1539233239454105815178283/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400801707516056912237799206807235859582910042517426333561171245136057603837803025031069800910577897252557366135452436850754102978271865799767402084583317975970567524063093363154920384369140160633893215015957725846585034030890381478173896936337539 (-308419207524330803258301/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400655089339328004622875366772800200656844894578161825917819573223318655772300553048356920951793889055943177291736787822618824038234062313673339382280261885262230519659907346151254071119250209856784073836840797493632188074909377502603781834625289 (-771014780589665600864631/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400671498906096730684004139953929369339693584527343202450530746288676448039150435813227608012314951833969097080476085379566474413852587685310997421470553360830973731332055048307494556458105212381567276992070555618190973466026922341444691123064963 (-1542036989635560958504683/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400543009393606943582612070901249335907156270954622052034743400751901416406597299986246810290623206994866513747784034178436155657777255313763759738288451395332764226200835124972239583342371901191142260630825413403148259164007184776049746208743555 (-1541978725150293378791163/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399582919502997755988537985057192159982325177183165205074438773698729878902284899822380671629226142673317511805396734864353276477404031251546659991177343701030720045557397341373890051224163547989135642240682875035700197446823902382185223894605952 (-1541543386963316529494793/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3394785986385687937067976475542912712754451610865917547900601539379682953747038992068730410008539381608012007428979713755885279092610128102642188205400689305611013749415800327303223931847653440830867808745641867768937189575872767355222484075815040 (-96210513917965380394731/24606250000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3382908299160875428800964236066005709464689586915436923162091225932270861688454105492008950636862311787894721431018949606394779299493307236085994677734800605260899746510466552529603010486333552189684527234470600074811344457799828847281743929626880 (-768567300070400927642721/196850000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399759257228429863947351992156065146824766589625318279287418594961705214036929888046318719295741704107843487969193284613502338504967437104086491946072384131747341883557179454313082251812687734434379579746320822137639224196737286126039667904696587 (-1541623342678882813082031/393700000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400683975386226653970275890109922795774225730939922902531176944382918313772441604144927012830148889589937483607202527769848667244593518150545554150901258809036622133352578890462080554427108878392131858638100961962173589624698331156827020143972619 (-385510660674118010699643/98425000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400634902967509845310971472151856945785548767504832680709476766295484904798222510118325898378331731573340441492396922514667941283713235454222769385125365042989625081771323723502055264806199309060887424511841688062966695805410991879700800423841922 (-96376275410193127679343/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400309238184485346933936322617150950150174305598891361388357709902724822338152535923886362873774116780208558808726319796118410779745592595017732804182536583473019901169809561119545477702011209391761519931848587903354284752309871991488387785539714 (-1541872731783539799745077/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400814105855393803003418012422321377476763668490667152891857428394124076794435640325731326937704926333887775373235621205232552619740825569763496519214958443312050480474563466689047195098565891896226427155578671194918911766983439978301295477903490 (-308420333514482888434413/78740000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400428611270992759653832122916097631949817169353177053000391165964762335055498997743512660559597601727457096734489962435428334581433319379892924000602849204714462551239384748843095206665952956801120642908018778584126391752122493024009974086688898 (-385481720099290604502813/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399894649177734703165645314104140392780200309993082950660743521744148830050968573932389383672881405618187958988068399264970704629195344828429544832815637634224954027850182836331826447886136118450989100974856718894826141486110429480644507782553730 (-770842363724011359904947/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3395004441999158521917026106892117617025489541641472085461018491379941113496926439634969630728918761886261291170429485050709740137072288353182308713726731681187877559980315606791937948316047388325371967015544579443519517242874871055516751163977858 (-1539467276681791038153117/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400746149411427079694542078255179578319270194184638135241007614432059696907102775961894208319022701821239806930042066829238726809078156380308988320860859516377045983644123690571209627959885805110949502025311991116694152908916282884083784868253965 (-771035426604047477422167/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400472578491159683813009392308588438553509524810493590337319060045153676965704412125712230718009017476725295284320884366186862532799792516953838951432120137162658684125952656309518193041100749608668589300904793697848766201855658584613904039104781 (-1541946772792179712009287/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400452600494791957190168857446445850078985045334796607425941077131381061349612986180635600369822814010448438566555661464813862728068763446935776674549830748349491120077075380012378260215619976852999873490248387955383133918156883268414394755272973 (-1541937727017438276572967/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399721463130999541284263722611929218048438231524350619943457156096328149450105046109261344479109093584178868529362614792613715704727487949787952030419689001706643230426318347763364372809360794348248619396106365237537666978128331988220702850896141 (-192700781952750622127097/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400514331722159241549687553440355382333255263468764183706881001962468858523197658525639167982837102183326254905272728778729887508654291700113573162497138743252599968837487400948613466622306253355508906864526638747187039663485363550034569603088512 (-770982863043414374084769/196850000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400540847498302221609623643191755239303689834568597327777854267485670980038773272602955849955714856169818585753312879865592818964420454239700865631619601043989692490409767515074437620383614903914674848002528452935112884239856262180481001700544781 (-96373609024203369930723/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399650875946963720523878698286356873670168485467784695771641914963543393014306012309037352061957214646014887936120125364874042074029710845682867325002301786344810517186595652484564297065230617760255998387065704590216033903645108073000814407930125 (-1541574203620435435501917/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398667552193565005859850122380878302994475668833657625254723813688630517746346057852127615830248113688457415488061573146713325438530440240321174548502170297429632841124717809020211692285403116024630120580420361004471147056921527727703692401787008 (-96320518760553496253367/24606250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393010314979756555624147208263872740672114190703726468714672666556808529079288764177395075217562555251278554566618076147350266862475658399432147553568612423391655331154118699144803781740208892746485968439273223823681879440346618547241253977280783 (-1541343801362809888607979/393700000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3384664800025311329460621565646938359085788919630724151066362282570478149252729677936540754213777538365211425699694949477923504324107776542086569838266215366722511356803547654623655044862290190651605000592361193258591762261816210675101160498749570 (-1536030141701584902085563/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400873597046661578675798853896191627609827558436801857777632024006845309445561729254373366298055945717746921185971094890986660146221624574047671492928045965741796311950984953930212185775563578766073058652841785727734681479677898434163847767609616 (-385532162033667623350713/98425000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤220) (j : Fin n) :
    Fin 220 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough220 : ∀ j : Fin 28,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h220 : j.val<220
  · let offset : Fin 28 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough220 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3399357717734299880133624936428488012822232495026584290744716780408281774477851168241176033678696103164085343271765639383149873260366002277909467703862115618010299265408725471963236857223627783443334844847184885634496895435736298634680740713419008 (-770720633909450494844547/196850000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3400865209934757605396438745184682492261164871807097708160934768769242852492242137891164831802007177520686359677665507713198780800325576900013598406975467178206747081857775880171986406456948130071118169463344514846612265451449239234657554325393664 (-771062412534662614696773/196850000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400667044880830558937383262369781157431072986776582888791391668593347285383960078697861314581567322019559679274296196201329006587966361272957963615456808549466068633002184088431465753001725574663766838522258298373188977094195048548416722353869057 (-771017496606835776116883/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400211614285678559888235826702748314445507131802124818693791163345725057231172998553677659062833691713853306030408239077881371759987094548440713859887620359688618744580265718829626915981086096465777305799748607077681569324427930486005613629886721 (-1541828471767353967141413/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400843617028645572052519583459974806118615830531131489087771099441171521793903078872483815465489549940954393539528398749876465430960602239642189827621324325514187674729018451763222257259282369292267200640094119512708522491297215264772646068793473 (-771057520665926772302901/196850000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400447443202379369554770112731826868353013437049258546319377312038819633588125412310845554030081697712284045418043429323856763757917862494929079342873857699045311631680581126933299515989076826925319119695274348225150992469392655768851790716031233 (-1541935407938414136370023/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399542937463331306555288559297582645364206801744439788318638730929977064210037096695987901816334815336657214442038824314921508401167793561570788798494128941392567123633050336655071966367533863688542863028968488756603598173039735756063584167743745 (-192690657103944438498783/49212500000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3394488374147757781201033273158829929304971500100643496524196727152793784764459618078413703313119253492173245437289915699654685769215041547110983444638154851657500431265873632255052450292235692460940794467645021864305987211818462149415521663668481 (-1539233239454105815178283/393700000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400801707516056912237799206807235859582910042517426333561171245136057603837803025031069800910577897252557366135452436850754102978271865799767402084583317975970567524063093363154920384369140160633893215015957725846585034030890381478173896936337539 (-308419207524330803258301/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400655089339328004622875366772800200656844894578161825917819573223318655772300553048356920951793889055943177291736787822618824038234062313673339382280261885262230519659907346151254071119250209856784073836840797493632188074909377502603781834625289 (-771014780589665600864631/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400671498906096730684004139953929369339693584527343202450530746288676448039150435813227608012314951833969097080476085379566474413852587685310997421470553360830973731332055048307494556458105212381567276992070555618190973466026922341444691123064963 (-1542036989635560958504683/393700000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400543009393606943582612070901249335907156270954622052034743400751901416406597299986246810290623206994866513747784034178436155657777255313763759738288451395332764226200835124972239583342371901191142260630825413403148259164007184776049746208743555 (-1541978725150293378791163/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399582919502997755988537985057192159982325177183165205074438773698729878902284899822380671629226142673317511805396734864353276477404031251546659991177343701030720045557397341373890051224163547989135642240682875035700197446823902382185223894605952 (-1541543386963316529494793/393700000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3394785986385687937067976475542912712754451610865917547900601539379682953747038992068730410008539381608012007428979713755885279092610128102642188205400689305611013749415800327303223931847653440830867808745641867768937189575872767355222484075815040 (-96210513917965380394731/24606250000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 220 17 4 :=
  .split 0 false packedTree6_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 false packedTree1_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 false packedTree0_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3382908299160875428800964236066005709464689586915436923162091225932270861688454105492008950636862311787894721431018949606394779299493307236085994677734800605260899746510466552529603010486333552189684527234470600074811344457799828847281743929626880 (-768567300070400927642721/196850000000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3399759257228429863947351992156065146824766589625318279287418594961705214036929888046318719295741704107843487969193284613502338504967437104086491946072384131747341883557179454313082251812687734434379579746320822137639224196737286126039667904696587 (-1541623342678882813082031/393700000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3400683975386226653970275890109922795774225730939922902531176944382918313772441604144927012830148889589937483607202527769848667244593518150545554150901258809036622133352578890462080554427108878392131858638100961962173589624698331156827020143972619 (-385510660674118010699643/98425000000000000000000:ℚ) true)

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree19_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400634902967509845310971472151856945785548767504832680709476766295484904798222510118325898378331731573340441492396922514667941283713235454222769385125365042989625081771323723502055264806199309060887424511841688062966695805410991879700800423841922 (-96376275410193127679343/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400309238184485346933936322617150950150174305598891361388357709902724822338152535923886362873774116780208558808726319796118410779745592595017732804182536583473019901169809561119545477702011209391761519931848587903354284752309871991488387785539714 (-1541872731783539799745077/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400814105855393803003418012422321377476763668490667152891857428394124076794435640325731326937704926333887775373235621205232552619740825569763496519214958443312050480474563466689047195098565891896226427155578671194918911766983439978301295477903490 (-308420333514482888434413/78740000000000000000000:ℚ) true))

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400428611270992759653832122916097631949817169353177053000391165964762335055498997743512660559597601727457096734489962435428334581433319379892924000602849204714462551239384748843095206665952956801120642908018778584126391752122493024009974086688898 (-385481720099290604502813/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399894649177734703165645314104140392780200309993082950660743521744148830050968573932389383672881405618187958988068399264970704629195344828429544832815637634224954027850182836331826447886136118450989100974856718894826141486110429480644507782553730 (-770842363724011359904947/196850000000000000000000:ℚ) true))

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3395004441999158521917026106892117617025489541641472085461018491379941113496926439634969630728918761886261291170429485050709740137072288353182308713726731681187877559980315606791937948316047388325371967015544579443519517242874871055516751163977858 (-1539467276681791038153117/393700000000000000000000:ℚ) true)

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 220 17 4 :=
  .split 2 true packedTree21_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 220 17 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400746149411427079694542078255179578319270194184638135241007614432059696907102775961894208319022701821239806930042066829238726809078156380308988320860859516377045983644123690571209627959885805110949502025311991116694152908916282884083784868253965 (-771035426604047477422167/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400472578491159683813009392308588438553509524810493590337319060045153676965704412125712230718009017476725295284320884366186862532799792516953838951432120137162658684125952656309518193041100749608668589300904793697848766201855658584613904039104781 (-1541946772792179712009287/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400452600494791957190168857446445850078985045334796607425941077131381061349612986180635600369822814010448438566555661464813862728068763446935776674549830748349491120077075380012378260215619976852999873490248387955383133918156883268414394755272973 (-1541937727017438276572967/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399721463130999541284263722611929218048438231524350619943457156096328149450105046109261344479109093584178868529362614792613715704727487949787952030419689001706643230426318347763364372809360794348248619396106365237537666978128331988220702850896141 (-192700781952750622127097/49212500000000000000000:ℚ) true)))

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3400514331722159241549687553440355382333255263468764183706881001962468858523197658525639167982837102183326254905272728778729887508654291700113573162497138743252599968837487400948613466622306253355508906864526638747187039663485363550034569603088512 (-770982863043414374084769/196850000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 220 17 4 :=
  .split 0 false packedTree24_packet1 packedTree25

private theorem packedTree26OK : packedTree26.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 220 17 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400540847498302221609623643191755239303689834568597327777854267485670980038773272602955849955714856169818585753312879865592818964420454239700865631619601043989692490409767515074437620383614903914674848002528452935112884239856262180481001700544781 (-96373609024203369930723/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399650875946963720523878698286356873670168485467784695771641914963543393014306012309037352061957214646014887936120125364874042074029710845682867325002301786344810517186595652484564297065230617760255998387065704590216033903645108073000814407930125 (-1541574203620435435501917/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398667552193565005859850122380878302994475668833657625254723813688630517746346057852127615830248113688457415488061573146713325438530440240321174548502170297429632841124717809020211692285403116024630120580420361004471147056921527727703692401787008 (-96320518760553496253367/24606250000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 220 17 4 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3393010314979756555624147208263872740672114190703726468714672666556808529079288764177395075217562555251278554566618076147350266862475658399432147553568612423391655331154118699144803781740208892746485968439273223823681879440346618547241253977280783 (-1541343801362809888607979/393700000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 220 17 4 :=
  .split 2 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 220 17 4 :=
  .split 0 false packedTree23_packet1 packedTree30

private theorem packedTree31OK : packedTree31.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 220 17 4 :=
  .split 2 false packedTree18_packet1 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 220 17 4 :=
  .split 1 false packedTree17_packet1 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet1,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3384664800025311329460621565646938359085788919630724151066362282570478149252729677936540754213777538365211425699694949477923504324107776542086569838266215366722511356803547654623655044862290190651605000592361193258591762261816210675101160498749570 (-1536030141701584902085563/393700000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 220 17 4 :=
  .split 2 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 220 17 4 :=
  .split 0 true packedTree16_packet1 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 220 17 4 :=
  .leaf (decodeClippedLeaf 16 3400873597046661578675798853896191627609827558436801857777632024006845309445561729254373366298055945717746921185971094890986660146221624574047671492928045965741796311950984953930212185775563578766073058652841785727734681479677898434163847767609616 (-385532162033667623350713/98425000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 220 17 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree38 from rfl]
  exact packedTree38OK

private theorem numeric310Signed323BoxG1S3Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG1S3Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG1S3Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG1S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG1S3Grouped4Support16⟩

#print axioms solution
