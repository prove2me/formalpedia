-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G1S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:54:12.832718+00:00
-- url     : https://prove2.me/submissions/cebb7b1b-63b9-4834-8d0b-778ae51889b6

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

@[simp] private theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]


@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl




@[simp] private theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] private theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] private theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private def tail310Escape (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool)
    (i : Fin 3) : Row 16 :=
  asRow ((fun t => ρ*signedPairForm s i (o i 0) t)-signedPairForm s i (o i 1))

private theorem tail310Escape.sound {p : ℝ} {X : Matrix3} (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3)
    (s : Fin 3 → Fin 3 → Bool) (i : Fin 3)
    (bound : (ρ:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1)) :
    (tail310Escape ρ o s i).eval (chartPoint p X)≤(tail310Escape ρ o s i).bound := by
  simpa only [tail310Escape,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_signedPair,
    Rat.cast_zero] using sub_nonpos.mpr bound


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

private def supportWords : Array ℕ := #[849562799531096059245436628830530367392416557046132474966222866380894277452811791393932033414157058230216286336655154033981817943403300750025581926451767494506947477746749123248366752450066564741841417477596725061743001487727775869122715214564731886377338879618335654637645059865628004279361703243094456029958238698820217362771514841225321292081366460567827753985884330307764148465961753577910490301523598523297752,
  845653673400046398421803908432415015054817497756000063710787496365043002686641223581900164427049154398789505744986945179645101638896710229957897431483418333168584742916257985504480662098914744329088214064358900146225167224696197347109217228693458764883988914277066962539176049824581361031209513166922449093815545272496677052368354568878117162012440624255442645956377926716576931517333714673220796657476602375377449,
  469716454191203831760546295758668271154407268022521328600868400376409238097452435233740106612187145666816953997198903582315558902090689802420714788226188385003672650153753949812719128224216409174541791346036227660354331202487682855977361578737007518629984393956522189629645289648339846844076897324400703181393650260442769337420660871142815928755771786875639285077693057473688161043724001410633861954232268844245276,
  485189504639031355299405507646707178598080042208770976484067814954690705746985106304429997238967158268465341552313367813545019908101989708603104418826542960914548399575268940724936778000010736958871754521030474161724100128202573143444785529683103724026352758284633137789683639245123099975965361917933443369769689825579296921481958990837655560831392454496414833337349603745794559241800124253747152709658425137535137,
  1057969252535608512549556515834086493677676563147296554306059472171500564500080259622632967985513155721216789852552005781772013997524031760517972900988840822544597176076891845144208531671222237835792975096368320275993366118653697732471176920761047996980273673598277742053543900163351883391853146251327522185513319609394159212766841533508934987335566199658914690540451543372206325134648240420570820885731983821802207,
  968285757141538031866030571200870754643709081600721815624253196357901623298891792390984097361705953837129893384891416514076477761067014805165494330669797104870015364394790659219280995933877414559521576152572290175396350554607831008899690534783101042302479396880300885125195891181352332292761131873348662885828683266947057794971797611457951499826350557391199847502252262988614921958014944263373954814345537167290057,
  989493324374632063938375946533607635802351002377529898875128701000289566366749253369084481775564964925240686994202804359119233109724450113513430752180663022486535553214047751557825170632759468737046230118537260354100002638137708670398357687378170992398426297186208627253438728403912746343663084261391581132519164945685443102857286045078462437432331526143346444387568917604442954398954357883742766156736437351583440,
  715965689360124519631691954673957154738329886829770903091639449414031618899121511366471845400455745603337586122879985196612050166544175466525565220636032196106527692190461150851986745666285908707107714925915264592864459330081118577313974378447749295950229630723422109624821248392588312476701842724224736378112506120617398588870481973957209415637777386263874186213876715673222411075157818280101018707328196083135607,
  614817131680135268314384593683080801423298357614777930303276254955498462766863841127985710721518790304440061663072803689014398390749598828044060377841911269003379362911280529913893259881714608723703148954500975259807306607815506086048028643225384350080548250744852680823666593622320586743304611678609831657174548254224072400894688456020552372695498815979080724717085222456939072691403550677237023877731531957049241,
  1066579145421831874238145963245310237712295243219886844102881459123564395075801751170373827838139258342912992589888502522847226317318262253864454672749737059591387196689185029862695307311899328605318172386686840646354779956502202627651731939422194357156221035115403737440121422132372206683096412402265641402761523110211654215471406634376347067523201289625026023083701422376408206684791733738737742510743382082516314,
  659682403493041994357582877381269481627173360270400528227832085765540451822073507534753723352391577683263798468679830681271016050827075404343494182990956740606667383775804657852851379356884829813895315358549901925627726324584848246372991482033478967798906283869495328256503394897744887962802003612983600239321955154309899413736718582182262866446934580477744307750848403129161032904416392409999088358897994406491284,
  1074313174584576064735686587259351758235806388515102554977027388282674551669269849059165004499562458386937840468463701544437211039851281974955584199545095037293249602981069015358454648243064698459339436568221397372413443708770682224138484795687542504690522848776056503366921347117626981331443327202787287154111303136354864494592718696154354379685027563636155394108659888401910062246734359489386707784411629295772358,
  1169805081344278902472388235149020345585453851053360383941440306487813413862474460322207060993196390777911508215992124365095338633000858440364875023878916913486829345756488177331192458394726843287148954868967745097157079573298956228983843092869050591619835669084045082192390811400421425935584168915269403032486643103082946639019534760001252976654792282607885773147466200423345671590607104398890094916495787781437387,
  1116572810173693993338365007348445740956504766170254970407254630394811373203656381735943853922084420407347532629949065444121864187874638768157292897813636009044871869433525166509721491981975496317396879960536648204544987795070471126125893419419870205500949964560752859272733351401676713702133462338937381740730726725262194584476651188871017930594340062586841406518992640467094428845000621743457800920008986570414968,
  616708647425474034056556882990793702566485755058230539384256588594613180665256817461683294891672138481283346064184658687964129823790297820125775723299166830104070883413893590718920572836925960108565344685244504748022434347346422851211029570244362882414384029675291321984693207738500444285625768960977686774032548526341182392155670941998690397550462738680147744772628740573104338078512601887170702611190256457415223,
  1066944619375255292192000633570624557885947588307084932814073745405365156381730181969818872138023667775622106120036264101615847648977997074286617437894262009275011996706939021921981311141809902595784460214833381666371289471373171882410510429287877699048395203387911037691519671706553060550842815878243053807011805624889605927277198926598649825200721220430228064668156857482078791581093461643596800582446653663113292,
  700156895281723985146144475808941163058247906308898769270408950464471402658797596622304676419668522417947123658674788359617581770055923243100788741467056545142098691745322800096378484681377942866532718311808681316542554904601762841932977294011963764835617292133180307769938398645412319339805493668381777978296912069654230196015352320636965871724774954488462712680067816017987559698834866151543130435517594674613593,
  629377004592693776921114407766896995121443582271522405597807467653651261230191891137072906331448041690464006559472279162878332161154708303631715409986945660935705168815717504767717416188751921778080411996279838325876191930292718216086275913905105217433760166833515203000290833182297014868912195966399774283883779282099265953317349474181768631843818221873732004433279005552466342017709846254615907333546824472414245,
  1092986949611001346743908944627061484114957109142819795795800326061745287041533683285185722407987117964863979089391042254581562909245108303556025495409712415695377382350608807603388932136239689077871875061531594170467309868577639571299390470360402858195219802213879963695820296043353711889531252908369546680884677173633335414931449674110316037695326258839299688826988233504937068429853820780185006119842457129188523,
  689440312497335062362239571833936172989531010634180149010847085652608220143344019209888291069583026607848521036392868878182975398806380745779461042411566327654094761602480430844361834682055409599475129577726933731670963729156238508749072071993773667965772039632169307095232037692861924937399332406211357680019677141511742168172174426836700306273243508887337467469074107988826804098882036450114001697192338481565044,
  1031670363248091292623198558376759971165845585737017548872084202085583813607305899168718664322932946492732996059658190825113388843025048013596766116891831625607420493291680393020579459917165558161684310499539918369248487924219323182984330872660596052303963917004230833304242835816514715792433717396837473393534146260038223279531479652038390238948608779447741587481105430568811182700057162369373838522975045548193443,
  769355340867024388272652040159316171711343105695530993940693367206003017091646343276702733774789687421856188511074726779867652695749870669265719840505771323227312027139391133640309802460768043966933634418769436821140125181485077340458948322866669018792568040088654920142549436242443571613757933176201298867467362508173495831439371527571775905037323098716207213145530971983227592103148894332934759021130518081640829,
  1199112260798434762953438460816016083567349612579099050341038824299285656046417402575580046225011667460893982847680626403922152410665476097509254394457329929207986901578339830323428259369309024622376458955744633378979236925639549494678416725512046000166442661540450689852842025055427462810043429710931774779432522752482836053802482379042835881003431552471738309053958911146084279938357844968320551507355727696227013,
  1069986867497370869828417260874840771217077298220220077139779966856033348614012675871015026414019897639622266390208637046505047476948791471621918427818948579400853570288196799304640368721834886902242442276923183022643807715184320900858239566799526423583919691955062236005227421259491011360750717455936288179244011778561306740624093679676478980247921199205250540004028451713120264413416036622816744540049565723831275,
  1094178611870916026471978966050383466004633463031691202207724514224372064662816223034326717149266365459625158633883623455382865433520486765017674316686807237940500890796801784867707466571982962614787483530830978426630449575629058379429968322807467337868670149491005710435425935228774140171075894203736602628146076313487502153715407082774623768037074087538819794417235383218602601521384685754285857030214148743198261,
  788210696261896508680522506119552931196861225653784903784815539769688708231228519796885103972069048405737795521914377155923150489609392301046588499281855184076745927316707566987787674918852297196410962768273740947629979156489372522716905097337663426127725340007676803089963662955325156101548407382345307145337326346203348307214424657999678579746002717645190456419124978123455198891875992301327001664159100370025363,
  1014414388159078571432311082003268327826534539793808099841040939802242651928158409846279972662370898159549684914706224690525118774388741263951917444591750808338566578539136029772162783208372667373701028218849449886788133183636865136359634076146980466885909331156292327852032158100214854195588517808999192004401034270338791625794702010608466194583721163285780159851892749002315758208212436080624094458554993782017307,
  659619048479316621360200438732022797695207839146071513967857467553938749680959642776442088452261515317315805604688344490214947664843891452250602201858852529151073354316942844351313495387006538313628521489764531883233424316530860470682620947976949297947365616994113264569474177785407055972468917446881845265412659778003801535161206371562452102042880418512743106310577763083412174346430014042555196617340450666742525,
  694449030977433621749586735921967916754542884909172655574830993512153358643814365343278795149973378328113793011978729502152352832122315802414419363126980523040334743137173784413817343738446629169237270486605249520733624042333988655082097277359566492834041807542978764192528142208143857479193593222386037165258202957513797712884395356724198596891104768200631276818545886538077077501506794302174155470464785996451596,
  978708962900070851362341750391588771596993923633914201004671201707090376711037325561290874761582153313531564321332268059062425135057598487696890668420297740148827227346920002213749804709883070334630510225278153058572048273827342075562639665502108214787120995368288778228694358550576061509460878102683621440064636259748611007860236104017542634037708775373978630530709632887558134382827724119460224784959543963302788]

private def model : ClippedChartReplay 128 480 39 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(-21889834089/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 480 39 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397627394035898272608496908862364996902585769261698904721475897548741632896850708322537410828188210617295614545572308930444053392234170119947459889330534798225606662628382820312145736102754960084901607007002617405905221023456983940987650937872513 (-1540656629559380101349241/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400684392137128512200627368810874915730197172052459059569248568232815362129526409214195021533095733314668948128292945099823524381887643585446073029582273414352587967203868139624479038764298271247698582539211556343045607878012197818811446723170562 (-1542042859286097807975957/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389041830561869196769942714203939260597066773129334316783544396544051442545243769824085361601938334906041461491534369943884356400348187932227284838440689178720389944426351366204535501436032395481500678365322577542888328890313531102644803075657985 (-153676350315802001761797/39370000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397627394035898272608496908862364996902585769261698904721475897548741632896850708322537410828188210617295614545572308930444053392234170119947459889330534798957722038785819812756795741743021644335639134807530602870475872077307101976614425523282049 (-308131327357495888482597/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400684392137128512200627368810874915730197172052459059569248568232815362129526409214195021533095733314668948128292945099823524381887643585446073029582273414352587967203868307330959070775426796456938961805419832037661222089572184025724143090094338 (-1542042856802761818437397/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389041830561869196769942714203939260597066773129334316783544396544051442545243769824085361601938334906041461491534369943884356400348187932227284838440689179466146005459317820921328930884002801350852503912528962636857371130275620733115519034020097 (-153676351196710706838501/39370000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396270166582562213148740270689168166957915976311814273437941156900690349640925950846617925819592121020217537875327832730957349240706541828437979031030481375473306348322431207938091363352928564056495158116429526149985874357813656745381855415062787 (-308008241434617089246289/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378969482197828368055605391863833896302263380643755911621949247642324934139280968895173566677156500441507144995324256201324140405000702734105482977260783316605246528701332313777705337809691916557589071122993833378783883852539268636209964229521536 (-1532196194730463957169631/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396270166582562213148740270689168166957915976311814273437941156900690349640925950846617925819592121020217537875327832730957349240706541828437979031030481375473306348322431381181962461156794527554646757011206986183068113577697081593387053331599619 (-61601648384135235368541/15748000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379928217648005590932758444689480149074036438339991403094455180085952347345701021440004142687358100210775455433209908669250783529447397255696001549365034335504952207533385495821023199391887782089983293862503121465172558829629924198232618268942464 (-306526189765038973873023/78740000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3358982968484006087429816066353279542553039681966644707181930644230873169832919051197890156420289931686855055599725633531364504658897439694975767841302215042522345609640190463895116633325910865627911283341894123666070243863509818772133162250453252 (-3807833303141674549958397/984250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396492555282671817114037460330872008931667697177160118895717523658614264133717525776063952258964999586654815699336852655059589413740014668341067890694913809329832751304970772289928752808532213630087675560935329930698654218719830206344008678346882 (-385035520280981112570309/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391459063934582905066674589197636074631269206734585072082440910959869638643550452597285685963170987130923743041465466909608519055745690951294716856199663728332170507568002169146044641166635587671533756215932783582427865957700445680509899770052738 (-9611622755900967288147/2460625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339121766557046110987049865353602409969421413965955762243046871566584346759674643446097413887143482714870623040850311333308692687397363364539074832988526225170249828342027755650819916033747133939857021234127593178257361906757799696028303893287174 (-378531810944499767052297/98425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3399937470332920499077730305080467033906580580108388523737107764158970435548387971412337792610586078843997852101071012838546887346124171353139422822510636981622221173253616324806489775416305659147512425880854316845254821608571622334307291129008391 (-1541704182432141554228511/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3326483378701326146610053358016404135933637204061746212718183668786293396196756314147998541265985183795355292412260184458236074353469387870758427888916687590094416597968287647112799379566098165423250902305041019026455062204016329853383578621083778 (-1508396388729316847421561/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391497118501326711585495626054878890309953387958299306850039672507598578498967659042062868454378277611304184732114072789961834847697492761404039122234905030699162325577884378196012250731151055182163303657947154064146108473149549028058456755097865 (-1537876860781180264862013/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400765528328372314410287776710583324469867881416838725834740650881342204776944891323272627881078430507324416761797626077692624598725983730703287962011210374502490534259260646449422505305615480660890131677600348991584399986294866488716908307239177 (-1542079635957254713460679/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3339183419643618869754055718336142655660745893346855297991290382070895970270708695120073995254534593255296524881621864665737389795159141832889240446070623442729156704197126162508130196782082885916200230555419287823738800374654529320293137127731329 (-1514155186824442501947549/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399501106091537876595484591888026511302985019936441773845667874683116312925019881851451047038866544743730055607717152370947655959734865620737575045030896214948569054799000535190950260820041835781538151226955976077136746553375128225232288674320513 (-1541506270009636076126961/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2794145884647305259292285761457587540563079268006714190535549388509085476544189225819623261784371605040331407553835908552033729762388267395774425455021483972178381623952819443150576783594228778321994603695958892438362154361134765115959854399406210 (-3839613706254134215506663/984250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292010004552651003621131318501860707396820498244896438264204593961339892922337539027252995655840528569987146212425098936321457025610212339845281957653822361431880972476993881456590267115418243244432886676003438176827904232811450343862226509189385 (-1492764360562730338926789/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3361687473462892145379543433260280744824572199122312979000881337981119483102972654800492151953137271722692924802214623588425539581001485999492714556047736933472664003403848478407084758534643094330674895392726937712557353184174297699170293779489033 (-1923863590128065920239993/492125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3387833747837606473970394869503834744879618875545939897586595070443477966196014788144103901903656525406775620849892991368579582496817357940946782554447261126624317690974801853747297523490619974183225303910286396221604969524375196174304513073172745 (-1536215730821680807346811/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400787876595495357280041464656449207829375688130659523039267416675225063373047439209114920192332894156339747692421036726884266424308523203126378133193145931611784681048713513213494907326743695173591590117509117064534298592000888928419807803035914 (-1542089774052503376355773/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356204933017839197345188942645743210997928088846350685042017600000013135343132287733229674483798247078495037311541745710848058822938887663803993387723686911436391811376814712934559032996517622233626866002022295806512008523351571263838398639067405 (-1902341989417054828262391/492125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3349754827212871129610738197004079003822009510419212045937601840884436460128681713316728260190011450942881823673985454176145530412679708806442086019060430337015512124264963902611757711150511632968622832576864524478898872093552719217255013100900624 (-1518948813014184737801859/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400816345891491749886502919521421693099481417036588050233674370485255651062060310306300962697842314291379856762395384462035076739586739237854427009633266825230839514940222588867249744553207929974723366460103482579117823869020867362371309091090704 (-963814158876827252624337/246062500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3332056588514507332068474642629572205109509557513232551469449005695967107761614662524437890811979003548404426210438623771000492936288499996770009331905610818682205567651201621205936293431408804396702174574630332461720111236304815137437251284750605 (-37773088325737006317453/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221727986365116726758141985841392539956564597965097640637579116749008130877947615554222202006431707393419951483052665451682087672192270316188788105852666272753505257859065670844806881827497716822289344450712668265565514708852847490387580608999696 (-3815153809451864990729931/984250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3383554810044619476860205608644389828174251001392089626007095187953114775646924654823445178174697108687988944303031846539083061587153251857515342536099731428601861845768740093945423256619539195387245430561599624183922635139398715045529260070097169 (-767137715963557470583011/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3183359554098110202543226883605220717840304075381855312533373936469903801350849892413132903931350775870325017352800107597222988133954593392835868739876186968604273335264893338632654110873612105569789893181054380011313773580490140747733408301011219 (-1540944379472825336396877/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259814486646883426265133573483836241174125705674141811793285804414518617312381820026109698377460208193817972429294414757115448528709966279471943532624189134142301036968283341468918559365352388616758804180265125759183935696116369999062965111853187 (-385520284436360231893509/98425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3381173573531071002952220259728880852311297753525778747463243856924433465981669681299074479190620848503181023814000589057595307013492747915610625370202873298684577445603286063228131539822711336819167052194188504359107351639582171403771613263016213 (-3832989166935667203497769/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3252904756690811613767433913540894568240794218043377840923403158635636033842876690219814108530912951718647171937722101943131262633641384268404974121465650259104332349047579397092175142259220595027709591385403921692617532307156366733091451523649816 (-152597567711735302257501/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2342546194021681462987919998143149276259363817012568610660299647992836216346273221831250550606347703324570160999503099387268779352389718915705605914374100855167284094939159198978132657559588749001906618170105007586626545242733792000513613830377754 (-1532265629080415528801007/393700000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3133847046428564746490857327772642750941746589920929718559463934748550552948491642436317693203856639200237610041219245780437051226750290648121279272606400516889191422164155462741136174614698918540488957542471856423359099519019209946310441921347715 (-1535976831951470500242777/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2233476518206605013783977555818954143622223858486657214267647555682861754456642510702190296084674561216739251127702453235760812886925871182576365638027190955202126693732411920037639205379923201661927083028646606294293223919181762100056429848440963 (-1925763466560444513980079/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2874896555259803855178019613207901637589672821963699131501134708542263028146392101175785217887341064034332095727198950206393017639953482714656517044560211307683506394970745683705336415120319721369132526297763672209093703610910231739885902982762627 (-381957229093374322001511/98425000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3225415033689459987209274310833176203750348715953581522534773380037085874561385777117519165952517690118348479002961785639693945024997565956529171575337319956200614618338828977142109691105867270362532897295475318254849416631298909397073591980302616 (-381030063714579844041489/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2158705493724516643507254009105336180141187596074712152243358083532114092698939903905465899429440365644556182974460194983853809775659184350619579947794977269337489443463707955086114745682374466169792756929007535767346665455945244265448181741334813 (-7662833768420353304796759/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2430519392189175682698289867896410628269919839041304727076404983055315129406747002550477404021846533647333986433648264758948860377742110471342852472411033500722927670841497033635384401803415883288453544878345349197350362143084633900352381482385537 (-1909602716928042769460619/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1353152385593705526147126594345566465588262028217993029635407648868400416385001044998003454288008433936180692771518230225588989877527427683690380382650556275484371084703810220617972650334202792658053316948120680787821283179418736090690869763191071 (-7616048668052057284225431/1968500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2857292554359167527997265921364869853799148835508596109628725633886250841016891351451589979977464037480080684463466048586696818283511352664425240030912813895747101095391894310658770107348600804071752880143784859690324506148048653320024722013102211 (-382025920618195932409557/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391219782125390315013124735060463695181027413139337978765195000392428409223361315220734415259105640559354694092166649777228910064768018376045484925756339926927502692844003407790430357010579373980548888993925393120647654676211283777423383203844227 (-3828241196715226589387571/984250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3342133963936305439269481456419305723959788188026337464377458226535741223861234070282594368728881162617541710215612232317588447468405152284582340202049287910307739087097940669684761576099835874301053669372288316144723240456976570007942558029263132 (-757746573994864726460517/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095238200984935450450906188692682092671405060950385150998513603482498508811799770229317909092150756245591820633962284350252878244633395311086802216791430823526409478089278097866855361112103583745654888662661442710021480419261212966331863145443603 (-1526969349229185554645247/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2765771738090998869272689459949989282238889688522258340516787686505200294170552402068311291391763902037755634250858714532687594830135791123065777478037288236616131292116383184193920267019930816269168536789068250856589513038626042785001166917447811 (-75232048428872121852987/19685000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3358231045668973161289903158580584263460927148818593856029822641924870769729163395554420744273204927201004477700262790532143593944337672299017871184706045758559407379784928670602111142245058456654406589219427715464658533433150677714433236422988054 (-3806980925485368886757433/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973829624931128379853607936148606078005216339164132759078939265586809339163231265648720747937417839218593855181525259056850233606568214558825814501110895260724997456201395455528654554807048629283522761311509892256811789053810272340814754500940054 (-248261712026191364080593/63500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334887264828990409072560461701201940812082966248436502100304959443846128951395225358944616255375866237543815993427507432453663953726712020427588547941455701844035013643055303648039575198714819591141111788714643872056452748642176795814796128506132 (-152575248283965820566939/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2429564667966430473703714021855147175127254247599367383784690611601437070937700919073066631709291701515258660286471021569029881767952248539791341657862954254073491705051213238816994664274122856124721703685435829032298279100207742580198287018418452 (-768706248342426589032261/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2723747801333548782320126131291471280478936881619737780083259714449206676554690041667707147320678073718122049453298538044416220658493972767901565384506899945323385951237370519475641117004778201881013019035360060895741012516137196625198864955134083 (-3772731813157987302143223/984250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2777882128600746022013787304726533610959367341779827982729224770048483905477834376252064311624735387452631720415259542071071239090324216513049416223734694175130996308006085261291748390383063373598651120002059457304083889327921152145056080986448157 (-7678654484681959811038089/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295626684417791147210354491210531449987351534114702958524266638629186010142779925265620260957013720500619956421412382398759440881005356425047246540035113068330460656953581429371638346342332498146692696382696381118730861195812211651422685927624991 (-30069044041678892920989/7689453125000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3093971486618139552847691577367653114740557117608861952230183146421023313962314690340531268083467651539679399696147770114092337377534064282223526265526728958627657546195244276576225781445670420606003413475125785419910709552007074069109141772165398 (-952871401982771755105563/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2377318430660992810538938999984051806443948609842303241982528222691062667432223198839187535084752472297550119025568872469103602728886910131058261001377661893307841922928524574686154380123133037341376177726030158144300489433915413648528335278043414 (-1918413293556036916290351/492125000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336790253635499287061544587441260863398304766822384649653049996268290889488716493922630316413128972872514396135715185142699375190616272338363942076599854887277779461368209785972384239597594058029886113048618344565658600215262431643598549947425056 (-7670786311321495047723381/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263120232942777472101941045080208605286950797699450446916989648291854821295142698177666373155128711731034618634363650792776738577741708373403337160650562608972348998496178234757593901904200058128434052986302059486724112639413390703308732421771553 (-190984472854258353208461/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1734729798031500179892116949992416563300885273374249971104209124903304946692452555228608046435226664762981677406635044749864316555979308818889202670657687538153953015783094690382779753008495412421397158555594598284834411586110961760297540594626850 (-1919436455615268352621329/492125000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2117596794041841567026798106535017071584945497784656403148357479316202356541021585371137822451852130410707616359019778345616891890257640721264477318075570460641721345424927017789896557197445619791469769795384987783408787226220913756779596098539812 (-7642861128375852789310161/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1789098417446447212196889971072913812835723434932501386529408758230476551042877631539737709274936015604015756884059343271730904231473204694180281007071171772785376937552856952375794433555274598216640824264150157379852191759822865486526026408567076 (-30818111368765603047/7874000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2151897372847751999422011834809117754898136166596750008621775331236199441496991246664142739873382564866210386087357417308299942734041038651855982027160160093402077287215898232237871069393269178624129755053366210619098807101922372382841153725899041 (-3854422376370411659330271/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2175583306178321768031809480476055601616358400035963977739809561250613709343250981048077945035694498732744776895933452404894760581089694240503782019906109729942519275931635687941523441140209532551670982404599193500975548621943899936147940642816289 (-3848420618724145817341347/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2129033506718417400611559460499913846235159887471801046686180402665762439214831684821447565644256037806651720512169736512333545627889081911714854460331509957861826393353768617551190325360760847218746700362344606964399901333027395022676327897288994 (-765833047698397603863411/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1170822902208185704126172218002664197812180190817755650675568480440701315460376297225256147064845706931285238684662894553704500194308759416458865860228066814832565546237097957414914845197172224282426368042223913118566610434010135110300687717093666 (-7612120165063262126619051/1968500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2842420876560129282352973897895941428599448883261281682487887854860075376268621318962979617403559782154370047463941191104071244534448468039296648720719538886150750178899358953972047471419268567568210593344818439184774169041638182463207147410293025 (-763871717928959456931963/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2039372441350668845585848094833681888969062395697051829774195619330372446187381369961759591443253010530809076724398757988569791237917758798322686649191491538695922038982083258470282628925454875286285184687456521075678594235228404998056762706207009 (-7638517623081140523690459/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2353406644388440666129742402677881600694037440058689779828344313283494998384865684344585946339525042185634593839076830191184561076313143356201424062137689353020621949500512200452847462687971492135418866442692817793738720381542069023912683733451042 (-7655563133890901458567617/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1205604932493695248743175870702491571374157217660936235388662409108322636744086944074574801555868142080774951933245461615266402064088968380447388056311817950434723999533924618428448260984144845052173247872047362617084885115057462142685558190534946 (-1521338592923538678491247/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1062591572926455514798980329153388030652618222362882714517369945353107641277047791609050769314715855001961447241023468575886201685068596013647543769847818497210517780489720496202956453880621288041824239349602580382082925654182243006503479525810468 (-7705740157183130810713959/1968500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3393010523355207688338811942614680813486282932324572442946627609915381329078475873569162207424500544311424266071658375478376382218530625506974583369172019859779242051312358437676557459255416837854034887940848446662009423448284110712470160330145922 (-1538563134852124183790901/393700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3237491459000690354193361411734342484790270241244071815544503707891386236420105086391816123776069803449959746798497225848027395527684301415710760142669187197138882099588797405124912040262141690036475659369880944184258187258514740384259066586222880 (-758461759154146407730539/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2868121852595998161428746793660862508383246471276045739435824266537670031914596620839971518581517957180628937615091249515740506650384864974123247261204561235522488729143695790022116399735102447769677324526541649604657713161611680987276826745405728 (-190963128982471587007431/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2680930735515624346016858139498217677142831249433211547869579224207956067821526990653702625642565464190602727309977371250769628349880516711849135990704587802872763345750680500891523100081666666481822634669526875138667091723467757677500427032805668 (-95648988181188308966691/24606250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2410156083566033339607471713423616705476818520447785685763280254996898254082407240726298709177972097973375403448383997247300782818198488104041544425203677287342991566100120477654964042939863145412988567750265038899638217859947608056238933865206048 (-1533342345252142382994039/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1710213149918477884136016047183060474428501069687772901836963149280178223923642324727137420071786613300095249197334426300909655395504642500211575548472873543991843111955094446431634808767828533748920432438366431613228644578813171555170212608749698 (-7673125251670552936922427/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2517962639490844112635080654979789784329162677146541166522105036646181886196973254607780833006229260529890134266540486731235155640924529452529112017012350713574102681187439803100218997576356260801522826418991056801985443758789772056670161698566432 (-1532901561595382445600873/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1861548920812030949302137060049569619382862143437502580027033490999181397069834019323444884632567312737496791561923655265872490168308508726420148689581283306821020697277647899445066176054960921578200962343853352509805874254259782632234305034727712 (-7672086295477119251919111/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1283695065347475060299163747444032130321681003155304664167652060873940798152356842458232993822768969466083072764882104833180770876804835224708908252435536393631624030292697927559321331125229268607356563864996770362913929324000570964022691073826946 (-7673599409136795101894703/1968500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3085050204245573593732759533881862365211464497655846844917838158778036058441315762615510098904009596333865324113286137326280987421641376356491148456712490039354760927451061194356323677123985431982489795836631367551250359334435485137197810940727565 (-770970424046390471065713/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477127745150819687064507863636108567325915864577215660648462802157434620894239736146433511291885571952350265537798486737581311715253362438624573304439397764498843876521969425545345590513873763764907788938141726432722646590998817183049924961980685 (-30191708537932092340971/7874000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2527879591862282371069005560292599536849978959398066929362577177836487662104782462218462236069649394765386937386075877205760246200311038893819114960129675110542840915135046127549174014530969133055207439931751719166371630691940167751578390442524803 (-3767987937969807863762229/984250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2977224451732337165919841131180972221216165656539975071465687252186797830104121273874766403609450640955080247048335211127515914735780437229042696170232731973396135621368536622980737905356442647022923148796272987384922645291347084858902582905098533 (-760246225690530735517401/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2627073182941253579182352878815299188914108760578966141269557349136918468044631529407991701521148868675747904530352372432461717393087347139312073753390505209054282612875246147163416858553101984885953370262418796777334271703024883555036814527303809 (-1540732246318496069962233/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2308078602291772551068006792406548062319287354953542674757460765309200582570883967016230723066839881340063328909249836375285784662615278632849956909814628464464970515617916911325548773762331699640591150325280442270314615353926902032866842218418448 (-1524072585775229626419849/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2088245574995667670793995118366936012152590485046203373915960583757437023205791580805652704690025310562031142097744678667258776002921077606764645584951001750915683870981888391533943785575581285741531959588010709898652011386405879917046158162743568 (-307488735484631465884179/78740000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2201597236094702388904788409960580467021863879530454327446094777325589326797037839184745400718343686245178200429801611489193257908340672589067204870093270686120375695243573911280014120668440529204728282568366637059139964729750651316402652367638800 (-1536364216850847793968939/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2317300830909484898273302627564640140663511431139684120490251257084264447675121305450713701382359803043052504724850779421102401086407939525931451906617089129529337989847463395029084279032444426958287832408093143688770855455635036781607297199124773 (-3794749886751474158195577/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1571943900291712418713858972679382894329223542652777704400301430224990358905210018310380352080585120854001345679645757513076018891496369980300042663378883309870760460572052045106223912338129120602425093188961153256856595006663164334434514806964518 (-767442281815309892253609/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1329658313959669176813684701346241947988898673855535480499260031572594436527082997225025233502658752672298846431094721741816832544862500373431032047264342747589263600362654075854831545495825894582274358851294894235677127888678218121174285892014352 (-297828079001055296605179/78740000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤480) (j : Fin n) :
    Fin 480 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 64 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h480 : j.val<480
  · let offset : Fin 32 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough480 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 480 39 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397627394035898272608496908862364996902585769261698904721475897548741632896850708322537410828188210617295614545572308930444053392234170119947459889330534798225606662628382820312145736102754960084901607007002617405905221023456983940987650937872513 (-1540656629559380101349241/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400684392137128512200627368810874915730197172052459059569248568232815362129526409214195021533095733314668948128292945099823524381887643585446073029582273414352587967203868139624479038764298271247698582539211556343045607878012197818811446723170562 (-1542042859286097807975957/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389041830561869196769942714203939260597066773129334316783544396544051442545243769824085361601938334906041461491534369943884356400348187932227284838440689178720389944426351366204535501436032395481500678365322577542888328890313531102644803075657985 (-153676350315802001761797/39370000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 480 39 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3397627394035898272608496908862364996902585769261698904721475897548741632896850708322537410828188210617295614545572308930444053392234170119947459889330534798957722038785819812756795741743021644335639134807530602870475872077307101976614425523282049 (-308131327357495888482597/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400684392137128512200627368810874915730197172052459059569248568232815362129526409214195021533095733314668948128292945099823524381887643585446073029582273414352587967203868307330959070775426796456938961805419832037661222089572184025724143090094338 (-1542042856802761818437397/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389041830561869196769942714203939260597066773129334316783544396544051442545243769824085361601938334906041461491534369943884356400348187932227284838440689179466146005459317820921328930884002801350852503912528962636857371130275620733115519034020097 (-153676351196710706838501/39370000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 480 39 4 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 480 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396270166582562213148740270689168166957915976311814273437941156900690349640925950846617925819592121020217537875327832730957349240706541828437979031030481375473306348322431207938091363352928564056495158116429526149985874357813656745381855415062787 (-308008241434617089246289/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378969482197828368055605391863833896302263380643755911621949247642324934139280968895173566677156500441507144995324256201324140405000702734105482977260783316605246528701332313777705337809691916557589071122993833378783883852539268636209964229521536 (-1532196194730463957169631/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396270166582562213148740270689168166957915976311814273437941156900690349640925950846617925819592121020217537875327832730957349240706541828437979031030481375473306348322431381181962461156794527554646757011206986183068113577697081593387053331599619 (-61601648384135235368541/15748000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379928217648005590932758444689480149074036438339991403094455180085952347345701021440004142687358100210775455433209908669250783529447397255696001549365034335504952207533385495821023199391887782089983293862503121465172558829629924198232618268942464 (-306526189765038973873023/78740000000000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 480 39 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 3358982968484006087429816066353279542553039681966644707181930644230873169832919051197890156420289931686855055599725633531364504658897439694975767841302215042522345609640190463895116633325910865627911283341894123666070243863509818772133162250453252 (-3807833303141674549958397/984250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 480 39 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 480 39 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396492555282671817114037460330872008931667697177160118895717523658614264133717525776063952258964999586654815699336852655059589413740014668341067890694913809329832751304970772289928752808532213630087675560935329930698654218719830206344008678346882 (-385035520280981112570309/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391459063934582905066674589197636074631269206734585072082440910959869638643550452597285685963170987130923743041465466909608519055745690951294716856199663728332170507568002169146044641166635587671533756215932783582427865957700445680509899770052738 (-9611622755900967288147/2460625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339121766557046110987049865353602409969421413965955762243046871566584346759674643446097413887143482714870623040850311333308692687397363364539074832988526225170249828342027755650819916033747133939857021234127593178257361906757799696028303893287174 (-378531810944499767052297/98425000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 3399937470332920499077730305080467033906580580108388523737107764158970435548387971412337792610586078843997852101071012838546887346124171353139422822510636981622221173253616324806489775416305659147512425880854316845254821608571622334307291129008391 (-1541704182432141554228511/393700000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 480 39 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 3326483378701326146610053358016404135933637204061746212718183668786293396196756314147998541265985183795355292412260184458236074353469387870758427888916687590094416597968287647112799379566098165423250902305041019026455062204016329853383578621083778 (-1508396388729316847421561/393700000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 3391497118501326711585495626054878890309953387958299306850039672507598578498967659042062868454378277611304184732114072789961834847697492761404039122234905030699162325577884378196012250731151055182163303657947154064146108473149549028058456755097865 (-1537876860781180264862013/393700000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 480 39 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 480 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400765528328372314410287776710583324469867881416838725834740650881342204776944891323272627881078430507324416761797626077692624598725983730703287962011210374502490534259260646449422505305615480660890131677600348991584399986294866488716908307239177 (-1542079635957254713460679/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3339183419643618869754055718336142655660745893346855297991290382070895970270708695120073995254534593255296524881621864665737389795159141832889240446070623442729156704197126162508130196782082885916200230555419287823738800374654529320293137127731329 (-1514155186824442501947549/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399501106091537876595484591888026511302985019936441773845667874683116312925019881851451047038866544743730055607717152370947655959734865620737575045030896214948569054799000535190950260820041835781538151226955976077136746553375128225232288674320513 (-1541506270009636076126961/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2794145884647305259292285761457587540563079268006714190535549388509085476544189225819623261784371605040331407553835908552033729762388267395774425455021483972178381623952819443150576783594228778321994603695958892438362154361134765115959854399406210 (-3839613706254134215506663/984250000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 480 39 4 :=
  .split 1 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 480 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3292010004552651003621131318501860707396820498244896438264204593961339892922337539027252995655840528569987146212425098936321457025610212339845281957653822361431880972476993881456590267115418243244432886676003438176827904232811450343862226509189385 (-1492764360562730338926789/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3361687473462892145379543433260280744824572199122312979000881337981119483102972654800492151953137271722692924802214623588425539581001485999492714556047736933472664003403848478407084758534643094330674895392726937712557353184174297699170293779489033 (-1923863590128065920239993/492125000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 480 39 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 3387833747837606473970394869503834744879618875545939897586595070443477966196014788144103901903656525406775620849892991368579582496817357940946782554447261126624317690974801853747297523490619974183225303910286396221604969524375196174304513073172745 (-1536215730821680807346811/393700000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 480 39 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 480 39 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400787876595495357280041464656449207829375688130659523039267416675225063373047439209114920192332894156339747692421036726884266424308523203126378133193145931611784681048713513213494907326743695173591590117509117064534298592000888928419807803035914 (-1542089774052503376355773/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356204933017839197345188942645743210997928088846350685042017600000013135343132287733229674483798247078495037311541745710848058822938887663803993387723686911436391811376814712934559032996517622233626866002022295806512008523351571263838398639067405 (-1902341989417054828262391/492125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3349754827212871129610738197004079003822009510419212045937601840884436460128681713316728260190011450942881823673985454176145530412679708806442086019060430337015512124264963902611757711150511632968622832576864524478898872093552719217255013100900624 (-1518948813014184737801859/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400816345891491749886502919521421693099481417036588050233674370485255651062060310306300962697842314291379856762395384462035076739586739237854427009633266825230839514940222588867249744553207929974723366460103482579117823869020867362371309091090704 (-963814158876827252624337/246062500000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 480 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3332056588514507332068474642629572205109509557513232551469449005695967107761614662524437890811979003548404426210438623771000492936288499996770009331905610818682205567651201621205936293431408804396702174574630332461720111236304815137437251284750605 (-37773088325737006317453/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221727986365116726758141985841392539956564597965097640637579116749008130877947615554222202006431707393419951483052665451682087672192270316188788105852666272753505257859065670844806881827497716822289344450712668265565514708852847490387580608999696 (-3815153809451864990729931/984250000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 480 39 4 :=
  .split 2 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3383554810044619476860205608644389828174251001392089626007095187953114775646924654823445178174697108687988944303031846539083061587153251857515342536099731428601861845768740093945423256619539195387245430561599624183922635139398715045529260070097169 (-767137715963557470583011/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3183359554098110202543226883605220717840304075381855312533373936469903801350849892413132903931350775870325017352800107597222988133954593392835868739876186968604273335264893338632654110873612105569789893181054380011313773580490140747733408301011219 (-1540944379472825336396877/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259814486646883426265133573483836241174125705674141811793285804414518617312381820026109698377460208193817972429294414757115448528709966279471943532624189134142301036968283341468918559365352388616758804180265125759183935696116369999062965111853187 (-385520284436360231893509/98425000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 480 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3381173573531071002952220259728880852311297753525778747463243856924433465981669681299074479190620848503181023814000589057595307013492747915610625370202873298684577445603286063228131539822711336819167052194188504359107351639582171403771613263016213 (-3832989166935667203497769/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3252904756690811613767433913540894568240794218043377840923403158635636033842876690219814108530912951718647171937722101943131262633641384268404974121465650259104332349047579397092175142259220595027709591385403921692617532307156366733091451523649816 (-152597567711735302257501/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2342546194021681462987919998143149276259363817012568610660299647992836216346273221831250550606347703324570160999503099387268779352389718915705605914374100855167284094939159198978132657559588749001906618170105007586626545242733792000513613830377754 (-1532265629080415528801007/393700000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3133847046428564746490857327772642750941746589920929718559463934748550552948491642436317693203856639200237610041219245780437051226750290648121279272606400516889191422164155462741136174614698918540488957542471856423359099519019209946310441921347715 (-1535976831951470500242777/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2233476518206605013783977555818954143622223858486657214267647555682861754456642510702190296084674561216739251127702453235760812886925871182576365638027190955202126693732411920037639205379923201661927083028646606294293223919181762100056429848440963 (-1925763466560444513980079/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2874896555259803855178019613207901637589672821963699131501134708542263028146392101175785217887341064034332095727198950206393017639953482714656517044560211307683506394970745683705336415120319721369132526297763672209093703610910231739885902982762627 (-381957229093374322001511/98425000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 480 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3225415033689459987209274310833176203750348715953581522534773380037085874561385777117519165952517690118348479002961785639693945024997565956529171575337319956200614618338828977142109691105867270362532897295475318254849416631298909397073591980302616 (-381030063714579844041489/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2158705493724516643507254009105336180141187596074712152243358083532114092698939903905465899429440365644556182974460194983853809775659184350619579947794977269337489443463707955086114745682374466169792756929007535767346665455945244265448181741334813 (-7662833768420353304796759/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2430519392189175682698289867896410628269919839041304727076404983055315129406747002550477404021846533647333986433648264758948860377742110471342852472411033500722927670841497033635384401803415883288453544878345349197350362143084633900352381482385537 (-1909602716928042769460619/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1353152385593705526147126594345566465588262028217993029635407648868400416385001044998003454288008433936180692771518230225588989877527427683690380382650556275484371084703810220617972650334202792658053316948120680787821283179418736090690869763191071 (-7616048668052057284225431/1968500000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 480 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2857292554359167527997265921364869853799148835508596109628725633886250841016891351451589979977464037480080684463466048586696818283511352664425240030912813895747101095391894310658770107348600804071752880143784859690324506148048653320024722013102211 (-382025920618195932409557/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391219782125390315013124735060463695181027413139337978765195000392428409223361315220734415259105640559354694092166649777228910064768018376045484925756339926927502692844003407790430357010579373980548888993925393120647654676211283777423383203844227 (-3828241196715226589387571/984250000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 480 39 4 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 480 39 4 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3342133963936305439269481456419305723959788188026337464377458226535741223861234070282594368728881162617541710215612232317588447468405152284582340202049287910307739087097940669684761576099835874301053669372288316144723240456976570007942558029263132 (-757746573994864726460517/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095238200984935450450906188692682092671405060950385150998513603482498508811799770229317909092150756245591820633962284350252878244633395311086802216791430823526409478089278097866855361112103583745654888662661442710021480419261212966331863145443603 (-1526969349229185554645247/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2765771738090998869272689459949989282238889688522258340516787686505200294170552402068311291391763902037755634250858714532687594830135791123065777478037288236616131292116383184193920267019930816269168536789068250856589513038626042785001166917447811 (-75232048428872121852987/19685000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 480 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3358231045668973161289903158580584263460927148818593856029822641924870769729163395554420744273204927201004477700262790532143593944337672299017871184706045758559407379784928670602111142245058456654406589219427715464658533433150677714433236422988054 (-3806980925485368886757433/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973829624931128379853607936148606078005216339164132759078939265586809339163231265648720747937417839218593855181525259056850233606568214558825814501110895260724997456201395455528654554807048629283522761311509892256811789053810272340814754500940054 (-248261712026191364080593/63500000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334887264828990409072560461701201940812082966248436502100304959443846128951395225358944616255375866237543815993427507432453663953726712020427588547941455701844035013643055303648039575198714819591141111788714643872056452748642176795814796128506132 (-152575248283965820566939/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2429564667966430473703714021855147175127254247599367383784690611601437070937700919073066631709291701515258660286471021569029881767952248539791341657862954254073491705051213238816994664274122856124721703685435829032298279100207742580198287018418452 (-768706248342426589032261/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2723747801333548782320126131291471280478936881619737780083259714449206676554690041667707147320678073718122049453298538044416220658493972767901565384506899945323385951237370519475641117004778201881013019035360060895741012516137196625198864955134083 (-3772731813157987302143223/984250000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2777882128600746022013787304726533610959367341779827982729224770048483905477834376252064311624735387452631720415259542071071239090324216513049416223734694175130996308006085261291748390383063373598651120002059457304083889327921152145056080986448157 (-7678654484681959811038089/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295626684417791147210354491210531449987351534114702958524266638629186010142779925265620260957013720500619956421412382398759440881005356425047246540035113068330460656953581429371638346342332498146692696382696381118730861195812211651422685927624991 (-30069044041678892920989/7689453125000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3093971486618139552847691577367653114740557117608861952230183146421023313962314690340531268083467651539679399696147770114092337377534064282223526265526728958627657546195244276576225781445670420606003413475125785419910709552007074069109141772165398 (-952871401982771755105563/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2377318430660992810538938999984051806443948609842303241982528222691062667432223198839187535084752472297550119025568872469103602728886910131058261001377661893307841922928524574686154380123133037341376177726030158144300489433915413648528335278043414 (-1918413293556036916290351/492125000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 480 39 4 :=
  .split 2 false packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 480 39 4 :=
  .split 2 true packedTree32 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 480 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3336790253635499287061544587441260863398304766822384649653049996268290889488716493922630316413128972872514396135715185142699375190616272338363942076599854887277779461368209785972384239597594058029886113048618344565658600215262431643598549947425056 (-7670786311321495047723381/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263120232942777472101941045080208605286950797699450446916989648291854821295142698177666373155128711731034618634363650792776738577741708373403337160650562608972348998496178234757593901904200058128434052986302059486724112639413390703308732421771553 (-190984472854258353208461/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1734729798031500179892116949992416563300885273374249971104209124903304946692452555228608046435226664762981677406635044749864316555979308818889202670657687538153953015783094690382779753008495412421397158555594598284834411586110961760297540594626850 (-1919436455615268352621329/492125000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2117596794041841567026798106535017071584945497784656403148357479316202356541021585371137822451852130410707616359019778345616891890257640721264477318075570460641721345424927017789896557197445619791469769795384987783408787226220913756779596098539812 (-7642861128375852789310161/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1789098417446447212196889971072913812835723434932501386529408758230476551042877631539737709274936015604015756884059343271730904231473204694180281007071171772785376937552856952375794433555274598216640824264150157379852191759822865486526026408567076 (-30818111368765603047/7874000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 480 39 4 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2151897372847751999422011834809117754898136166596750008621775331236199441496991246664142739873382564866210386087357417308299942734041038651855982027160160093402077287215898232237871069393269178624129755053366210619098807101922372382841153725899041 (-3854422376370411659330271/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2175583306178321768031809480476055601616358400035963977739809561250613709343250981048077945035694498732744776895933452404894760581089694240503782019906109729942519275931635687941523441140209532551670982404599193500975548621943899936147940642816289 (-3848420618724145817341347/984250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2129033506718417400611559460499913846235159887471801046686180402665762439214831684821447565644256037806651720512169736512333545627889081911714854460331509957861826393353768617551190325360760847218746700362344606964399901333027395022676327897288994 (-765833047698397603863411/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1170822902208185704126172218002664197812180190817755650675568480440701315460376297225256147064845706931285238684662894553704500194308759416458865860228066814832565546237097957414914845197172224282426368042223913118566610434010135110300687717093666 (-7612120165063262126619051/1968500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 480 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2842420876560129282352973897895941428599448883261281682487887854860075376268621318962979617403559782154370047463941191104071244534448468039296648720719538886150750178899358953972047471419268567568210593344818439184774169041638182463207147410293025 (-763871717928959456931963/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2039372441350668845585848094833681888969062395697051829774195619330372446187381369961759591443253010530809076724398757988569791237917758798322686649191491538695922038982083258470282628925454875286285184687456521075678594235228404998056762706207009 (-7638517623081140523690459/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2353406644388440666129742402677881600694037440058689779828344313283494998384865684344585946339525042185634593839076830191184561076313143356201424062137689353020621949500512200452847462687971492135418866442692817793738720381542069023912683733451042 (-7655563133890901458567617/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1205604932493695248743175870702491571374157217660936235388662409108322636744086944074574801555868142080774951933245461615266402064088968380447388056311817950434723999533924618428448260984144845052173247872047362617084885115057462142685558190534946 (-1521338592923538678491247/393700000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 480 39 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 1062591572926455514798980329153388030652618222362882714517369945353107641277047791609050769314715855001961447241023468575886201685068596013647543769847818497210517780489720496202956453880621288041824239349602580382082925654182243006503479525810468 (-7705740157183130810713959/1968500000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 480 39 4 :=
  .split 2 false packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 480 39 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3393010523355207688338811942614680813486282932324572442946627609915381329078475873569162207424500544311424266071658375478376382218530625506974583369172019859779242051312358437676557459255416837854034887940848446662009423448284110712470160330145922 (-1538563134852124183790901/393700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3237491459000690354193361411734342484790270241244071815544503707891386236420105086391816123776069803449959746798497225848027395527684301415710760142669187197138882099588797405124912040262141690036475659369880944184258187258514740384259066586222880 (-758461759154146407730539/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2868121852595998161428746793660862508383246471276045739435824266537670031914596620839971518581517957180628937615091249515740506650384864974123247261204561235522488729143695790022116399735102447769677324526541649604657713161611680987276826745405728 (-190963128982471587007431/49212500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2680930735515624346016858139498217677142831249433211547869579224207956067821526990653702625642565464190602727309977371250769628349880516711849135990704587802872763345750680500891523100081666666481822634669526875138667091723467757677500427032805668 (-95648988181188308966691/24606250000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 480 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2410156083566033339607471713423616705476818520447785685763280254996898254082407240726298709177972097973375403448383997247300782818198488104041544425203677287342991566100120477654964042939863145412988567750265038899638217859947608056238933865206048 (-1533342345252142382994039/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1710213149918477884136016047183060474428501069687772901836963149280178223923642324727137420071786613300095249197334426300909655395504642500211575548472873543991843111955094446431634808767828533748920432438366431613228644578813171555170212608749698 (-7673125251670552936922427/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2517962639490844112635080654979789784329162677146541166522105036646181886196973254607780833006229260529890134266540486731235155640924529452529112017012350713574102681187439803100218997576356260801522826418991056801985443758789772056670161698566432 (-1532901561595382445600873/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1861548920812030949302137060049569619382862143437502580027033490999181397069834019323444884632567312737496791561923655265872490168308508726420148689581283306821020697277647899445066176054960921578200962343853352509805874254259782632234305034727712 (-7672086295477119251919111/1968500000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 480 39 4 :=
  .leaf (decodeClippedLeaf 16 1283695065347475060299163747444032130321681003155304664167652060873940798152356842458232993822768969466083072764882104833180770876804835224708908252435536393631624030292697927559321331125229268607356563864996770362913929324000570964022691073826946 (-7673599409136795101894703/1968500000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 480 39 4 :=
  .split 2 false packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 480 39 4 :=
  .split 2 true packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree40 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 480 39 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3085050204245573593732759533881862365211464497655846844917838158778036058441315762615510098904009596333865324113286137326280987421641376356491148456712490039354760927451061194356323677123985431982489795836631367551250359334435485137197810940727565 (-770970424046390471065713/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2477127745150819687064507863636108567325915864577215660648462802157434620894239736146433511291885571952350265537798486737581311715253362438624573304439397764498843876521969425545345590513873763764907788938141726432722646590998817183049924961980685 (-30191708537932092340971/7874000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2527879591862282371069005560292599536849978959398066929362577177836487662104782462218462236069649394765386937386075877205760246200311038893819114960129675110542840915135046127549174014530969133055207439931751719166371630691940167751578390442524803 (-3767987937969807863762229/984250000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 480 39 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2977224451732337165919841131180972221216165656539975071465687252186797830104121273874766403609450640955080247048335211127515914735780437229042696170232731973396135621368536622980737905356442647022923148796272987384922645291347084858902582905098533 (-760246225690530735517401/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2627073182941253579182352878815299188914108760578966141269557349136918468044631529407991701521148868675747904530352372432461717393087347139312073753390505209054282612875246147163416858553101984885953370262418796777334271703024883555036814527303809 (-1540732246318496069962233/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2308078602291772551068006792406548062319287354953542674757460765309200582570883967016230723066839881340063328909249836375285784662615278632849956909814628464464970515617916911325548773762331699640591150325280442270314615353926902032866842218418448 (-1524072585775229626419849/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2088245574995667670793995118366936012152590485046203373915960583757437023205791580805652704690025310562031142097744678667258776002921077606764645584951001750915683870981888391533943785575581285741531959588010709898652011386405879917046158162743568 (-307488735484631465884179/78740000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 480 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2201597236094702388904788409960580467021863879530454327446094777325589326797037839184745400718343686245178200429801611489193257908340672589067204870093270686120375695243573911280014120668440529204728282568366637059139964729750651316402652367638800 (-1536364216850847793968939/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2317300830909484898273302627564640140663511431139684120490251257084264447675121305450713701382359803043052504724850779421102401086407939525931451906617089129529337989847463395029084279032444426958287832408093143688770855455635036781607297199124773 (-3794749886751474158195577/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1571943900291712418713858972679382894329223542652777704400301430224990358905210018310380352080585120854001345679645757513076018891496369980300042663378883309870760460572052045106223912338129120602425093188961153256856595006663164334434514806964518 (-767442281815309892253609/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1329658313959669176813684701346241947988898673855535480499260031572594436527082997225025233502658752672298846431094721741816832544862500373431032047264342747589263600362654075854831545495825894582274358851294894235677127888678218121174285892014352 (-297828079001055296605179/78740000000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 480 39 4 :=
  .split 2 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 480 39 4 :=
  .split 0 true packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 480 39 4 :=
  .split 1 true packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 480 39 4 :=
  .split 1 false packedTree23 packedTree62

private theorem packedTree63OK : packedTree63.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 480 39 4 :=
  .split 0 false packedTree20 packedTree63

private theorem packedTree64OK : packedTree64.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree63OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree64 from rfl]
  exact packedTree64OK

private theorem numeric310Signed323TailsG1S3Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG1S3Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG1S3Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 1 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 1≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG1S3Grouped4Support16

#print axioms solution
