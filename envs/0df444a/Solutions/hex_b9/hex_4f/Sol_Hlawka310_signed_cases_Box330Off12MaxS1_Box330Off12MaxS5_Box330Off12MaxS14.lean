-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off12MaxS1_Box330Off12MaxS5_Box330Off12MaxS14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:20:05.857375+00:00
-- url     : https://prove2.me/submissions/b4197d3d-436b-4ec1-b2b9-8374d3983e2e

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

private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]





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

private theorem supportGridValid310SharedP249D80N128 : supportGrid310SharedP249D80N128.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[927345532054188820378687080036274201227004954892233795670910798586982537705516607419216826322520150288812873561626847443092737731444581803847249370320782772493899033163991587687008879674902549196336882324925327188021026184226581462137492105708363899249834551666597379542050807457002998840920652643995163387323464026757387402966898576963899737184572578011492099751635271266175270558274298699073823390435333920117049,
  915924044917541632076586384975681228723888988400866309698679721307023154263862738485470461166325412976289594877394644982627576323594111292258677279826403476253734859644165053853168657687688809148317207628926607172012845252388378118373772162513279970838884971791121190627688485519928892448297504235413507007818108077377172021382406002130601554113854083123920511714419364811868023134160519090103053561910557955488236,
  977997337603798702362925317485495858362485397168836453982631279354411578615167500343094434937381432653409954724765116149897989716954483312589732155677135988541863871611612117776003904000197510299887010270244533231968471717691351189973487310449210670649065500024751922785940126778729811743460715741738429850958985772221436078685496426239250522648204327057284081060932232471159200672405481137292332794534379804737433,
  384993393940716502124107298878597597314814533592142221804334387698424275185787991648385932195437878966883189403835941520551260766070909808198784843112745133331410298816671021382540280811565182427639699923064285921701384812060695599166730866099149440029740978378034545661497373886347520666132078745419432942315410229829454286353852399835289596868801296988516624800816432020590851910156781853040668804372472437701100,
  60866675226240960603438684791898157264108273130784117974533997520866131370046504671971068845510428674692372046297717323802079877567659394055831873794554141916518521785776580777821828933651855255472998243781792466549040320873047592809260173606314867117079902661402355491813403746093412320125629304815778899777859070957599506029569329751054974803014775803145955698]

private def model_packet1 : ClippedChartReplay 128 78 9 1 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000027/2500000000000:ℚ),(25193/6250000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(498343085101/500000000000:ℚ),(381769/12500000:ℚ),(402661/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(498343085101/500000000000:ℚ),(402661/100000000:ℚ),(381769/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(25193/6250000:ℚ),(86431/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9966861705697/10000000000000:ℚ),(1726799/100000000:ℚ),(381769/12500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933798411329/10000000000000:ℚ),(1525469/50000000:ℚ),(1525469/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966861705697/10000000000000:ℚ),(381769/12500000:ℚ),(1726799/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(86431/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 78 9 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280644946984297659033355184430540246962305668325065794215053646215010577639995989387426353489584884783402012601644711116325652957484181669835371782934837718231776342384138567136591687293516762248442818712309256308330043740078283236751143013531904 (-227406073772665574897419/60183593750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279510889639011882303178073688738330169280540383968049778739365983578528438259033751277495212957374125557322611466661859230713845365300190478102072779846398839666228731808733692105063246996433721828166404840127294610900139544194157461125829574912 (-1818619727218697040017801/481468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279568765920534786042673661148778669411056995403124488173954956978535910968109965636227938879581843496588431094332843738959215154390712159782154819430264620606683481093571362413539555398435520309276220486379608753505055404161637265955202804564224 (-454662949540163600074029/120367187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278753731390771961364408575792942839982942178563420685361092315281469902019486766906397469913711362657053455992473988724096140276104521752918940134581332999048592800287674444906168455246055196857599294917487747450760272204584391732818308399448320 (-454549953285566407455279/120367187500000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280410941352794186395996725782898132091960395172165730922467758532486198660587216454544306294766526664323955743897487239538573843995724938693849624194290078501056068814575909035534004802865960600085533272173062493668918544322456061693473107771522 (-909559401347701090548153/240734375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279927927057312101689690766155559960322992406963242490882785844685132709513680998311559029134796008831920538279771021437912433458932449243616960205556275854218144600915270288374487554037395495735013467589308558732202522007492897635991889389129858 (-45471273521778494467983/12036718750000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3271204861832536621582863454629510727010741091575211956284247123137522892190018980276930948948901883228591199430795149698822380882373048717739599120909705298195483808735345996790194593688773038209476136127520587707415009757298837496306818001322113 (-7256054622776768733770031/1925875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279269929476830004725740480686365507095196976398289385554802699177969661440188427835371817625456201054206013319686750638910046323482428713765587777425345559089138446263702370082802168436419620644845896359933790552341055691281331494066170251026560 (-909243048508522604139771/240734375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278683248394461953553003929949464670489085920619467934904469544550873566322092559420300234285425486354852665806321113559358008903681028616958471203172593732266583376960343484635006367689222452728676765880290437666903679707562981348992425608790144 (-363632147909719932403163/96293750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280424642038698766538304039844571937621005956211567056681355567408983014171872335546175956395632984412420811664367568302090474812620833458109471271024263266034508458523047821590356946875708955514160765454769190899267405825457311322948085569331330 (-7276505655432473293166687/1925875000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3280532137724497943745541687463901516655011326091023969311330431858237461419139494325666317323901948033604824987954209382177212958071192383163686797905537819335102552173025153160983232370306535282132291476516614130860354959547126616886499127455872 (-90959299303607153328447/24073437500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279927927057312101689615579607923312755764188288495136520657220191632564774062908640468108014950168308576853538538242154110874676885399296392900692166822081348540531982371331448805637462636920863358034490489066761330373651416985008856440241766530 (-7275404067992694771079947/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3273634233075271503523653562558058022791863807759903409681554316273939815992133959750725216189324609200682121543218621547336004530652396881765843833170094540761095616973064184378006232947957961536371978458745451149328027981011050185804451618046215 (-7261443359073016657743511/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3280543780702824160845687289670379931691644795268657609653370894884257364539343044627176012297300560964938131501585303281420085056053100136754239898009576325540898086751648831765333357230769588667744687963322780894686560532132302508773733785223432 (-7276769905512999189631771/1925875000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤78) (j : Fin n) :
    Fin 78 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough78 : ∀ j : Fin 14,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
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
  by_cases h78 : j.val<78
  · let offset : Fin 14 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough78 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 78 9 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280644946984297659033355184430540246962305668325065794215053646215010577639995989387426353489584884783402012601644711116325652957484181669835371782934837718231776342384138567136591687293516762248442818712309256308330043740078283236751143013531904 (-227406073772665574897419/60183593750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279510889639011882303178073688738330169280540383968049778739365983578528438259033751277495212957374125557322611466661859230713845365300190478102072779846398839666228731808733692105063246996433721828166404840127294610900139544194157461125829574912 (-1818619727218697040017801/481468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279568765920534786042673661148778669411056995403124488173954956978535910968109965636227938879581843496588431094332843738959215154390712159782154819430264620606683481093571362413539555398435520309276220486379608753505055404161637265955202804564224 (-454662949540163600074029/120367187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278753731390771961364408575792942839982942178563420685361092315281469902019486766906397469913711362657053455992473988724096140276104521752918940134581332999048592800287674444906168455246055196857599294917487747450760272204584391732818308399448320 (-454549953285566407455279/120367187500000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 78 9 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3280410941352794186395996725782898132091960395172165730922467758532486198660587216454544306294766526664323955743897487239538573843995724938693849624194290078501056068814575909035534004802865960600085533272173062493668918544322456061693473107771522 (-909559401347701090548153/240734375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279927927057312101689690766155559960322992406963242490882785844685132709513680998311559029134796008831920538279771021437912433458932449243616960205556275854218144600915270288374487554037395495735013467589308558732202522007492897635991889389129858 (-45471273521778494467983/12036718750000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 78 9 1 :=
  .split 0 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 78 9 1 :=
  .leaf (decodeClippedLeaf 16 3271204861832536621582863454629510727010741091575211956284247123137522892190018980276930948948901883228591199430795149698822380882373048717739599120909705298195483808735345996790194593688773038209476136127520587707415009757298837496306818001322113 (-7256054622776768733770031/1925875000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 78 9 1 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 78 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279269929476830004725740480686365507095196976398289385554802699177969661440188427835371817625456201054206013319686750638910046323482428713765587777425345559089138446263702370082802168436419620644845896359933790552341055691281331494066170251026560 (-909243048508522604139771/240734375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278683248394461953553003929949464670489085920619467934904469544550873566322092559420300234285425486354852665806321113559358008903681028616958471203172593732266583376960343484635006367689222452728676765880290437666903679707562981348992425608790144 (-363632147909719932403163/96293750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280424642038698766538304039844571937621005956211567056681355567408983014171872335546175956395632984412420811664367568302090474812620833458109471271024263266034508458523047821590356946875708955514160765454769190899267405825457311322948085569331330 (-7276505655432473293166687/1925875000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 78 9 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3280532137724497943745541687463901516655011326091023969311330431858237461419139494325666317323901948033604824987954209382177212958071192383163686797905537819335102552173025153160983232370306535282132291476516614130860354959547126616886499127455872 (-90959299303607153328447/24073437500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279927927057312101689615579607923312755764188288495136520657220191632564774062908640468108014950168308576853538538242154110874676885399296392900692166822081348540531982371331448805637462636920863358034490489066761330373651416985008856440241766530 (-7275404067992694771079947/1925875000000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 78 9 1 :=
  .split 2 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 78 9 1 :=
  .leaf (decodeClippedLeaf 16 3273634233075271503523653562558058022791863807759903409681554316273939815992133959750725216189324609200682121543218621547336004530652396881765843833170094540761095616973064184378006232947957961536371978458745451149328027981011050185804451618046215 (-7261443359073016657743511/1925875000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 78 9 1 :=
  .split 1 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 78 9 1 :=
  .split 0 false packedTree4_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 78 9 1 :=
  .leaf (decodeClippedLeaf 16 3280543780702824160845687289670379931691644795268657609653370894884257364539343044627176012297300560964938131501585303281420085056053100136754239898009576325540898086751648831765333357230769588667744687963322780894686560532132302508773733785223432 (-7276769905512999189631771/1925875000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 78 9 1 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree12_packet1 from rfl]
  exact packedTree12OK_packet1

private theorem numeric310Signed330BoxG11S1Grouped4Support16 (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG11S1Grouped4Support16 (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG11S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP251D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114883984392, 10114883984395), (10230185370998, 10230185371001), (10345902448039, 10345902448042),
  (10462033523797, 10462033523800), (10578576926225, 10578576926228), (10695531002572, 10695531002575), (10812894119018, 10812894119021),
  (10930664660319, 10930664660322), (11048841029462, 11048841029465), (11167421647322, 11167421647325), (11286404952338, 11286404952341),
  (11405789400193, 11405789400196), (11525573463497, 11525573463500), (11645755631488, 11645755631491), (11766334409730, 11766334409733),
  (11887308319827, 11887308319830), (12008675899138, 12008675899141), (12130435700504, 12130435700507), (12252586291977, 12252586291980),
  (12375126256557, 12375126256560), (12498054191940, 12498054191943), (12621368710262, 12621368710265), (12745068437859, 12745068437862),
  (12869152015026, 12869152015029), (12993618095787, 12993618095790), (13118465347665, 13118465347668), (13243692451460, 13243692451463),
  (13369298101033, 13369298101036), (13495281003092, 13495281003095), (13621639876986, 13621639876989), (13748373454501, 13748373454504),
  (13875480479663, 13875480479666), (14002959708542, 14002959708545), (14130809909064, 14130809909067), (14259029860824, 14259029860827),
  (14387618354906, 14387618354909), (14516574193705, 14516574193708), (14645896190752, 14645896190755), (14775583170545, 14775583170548),
  (14905633968381, 14905633968384), (15036047430196, 15036047430199), (15166822412403, 15166822412406), (15297957781735, 15297957781738),
  (15429452415095, 15429452415098), (15561305199402, 15561305199405), (15693515031449, 15693515031452), (15826080817755, 15826080817758),
  (15959001474425, 15959001474428), (16092275927015, 16092275927018), (16225903110392, 16225903110395), (16359881968605, 16359881968608),
  (16494211454751, 16494211454754), (16628890530854, 16628890530857), (16763918167731, 16763918167734), (16899293344879, 16899293344882),
  (17035015050348, 17035015050351), (17171082280625, 17171082280628), (17307494040521, 17307494040524), (17444249343051, 17444249343054),
  (17581347209332, 17581347209335), (17718786668465, 17718786668468), (17856566757433, 17856566757436), (17994686520996, 17994686520999),
  (18133145011583, 18133145011586), (18271941289197, 18271941289200), (18411074421310, 18411074421313), (18550543482770, 18550543482773),
  (18690347555702, 18690347555705), (18830485729415, 18830485729418), (18970957100309, 18970957100312), (19111760771784, 19111760771787),
  (19252895854154, 19252895854157), (19394361464554, 19394361464557), (19536156726859, 19536156726862), (19678280771595, 19678280771598),
  (19820732735859, 19820732735862), (19963511763237, 19963511763240), (20106617003723, 20106617003726), (20250047613640, 20250047613643),
  (20393802755563, 20393802755566), (20537881598243, 20537881598246), (20682283316530, 20682283316533), (20827007091304, 20827007091307),
  (20972052109397, 20972052109400), (21117417563526, 21117417563529), (21263102652221, 21263102652224), (21409106579757, 21409106579760),
  (21555428556084, 21555428556087), (21702067796766, 21702067796769), (21849023522907, 21849023522910), (21996294961095, 21996294961098),
  (22143881343333, 22143881343336), (22291781906979, 22291781906982), (22439995894684, 22439995894687), (22588522554330, 22588522554333),
  (22737361138974, 22737361138977), (22886510906787, 22886510906790), (23035971120996, 23035971120999), (23185741049830, 23185741049833),
  (23335819966460, 23335819966463), (23486207148948, 23486207148951), (23636901880191, 23636901880194), (23787903447866, 23787903447869),
  (23939211144384, 23939211144387), (24090824266829, 24090824266832), (24242742116914, 24242742116917), (24394964000930, 24394964000933),
  (24547489229692, 24547489229695), (24700317118498, 24700317118501), (24853446987074, 24853446987077), (25006878159531, 25006878159534),
  (25160609964316, 25160609964319), (25314641734168, 25314641734171), (25468972806074, 25468972806077), (25623602521220, 25623602521223),
  (25778530224952, 25778530224955), (25933755266730, 25933755266733), (26089277000086, 26089277000089), (26245094782583, 26245094782586),
  (26401207975772, 26401207975775), (26557615945153, 26557615945156), (26714318060134, 26714318060137), (26871313693990, 26871313693993),
  (27028602223826, 27028602223829), (27186183030540, 27186183030543), (27344055498778, 27344055498781), (27502219016907, 27502219016910),
  (27660672976967, 27660672976970)
]

private def supportGrid310SharedP251D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP251D80N128[i.val]!⟩

private theorem supportGridValid310SharedP251D80N128 : supportGrid310SharedP251D80N128.Valid (251/171:ℚ) (251/171:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[385956870401013919879230947759512480085383429168936032810725645309927880332360228948485386355136741731141095711201723948942706180769913269373774484030239757445276974660322224871301929934950279545337956259242724191750906647699305546692509008638392528917759231202478234938382708651331233713595673225991891480091657102878436682440166116935890060397509808291437221251745969678675882128089147589830101586937480678753034,
  876301912301347461739451215984556732374227017652103161051487262361755861265660010288250858197913917157564096878869424958867329711595450971016498539091630026642531863752347809739411795819926721379008637472563449753797404765445898527622892212107337174256087622668156144658561178278756624084535061180716515261616666505328565284665121538714135300915817591065320136841723782114056491179238884557000640497652369062989404,
  818694731074195917937954290885478440461022979474596346910193223559494762170122391013605319368655934968369997646668265802510997048031756711112838310735839428504765793540808352936469419578639692554304103384553722153133240548163438236686958850561298396177349098016678652274718175700371730607030867367635348275435033565050787356952176177007173331140317368767934794056263427702865664515795347383610441481948298883246272,
  927670770331470817825233658027169626152285335130516702125858981965627847319422542803060874043842792326905032685972068116780561677341403698755619784629039007373060586661675661239227405536666832801725353505383205379456929998621420876070765636474233826413967880739089064224039490359953627570899338611818909719681131364323890404587791051967456281386239186218488397349706867815035070610712156253336674388204413295157180,
  1966560628618253182292398363253492911367317094823224030584278575396171018098123447820153910884037647327930690286880415825904041443066241814187940062495769804134846676567644246686757051764324283698893765147863049106711878485376459692602988314296144577806099994890511414260673030866122970063069067567386986456570934803555030918462254126278]

private def model_packet2 : ClippedChartReplay 128 77 9 1 where
  core := ⟨⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N128 (by decide) (251/171:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(379623/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(733411/25000000:ℚ),(379239/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(379239/100000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(379623/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(165497/10000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9936218249553/10000000000000:ℚ),(2930701/100000000:ℚ),(2930701/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(733411/25000000:ℚ),(165497/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 77 9 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324737088233990520636012061427879561433499664891154371874809106289688736994340287891131761995283541406660948674606912262898856438331573116245346987355498123490555282365607495043355665191727770406940471878833411081923635226046225566445498810626304 (-9912202870438804865599137/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323759364570837661094700276080715903734573141464198158593217730090050635028861869781362856997716978485707773075038212873010598761874656135588296471254570830182192952762130079816059994844406171440505278543183950361102509288013691608230820910592256 (-4954643946031891719653733/1294250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323930701285444930344074565034966585797945251908571199628607510234407380646166124516120613602169813934925657947358429299259714535049512348432898678551339175573878542159379847743199012279591702065653133701707775158339086978238158596895178126913792 (-4954899325076074545341379/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323241551575034311414576675978940424452458630224650285020176788360880748079807887523064926492292743188845161284438508931512382043661948278142733516284388817627283110094570349467582212678629647761980736959277742735479687857731071904570140824301824 (-9907744199617427822498553/2588500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3324775455363910998851919649767979150280457238602308285349369870757554738369828843320238557297736460938129137266087629303357612465035810562173264254754690876743983160889202147991032123250286893194006686761816252073484960983670365158286440129765506 (-9912317285605494597791087/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324345420526853120830033983325024691597561877232262203696610200186391422676109158411055157220049437646199341823565266633510145666115247310525754418639129588196562529685941743343199177422220748071391856587469162792157150221356598117102546920833154 (-9911035267644612248525913/2588500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3315146686241244151543002887920771882487555130874809832663990301697528955246957725364983394272058277114648476377698394083382081253666931494922545278376049956969669962406277927184702928902907999228797819976274516559187312880721147980953163703120132 (-9883610633521829283206217/2588500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323575395094512186249796201387451664274004402366117000534490473761030299383943643071586632805843465125250945565265748570100516299027523798781688670465519479400138120777413338053856892734533173855929983526213350317906683540976307548306282397819008 (-1981747872095920090964769/517700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323122595239429452674416092511830698810004390628517216053755002240979210932308406736494018986100506077076794671049848946958726224390078932464331581457297272438038581415530595864730611996596289220196455470594687132261408257326190835970945890128000 (-9907389475638873625748553/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324785535526354209288097636069462736216495923654621671997039597783296528448733658466105213266181555645484869174830217273483197356088580543913019022124156427479132647702584064407854124053554042395441633774890589270148435313120702978930158194262144 (-4956173676176093286347483/1294250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3324979871681369097856817002363796660242730975946002807707094912224823825054441849263931056183179430175131001470163495574314784727856955738552868431346560697598887814279411595474748550466291768403035829128227235385260104692927336657110462072819840 (-9912926730048208648175913/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324345420526853120830033983325024691597561877232262203696610200186391422676109158411055157220049437646199341823565266633510145666115247310525754418639129589031085438601211727497783314852146343745753504415100026830801361680216304019453252207874176 (-9911035269397602625063413/2588500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3315189299020978746771263969658122702425937556830959972625719474731872861193307314526380076234318526486997388783644157082629092925890204387089045827624858681528394145671579611046908132849567336394975756141867412341285264097579442318483536453132416 (-4941868806987950594806239/1294250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3325221170453658520357950352713424446196135629036440857270637810892846965589700159200807683214682175945623971309547225272859185557602711671535053710946588049085923155281192568562433208138893485403891811426754037280748551207370107898466383209296136 (-4956823103129163913731239/1294250000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (501/160:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤77) (j : Fin n) :
    Fin 77 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem supportThrough77 : ∀ j : Fin 13,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet2 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet2 offset
    rwa [atIndex] at valid
  by_cases h77 : j.val<77
  · let offset : Fin 13 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough77 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 77 9 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324737088233990520636012061427879561433499664891154371874809106289688736994340287891131761995283541406660948674606912262898856438331573116245346987355498123490555282365607495043355665191727770406940471878833411081923635226046225566445498810626304 (-9912202870438804865599137/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323759364570837661094700276080715903734573141464198158593217730090050635028861869781362856997716978485707773075038212873010598761874656135588296471254570830182192952762130079816059994844406171440505278543183950361102509288013691608230820910592256 (-4954643946031891719653733/1294250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323930701285444930344074565034966585797945251908571199628607510234407380646166124516120613602169813934925657947358429299259714535049512348432898678551339175573878542159379847743199012279591702065653133701707775158339086978238158596895178126913792 (-4954899325076074545341379/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323241551575034311414576675978940424452458630224650285020176788360880748079807887523064926492292743188845161284438508931512382043661948278142733516284388817627283110094570349467582212678629647761980736959277742735479687857731071904570140824301824 (-9907744199617427822498553/2588500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 77 9 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3324775455363910998851919649767979150280457238602308285349369870757554738369828843320238557297736460938129137266087629303357612465035810562173264254754690876743983160889202147991032123250286893194006686761816252073484960983670365158286440129765506 (-9912317285605494597791087/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324345420526853120830033983325024691597561877232262203696610200186391422676109158411055157220049437646199341823565266633510145666115247310525754418639129588196562529685941743343199177422220748071391856587469162792157150221356598117102546920833154 (-9911035267644612248525913/2588500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 77 9 1 :=
  .split 0 true packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 77 9 1 :=
  .leaf (decodeClippedLeaf 16 3315146686241244151543002887920771882487555130874809832663990301697528955246957725364983394272058277114648476377698394083382081253666931494922545278376049956969669962406277927184702928902907999228797819976274516559187312880721147980953163703120132 (-9883610633521829283206217/2588500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 77 9 1 :=
  .split 1 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 77 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323575395094512186249796201387451664274004402366117000534490473761030299383943643071586632805843465125250945565265748570100516299027523798781688670465519479400138120777413338053856892734533173855929983526213350317906683540976307548306282397819008 (-1981747872095920090964769/517700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323122595239429452674416092511830698810004390628517216053755002240979210932308406736494018986100506077076794671049848946958726224390078932464331581457297272438038581415530595864730611996596289220196455470594687132261408257326190835970945890128000 (-9907389475638873625748553/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324785535526354209288097636069462736216495923654621671997039597783296528448733658466105213266181555645484869174830217273483197356088580543913019022124156427479132647702584064407854124053554042395441633774890589270148435313120702978930158194262144 (-4956173676176093286347483/1294250000000000000000000:ℚ) true))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 77 9 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3324979871681369097856817002363796660242730975946002807707094912224823825054441849263931056183179430175131001470163495574314784727856955738552868431346560697598887814279411595474748550466291768403035829128227235385260104692927336657110462072819840 (-9912926730048208648175913/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324345420526853120830033983325024691597561877232262203696610200186391422676109158411055157220049437646199341823565266633510145666115247310525754418639129589031085438601211727497783314852146343745753504415100026830801361680216304019453252207874176 (-9911035269397602625063413/2588500000000000000000000:ℚ) true))

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 77 9 1 :=
  .split 2 false packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 77 9 1 :=
  .leaf (decodeClippedLeaf 16 3315189299020978746771263969658122702425937556830959972625719474731872861193307314526380076234318526486997388783644157082629092925890204387089045827624858681528394145671579611046908132849567336394975756141867412341285264097579442318483536453132416 (-4941868806987950594806239/1294250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 77 9 1 :=
  .split 1 true packedTree7_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 77 9 1 :=
  .split 0 false packedTree4_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 77 9 1 :=
  .leaf (decodeClippedLeaf 16 3325221170453658520357950352713424446196135629036440857270637810892846965589700159200807683214682175945623971309547225272859185557602711671535053710946588049085923155281192568562433208138893485403891811426754037280748551207370107898466383209296136 (-4956823103129163913731239/1294250000000000000000000:ℚ) true)

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 77 9 1 :=
  .split 2 true packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree12_packet2 from rfl]
  exact packedTree12OK_packet2

private theorem numeric310Signed330BoxG11S5Grouped4Support16 (p : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(501/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (501/160:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG11S5Grouped4Support16 (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6161053713/2588500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((589305113/517700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12477779994169/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)=(12477779994169/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14202802679391/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)+(((862511342611/5000000000000:ℚ):ℚ):ℝ)=(14202802679391/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (501/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12477779994169/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(501/160:ℚ)) ⟨12477779994169, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14202802679391/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(501/160:ℚ)) ⟨14202802679391, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG11S5Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet0 : Array ℕ := #[972107606546857381468943354000579420944376247008681557920928317065100101136956557625767984079301114014087011349683939387749059266370519805281744618944165859848522188096164675255819901177554167245240519718757449138188359485345828750034139978056688075397851661859499416030624636089530776277159880280436699853793160214295158309351493471472245400569051552645306573570101110169679935930934987889202538330613846249444019,
  882984331254068823324722143172838310600655426937657974067981274643936261608340960281037433388540137524985838331250652715128197581655595178918394950909672402338294680436680678330589655011619166203310637500819835819478895416872029985956475394528226412926181085955340795863425310587791754083072917602856717147545380742465413705079599417978799366024297815096919385624866318315806081273339731700619664442976022598281298,
  972197801406654962376283066824319030093345145282347367445006695898232198473959062495785901908398924750873593959143781679412443328188257501661909025877288186657373950585806533884489622423976952994684764235943013449824237186614746331297202469128018705719691966439365385272462928370242029831240816307914196726617459585976317711999409095227789666345518385456529410520241488282028323389652428842083108954667377993712036,
  982665009254159669480465452761287199519647842114447427306999610924385484209353606946394422652551090855268919237241960538031935904568115390278368933505035138826169817507060058067314212501340463300078051093753277345927893374775719198466226255579562944051047817964717622121628326810469487327658297871771811111817472628663134272726453860566113935914768231822183129771105041216537384860673228397067609098633962072078855,
  874075690569228482832638717182538544074912115903805191379917993338555927911175955937180630077885441787058004105046249841393927943189108168185733750921779589933908697134681729741097157657123035673144009736705904600198811709462712058573192398701934184363858522990538394656708988681934975760497101035382698961671008947888230490488887071908731527527503929240802520946866440387640299127242543600182639496315186616818590,
  390779942244468356854212519934579262655253452338048440372648271077823767255630021265244419708182170144994763996825785775792437076642378286433216276437765449555291078317201819750470187114221023127508823858590616136245492207378623527750509041554958370898987961173937482835923721581512087583883349553988938271030441736133935293722368321952014155194730768763754583837693936468537049649752330264845350897342618843709804,
  391810520928232001087681678855318987975004953637760822717215202701502398667573717936447749085332769962315073968982388164602893005289100643772038845363881809864181342963817184784814453806146859992740662999093461955248595981074682773999813567392369961514750023528582279616018659292420565800068904447491468945446412062947084693156313787369639002483083166305441332563824702938121397343181483324643045319801321293898812,
  366797441877431900425734396280383434210870523544228698752255207045494360880189530219988502762690261714700841198158561137503298017582781797462159380360301502254969418026915672752790313929244750904720142217752355664125685381463255429384066900111525004046912580565454384324138824743036115720313070074492662005582338731268247861176540254471383643474142368081883537654286991290582815502333800784626553845621054248167629]

private def model_packet0 : ClippedChartReplay 64 128 15 1 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N64 (by decide) (511/351:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(13271/4000000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000709/2500000000000:ℚ),(2277/3125000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(399870544931/400000000000:ℚ),(118137/20000000:ℚ),(165871/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(399870544931/400000000000:ℚ),(118137/20000000:ℚ),(72857/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312297748071/312500000000:ℚ),(295313/50000000:ℚ),(295313/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000709/2500000000000:ℚ),(13271/4000000:ℚ),(2277/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(399870544931/400000000000:ℚ),(165871/50000000:ℚ),(118137/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(49853251571/50000000000:ℚ),(10719/400000:ℚ),(165737/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49853251571/50000000000:ℚ),(165737/50000000:ℚ),(10719/400000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(13271/4000000:ℚ),(752881/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985325161271/5000000000000:ℚ),(300881/20000000:ℚ),(10719/400000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(752881/50000000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(24853392973/25000000000:ℚ),(2677337/100000000:ℚ),(2677337/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985325161271/5000000000000:ℚ),(10719/400000:ℚ),(300881/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(752881/50000000:ℚ),(752881/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 128 15 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421425667781503430919877288232466457519755101868425299440334244197326745787799473111154963945497619722133683920880579689680058278827526466547362734391974978135674397499050747308975966591965793399783267366098089099390891901013957741882459925778688 (-10383706976034376197/2635000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3417955122550777713623623624911738302420927244967813972671668184738655900921973253847070149468750237042858733373655807264634649382028977217390531343835192503782164867670792658031167035375824778771153002563874569282298597910435319887993082116042881 (-207463491260963915701173/52700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3418620830022947895266179131333849245084652217053679195712046827692426684554906537768132838833756112749196252011413214859003663280609128046959071594610014107143440414144493328559298973955201120249642144796429268392691404709366152671641491018170499 (-259379867305160632620861/65875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3422063348755510356927840806075666439926199584007358245218408871632967479726779500221478076792011102313475669715321721891841321539602911305560228185227125385531084344591966386731157813084524000461370262568947025885685002871414729137076599083766020 (-1038564228538248934068427/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421576844171224299970414412535717118696557606586824124816584438235207288703895631111281858042227336864984310699498470199630417968601313755769112241887868668936777471978047234482495978181553447164429724849716995187087197898483834487020209862086916 (-259604144142102611260163/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3413567438819285997560354322947127940578199593564274193785898056849356896815474945718111253108591768513813574398733622972204572882344252962589456739842957937116156872715236874379430925750468669129793336087276561419509798317732046955165152520544386 (-20719716255975725020889/5270000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3421708303033890830830507021060408602150561723322862721351693574242403876182625151884018414311093689621799040160537659095630765077439669319862832769400880051922453813067428660172605868803107085159281507172104565730118762256087781414443732255379712 (-1038456484169242315771019/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421921497167223900011902274135957010576698102855345584317748955654672862284331082465623924802442801742036121129300459851172332732966814225217555690915973509856249022435850268483427527502299231959343928095498569965931244401379244528482270206234880 (-1038521195623610629811219/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421357164351978553806902040934268500418272407001867642357854394579559276978172494517390569300096584949100332420054261175336389343285516806616829083545969818526477272823146230482059821376073296686545769094564214736086566494456422499274815833903360 (-2595874777215826169549/658750000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420655017222809835207748282087583261709705696049245107035448985976031809296739034510775422911759383796779097385677883146540802474769833893550666915578706124570189393127718157323308144164294353847789302784699819386112631085609534342824749661261954 (-5190684158024223493701/1317500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420309140021035329485232520800664971168624093833857250330223640689224126371764643403880340227524193242469183320617384141089971126175039126525025532837764555597523685435614841488509584302502345173838404560755261010469728362492387794161386069319810 (-648769901683879793481/164687500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420509493017198323141397151487059497820932143668317888606932473579675548503589488614685555248315793766374052433143741669092778597806798885521620222831353793840606424788741699547536189711426151102312676278320036789123450329919287463614817147707522 (-1297615852876243844163/329375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420230087584302393008371456785773449220954909375749251154546877534781962845618814298193943508040518975781875223670730951586434680674879764645544524867775962897599216442952853735087785369314867921411090943066161981480189349832944153143217340776578 (-5190039321843031553049/1317500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3409062153192620644961170741291305854079651479118578566751854493274471520284930804958831662818244554546032188805344528024029189794038930944565369326863749914375496048810677900438429888722417771999142093660297440936771744172785419958889030266404993 (-517309248200057499299349/131750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421621280236156024492012245975225137956564639245661185799800751696571529818944952351499922881536292300672867326467851771667406256911768323631346086316934990830349114605258630242327535502078300469799106749707146997128903700547872282666817203474560 (-1038430073937343243571019/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421225158503752390897284517498838455343160742061668840110945325483528007839496365071040744634146015424790872366934187703718471980817503961051120037098817495243045160442073207335699827844392618972548905785270079885741921236156140412208494146191488 (-1038309853746948182811219/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420659653576595089913581630201118895774792317828058584883572173594960704567816135049077244926094995907190868997086363073939705325457113996514915853053325761522788297908370979264252397590895093243745358537524328251808509268759609972102917502861440 (-1038138223063777231873581/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420319402511998525355748899253509565561963673564755494402979015060122200571955462065745328245524039507713019708645697006788480897961315288274165276155090612522646243481013049651587429100254171775394541432224065436338748260559233723198001817641090 (-1038035007055063330946019/263500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421113495308933231696785067892005623845357442018243395825590341471463452556032901301776110354654357716505247156094791568600150135815416729516978195984036481284485371133626873862259420700960193089192014394007900590262415934799838437831145820504192 (-20765519752478898843/5270000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420821431067386851336082201250907201816883495934311618329616732560614328207524523455473031012257684457191678551142806033624821856441236737040328989064735353970222649842045150034976046297090503766981833043179424947999799189626364747514038618058880 (-5190936579874151890299/1317500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420514988919719682290399884604125866402049442472224336389328263300240998152885231625273275266480363650022755582863843435995317230212953379997766036084216420863450107084893326136387107248622324724870022797679382751616103497431132920388017484181632 (-1038094325441094667005819/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420260458306289501159926675061219899680561759605139703734707530353915662092082486747138221864884625927972384345824769110296100491396977072514284132564347623119461912903651091636525414001652221660709872030477203836592360866561780809649527696658560 (-2595042737031649048413/658750000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3410985172089358940754176717346890665566931655964613896738277063998736332688808830702840890496238758278886197352541308047141831019179422230492929073187572831562727582365446755596137115670027777506813800212763305226326685349124529208660621594988813 (-1035202110556804363700051/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422047955019065881947998847487151628729034143224085430579563562177246981895055420455340656444276582258421908274673994561194566150302487001321593384262876765413422229087223537691173808743835832105002440079367898792151942842354876002058984630259982 (-519279793941009975125051/131750000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤128) (j : Fin n) :
    Fin 128 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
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
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 128 15 1 :=
  .leaf (decodeClippedLeaf 16 3421425667781503430919877288232466457519755101868425299440334244197326745787799473111154963945497619722133683920880579689680058278827526466547362734391974978135674397499050747308975966591965793399783267366098089099390891901013957741882459925778688 (-10383706976034376197/2635000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 128 15 1 :=
  .leaf (decodeClippedLeaf 16 3417955122550777713623623624911738302420927244967813972671668184738655900921973253847070149468750237042858733373655807264634649382028977217390531343835192503782164867670792658031167035375824778771153002563874569282298597910435319887993082116042881 (-207463491260963915701173/52700000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 128 15 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3418620830022947895266179131333849245084652217053679195712046827692426684554906537768132838833756112749196252011413214859003663280609128046959071594610014107143440414144493328559298973955201120249642144796429268392691404709366152671641491018170499 (-259379867305160632620861/65875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3422063348755510356927840806075666439926199584007358245218408871632967479726779500221478076792011102313475669715321721891841321539602911305560228185227125385531084344591966386731157813084524000461370262568947025885685002871414729137076599083766020 (-1038564228538248934068427/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421576844171224299970414412535717118696557606586824124816584438235207288703895631111281858042227336864984310699498470199630417968601313755769112241887868668936777471978047234482495978181553447164429724849716995187087197898483834487020209862086916 (-259604144142102611260163/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3413567438819285997560354322947127940578199593564274193785898056849356896815474945718111253108591768513813574398733622972204572882344252962589456739842957937116156872715236874379430925750468669129793336087276561419509798317732046955165152520544386 (-20719716255975725020889/5270000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 128 15 1 :=
  .split 0 false packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 128 15 1 :=
  .split 2 false packedTree0_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 128 15 1 :=
  .leaf (decodeClippedLeaf 16 3421708303033890830830507021060408602150561723322862721351693574242403876182625151884018414311093689621799040160537659095630765077439669319862832769400880051922453813067428660172605868803107085159281507172104565730118762256087781414443732255379712 (-1038456484169242315771019/263500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 128 15 1 :=
  .split 1 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 128 15 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3421921497167223900011902274135957010576698102855345584317748955654672862284331082465623924802442801742036121129300459851172332732966814225217555690915973509856249022435850268483427527502299231959343928095498569965931244401379244528482270206234880 (-1038521195623610629811219/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421357164351978553806902040934268500418272407001867642357854394579559276978172494517390569300096584949100332420054261175336389343285516806616829083545969818526477272823146230482059821376073296686545769094564214736086566494456422499274815833903360 (-2595874777215826169549/658750000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 128 15 1 :=
  .split 2 false packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 128 15 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420655017222809835207748282087583261709705696049245107035448985976031809296739034510775422911759383796779097385677883146540802474769833893550666915578706124570189393127718157323308144164294353847789302784699819386112631085609534342824749661261954 (-5190684158024223493701/1317500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420309140021035329485232520800664971168624093833857250330223640689224126371764643403880340227524193242469183320617384141089971126175039126525025532837764555597523685435614841488509584302502345173838404560755261010469728362492387794161386069319810 (-648769901683879793481/164687500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420509493017198323141397151487059497820932143668317888606932473579675548503589488614685555248315793766374052433143741669092778597806798885521620222831353793840606424788741699547536189711426151102312676278320036789123450329919287463614817147707522 (-1297615852876243844163/329375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420230087584302393008371456785773449220954909375749251154546877534781962845618814298193943508040518975781875223670730951586434680674879764645544524867775962897599216442952853735087785369314867921411090943066161981480189349832944153143217340776578 (-5190039321843031553049/1317500000000000000000:ℚ) true)))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 128 15 1 :=
  .split 0 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 128 15 1 :=
  .leaf (decodeClippedLeaf 16 3409062153192620644961170741291305854079651479118578566751854493274471520284930804958831662818244554546032188805344528024029189794038930944565369326863749914375496048810677900438429888722417771999142093660297440936771744172785419958889030266404993 (-517309248200057499299349/131750000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 128 15 1 :=
  .split 1 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13 : ClippedChartTree 128 15 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421621280236156024492012245975225137956564639245661185799800751696571529818944952351499922881536292300672867326467851771667406256911768323631346086316934990830349114605258630242327535502078300469799106749707146997128903700547872282666817203474560 (-1038430073937343243571019/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421225158503752390897284517498838455343160742061668840110945325483528007839496365071040744634146015424790872366934187703718471980817503961051120037098817495243045160442073207335699827844392618972548905785270079885741921236156140412208494146191488 (-1038309853746948182811219/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420659653576595089913581630201118895774792317828058584883572173594960704567816135049077244926094995907190868997086363073939705325457113996514915853053325761522788297908370979264252397590895093243745358537524328251808509268759609972102917502861440 (-1038138223063777231873581/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420319402511998525355748899253509565561963673564755494402979015060122200571955462065745328245524039507713019708645697006788480897961315288274165276155090612522646243481013049651587429100254171775394541432224065436338748260559233723198001817641090 (-1038035007055063330946019/263500000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 128 15 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421113495308933231696785067892005623845357442018243395825590341471463452556032901301776110354654357716505247156094791568600150135815416729516978195984036481284485371133626873862259420700960193089192014394007900590262415934799838437831145820504192 (-20765519752478898843/5270000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420821431067386851336082201250907201816883495934311618329616732560614328207524523455473031012257684457191678551142806033624821856441236737040328989064735353970222649842045150034976046297090503766981833043179424947999799189626364747514038618058880 (-5190936579874151890299/1317500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420514988919719682290399884604125866402049442472224336389328263300240998152885231625273275266480363650022755582863843435995317230212953379997766036084216420863450107084893326136387107248622324724870022797679382751616103497431132920388017484181632 (-1038094325441094667005819/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420260458306289501159926675061219899680561759605139703734707530353915662092082486747138221864884625927972384345824769110296100491396977072514284132564347623119461912903651091636525414001652221660709872030477203836592360866561780809649527696658560 (-2595042737031649048413/658750000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 128 15 1 :=
  .split 2 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 128 15 1 :=
  .leaf (decodeClippedLeaf 16 3410985172089358940754176717346890665566931655964613896738277063998736332688808830702840890496238758278886197352541308047141831019179422230492929073187572831562727582365446755596137115670027777506813800212763305226326685349124529208660621594988813 (-1035202110556804363700051/263500000000000000000000:ℚ) true)

private theorem packedTree16OK : packedTree16.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 128 15 1 :=
  .split 1 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 128 15 1 :=
  .split 0 false packedTree12_packet0 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 128 15 1 :=
  .leaf (decodeClippedLeaf 16 3422047955019065881947998847487151628729034143224085430579563562177246981895055420455340656444276582258421908274673994561194566150302487001321593384262876765413422229087223537691173808743835832105002440079367898792151942842354876002058984630259982 (-519279793941009975125051/131750000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 128 15 1 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Signed330BoxG11S14Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (51/16:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG11S14Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG11S14Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(-401/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 1 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1740731983/1540700000:ℚ):ℝ) ((18513794583/7703500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((589305113/517700000:ℚ):ℝ) ((6161053713/2588500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 1 2+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG11S1Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG11S5Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG11S14Grouped4Support16⟩

#print axioms solution
