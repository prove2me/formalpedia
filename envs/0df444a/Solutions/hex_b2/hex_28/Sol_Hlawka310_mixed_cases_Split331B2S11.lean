-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:46:05.757768+00:00
-- url     : https://prove2.me/submissions/78951a67-3f4f-4a0a-b6ec-08e4815c1f97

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
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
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

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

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

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

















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


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
private theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
private theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl




















end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction





end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate








end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000


private theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

private theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

private theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]








end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem signedNormPower_strictMono {p : ℝ} (hp : 2<p) :
    StrictMono (signedNormPower p) := by
  intro x y hxy
  have exponent : 0<p-1 := by linarith only [hp]
  by_cases hx : 0≤x
  · rw [signedNormPower_of_nonneg hp hx,signedNormPower_of_nonneg hp (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy exponent
  · by_cases hy : y≤0
    · rw [signedNormPower_of_nonpos hp (hxy.le.trans hy),signedNormPower_of_nonpos hp hy]
      exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg hxy) exponent)
    · have hx' := lt_of_not_ge hx
      have hy' := lt_of_not_ge hy
      rw [signedNormPower_of_nonpos hp hx'.le,signedNormPower_of_nonneg hp hy'.le]
      exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx') _)).trans
        (Real.rpow_pos_of_pos hy' _)

noncomputable def signedColumnGap (p a s : ℝ) : ℝ :=
  |a+s|^p-|s-a|^p

private theorem signedColumnGap_strictMono {p a : ℝ} (hp : 2<p) (ha : 0<a) :
    StrictMono (signedColumnGap p a) := by
  have hp₁ : 1<p := by linarith only [hp]
  apply strictMono_of_hasDerivAt_pos (f' := fun s => p*(signedNormPower p (a+s)-signedNormPower p (s-a)))
  · intro s
    have h₁ : HasDerivAt (fun x : ℝ => |a+x|^p) (p*signedNormPower p (a+s)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (a+s) hp₁).comp s ((hasDerivAt_id s).const_add a)
    have h₂ : HasDerivAt (fun x : ℝ => |x-a|^p) (p*signedNormPower p (s-a)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (s-a) hp₁).comp s ((hasDerivAt_id s).sub_const a)
    have hEq : signedColumnGap p a = (fun x : ℝ => |a+x|^p)-(fun x : ℝ => |x-a|^p) := by
      funext x
      rfl
    rw [hEq,mul_sub]
    exact h₁.sub h₂
  · intro s
    have hx := signedNormPower_strictMono hp (show s-a<a+s by linarith only [ha])
    exact mul_pos (by linarith only [hp]) (sub_pos.mpr hx)

/-- The minority flip exchanges a strictly larger power at the total, and a bounded power at the partner. -/
private theorem signedColumnGap_swap_bounds {p a b c : ℝ} (hp : 2<p) (ha : 0<a)
    (hb : 0≤b) (hc : 0≤c) (hbc : 0<b+c) :
    let δ := signedColumnGap p (a/2) ((b+c)/2)
    let ε := signedColumnGap p (a/2) (|b-c|/2)
    0<δ ∧ 0≤ε ∧ ε≤δ := by
  have mono := signedColumnGap_strictMono hp (show 0<a/2 by positivity)
  have zero : signedColumnGap p (a/2) 0=0 := by
    simp [signedColumnGap]
  have hb' : |b-c|/2≤(b+c)/2 := by
    have H : |b-c|≤b+c := abs_le.mpr ⟨by linarith only [hb],by linarith only [hc]⟩
    linarith only [H]
  exact ⟨zero ▸ mono (show 0<(b+c)/2 by positivity),
    zero ▸ mono.monotone (show 0≤|b-c|/2 by positivity),mono.monotone hb'⟩

private theorem rpow_root_tangent {p n u : ℝ} (hp : 1<p) (hn : 0<n) (hu : 0≤n^p+u) :
    (n^p+u)^(1/p:ℝ)≤n+(1/p)*n^(1-p)*u := by
  have hP : 0<p := zero_lt_one.trans hp
  have hN := Real.rpow_pos_of_pos hn p
  have hs : -1≤u/n^p := (le_div_iff₀ hN).mpr (by linarith only [hu])
  have he : n^p+u=n^p*(1+u/n^p) := by field_simp [hN.ne']
  have hRoot : (n^p)^(1/p:ℝ)=n := by
    rw [←Real.rpow_mul hn.le]
    have c : p*(1/p)=1 := by field_simp [hP.ne']
    rw [c,Real.rpow_one]
  have hBern := rpow_one_add_le_one_add_mul_self hs (one_div_nonneg.mpr hP.le)
    ((div_le_iff₀ hP).mpr (by linarith only [hp]))
  rw [he,Real.mul_rpow hN.le (by linarith only [hs]),hRoot,Real.rpow_sub hn 1 p,Real.rpow_one]
  calc
    _ ≤ n*(1+(1/p)*(u/n^p)) := mul_le_mul_of_nonneg_left hBern hn.le
    _ = _ := by ring

/-- A minimum under a single minority sign flip supplies the receiving row's reciprocal norm cut. -/
private theorem mixed_receiver_inverse_power {p C T I J H δ ε : ℝ} (hp : 1<p) (hC : 1<C)
    (hT : 0<T) (hI : 0<I) (hJ : 0<J) (hH : 0<H) (hIT : I≤T)
    (hδ : 0<δ) (hε : 0≤ε) (hεδ : ε≤δ)
    (hI' : 0≤I^p-δ) (hH' : 0≤H^p-ε)
    (hFlip : C*(I+J+H)+T≤
      C*((I^p-δ)^(1/p:ℝ)+(J^p+ε)^(1/p:ℝ)+(H^p-ε)^(1/p:ℝ))+(T^p+δ)^(1/p:ℝ)) :
    H^(1-p)+((C-1)/C)*I^(1-p)≤J^(1-p) := by
  have cPos := zero_lt_one.trans hC
  have pPos := zero_lt_one.trans hp
  have e := rpow_root_tangent hp hI (show 0≤I^p+(-δ) by simpa only [←sub_eq_add_neg] using hI')
  rw [←sub_eq_add_neg] at e
  have f := rpow_root_tangent hp hJ (add_nonneg (Real.rpow_nonneg hJ.le _) hε)
  have g := rpow_root_tangent hp hH (show 0≤H^p+(-ε) by simpa only [←sub_eq_add_neg] using hH')
  rw [←sub_eq_add_neg] at g
  have t := rpow_root_tangent hp hT (add_nonneg (Real.rpow_nonneg hT.le _) hδ.le)
  have combined := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e f) g) cPos.le) t
  have drop := hFlip.trans combined
  have hChange : 0≤(1/p)*((T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε) := by
    linarith only [drop]
  have hChange' : 0≤(T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε :=
    nonneg_of_mul_nonneg_right hChange (one_div_pos.mpr pPos)
  have hIT' : T^(1-p)≤I^(1-p) := Real.rpow_le_rpow_of_nonpos hI hIT (by linarith only [hp])
  have lower : (C-1)*I^(1-p)*δ≤C*(J^(1-p)-H^(1-p))*ε := by
    have h := mul_le_mul_of_nonneg_right hIT' hδ.le
    linarith only [h,hChange']
  have hLeft : 0<(C-1)*I^(1-p)*δ :=
    mul_pos (mul_pos (sub_pos.mpr hC) (Real.rpow_pos_of_pos hI _)) hδ
  have hDiff : 0≤C*(J^(1-p)-H^(1-p)) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le hε)) (hLeft.trans_le lower)
  have e' := mul_le_mul_of_nonneg_left hεδ hDiff
  have target := le_of_mul_le_mul_right (lower.trans e') hδ
  have result : ((C-1)/C)*I^(1-p)≤J^(1-p)-H^(1-p) := by
    apply le_of_mul_le_mul_left ?_ cPos
    calc
      _ = (C-1)*I^(1-p) := by field_simp [cPos.ne']
      _ ≤ _ := target
  linarith only [result]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000










private noncomputable def pairOrbitFlipRow (P : PairSignMatrix) (i : Fin 3) : PairSignMatrix :=
  fun j => if j=i then -P j else P j

private theorem pairOrbitFlipRow_sameAbs (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitSameAbs (pairOrbitFlipRow P i) P := by
  intro j k
  by_cases h : j=i
  · simp [pairOrbitFlipRow,h]
  · simp [pairOrbitFlipRow,h]

private theorem pairOrbitFlipRow_cost (p C : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitCost p C (pairOrbitFlipRow P i)-pairOrbitCost p C P =
      (C-1)*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)) := by
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have total : pairOrbitTotal (pairOrbitFlipRow P i)=pairOrbitRow P i := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row0 : pairOrbitRow (pairOrbitFlipRow P i) 0=
      if i=0 then pairOrbitTotal P else if i=1 then -pairOrbitRow P 2 else -pairOrbitRow P 1 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row1 : pairOrbitRow (pairOrbitFlipRow P i) 1=
      if i=0 then -pairOrbitRow P 2 else if i=1 then pairOrbitTotal P else -pairOrbitRow P 0 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row2 : pairOrbitRow (pairOrbitFlipRow P i) 2=
      if i=0 then -pairOrbitRow P 1 else if i=1 then -pairOrbitRow P 0 else pairOrbitTotal P := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  unfold pairOrbitCost
  rw [total,row0,row1,row2]
  rcases iCases with rfl | rfl | rfl <;> norm_num [lpNorm_neg,Fin.ext_iff] <;> ring

private theorem pair_orbit_minimum_total_largest {p C : ℝ} (hC : 1<C) {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (i : Fin 3) : lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  have h := sub_nonneg.mpr (minimal _ (pairOrbitFlipRow_sameAbs P i))
  rw [pairOrbitFlipRow_cost] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hC))





end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring





end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1



end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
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

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl










end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem smallRow310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} (i : Fin 3)
    (h : (19/500:ℝ)*lpNorm p (pair X i)≤lpNorm p (X i)) :
    (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]
  exact sub_nonpos.mpr h


private theorem receiver310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} {a b : ℚ}
    (receiver larger minority : Fin 3)
    (h : lpNorm p (X receiver)≤(a:ℝ)*lpNorm p (X larger)+(b:ℝ)*lpNorm p (X minority)) :
    (receiver310Rule a b receiver larger minority).eval (chartPoint p X)≤
      (receiver310Rule a b receiver larger minority).bound := by
  simp only [receiver310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,Rat.cast_zero]
  linarith only [h]


private theorem smallRow310Rule.zero_lt_from_cut {p K : ℝ}
    (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤(401523/500000)*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hFail : hlawkaDeficit p K x y z<0)
    (cut : SmallRowCutAt p K) :
    (19/500:ℝ)*lpNorm p (y+z)<lpNorm p x := by
  by_contra! h
  exact (not_lt_of_ge (cut x y z hPair hyMax hzMax hCap h).le) hFail

private theorem smallRow310Rule.sound_of_cut {p K : ℝ} {X : Matrix3}
    (hPair : ∀ i,pair X i≠0) (hMaximum : ∀ i,lpNorm p (X i)≤lpNorm p (total X))
    (hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)))
    (hFail : tripleDeficit p K X<0)
    (cut : SmallRowCutAt p K)
    (i : Fin 3) : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  apply smallRow310Rule.sound_of_norm_compare
  have normCompare (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
      (s : x+y+z=total X) (hY : lpNorm p y≤lpNorm p (total X)) (hZ : lpNorm p z≤lpNorm p (total X))
      (hNorm : lpNorm p x+lpNorm p y+lpNorm p z=∑ i,lpNorm p (X i))
      (hDel : hlawkaDeficit p K x y z=tripleDeficit p K X) :
      (19/500:ℝ)*lpNorm p (y+z)≤lpNorm p x :=
    (smallRow310Rule.zero_lt_from_cut x y z hPair
      (by rwa [s]) (by rwa [s]) (by rwa [s,hNorm]) (by rwa [hDel]) cut).le
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases iCases with rfl | rfl | rfl
  · rw [pair0]
    exact normCompare (X 0) (X 1) (X 2) (by simpa only [pair0] using hPair 0)
      (total_eq X).symm (hMaximum 1) (hMaximum 2) (by rw [Fin.sum_univ_three]) rfl
  · rw [pair1]
    exact normCompare (X 1) (X 0) (X 2) (by simpa only [pair1] using hPair 1)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 2) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])
  · rw [pair2]
    exact normCompare (X 2) (X 0) (X 1) (by simpa only [pair2] using hPair 2)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 1) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem inv_weighted_mean {A B x y : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    1/(A*x+B*y)≤A*(1/x)+B*(1/y) := by
  have hz : 0<A*x+B*y := by
    rcases lt_or_eq_of_le hA with hA' | hA'
    · exact add_pos_of_pos_of_nonneg (mul_pos hA' hx) (mul_nonneg hB hy.le)
    · have hB' : 0<B := by linarith only [hAB,hA']
      exact add_pos_of_nonneg_of_pos (mul_nonneg hA hx.le) (mul_pos hB' hy)
  have numerator : x*y≤(A*y+B*x)*(A*x+B*y) := by
    have eq : (A*y+B*x)*(A*x+B*y)=x*y*(A+B)^2+A*B*(x-y)^2 := by ring
    rw [eq,hAB]
    nlinarith only [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (x-y))]
  apply (div_le_iff₀ hz).mpr
  calc
    _ = (x*y)/(x*y) := (div_self (mul_ne_zero hx.ne' hy.ne')).symm
    _ ≤ ((A*y+B*x)*(A*x+B*y))/(x*y) := div_le_div_of_nonneg_right numerator (mul_nonneg hx.le hy.le)
    _ = _ := by field_simp [hx.ne',hy.ne']

private theorem inverse_power_weighted_mean {p A B x y : ℝ}
    (hp : 2<p) (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    (A*x+B*y)^(1-p)≤A*x^(1-p)+B*y^(1-p) := by
  have hn : 0≤p-1 := by linarith only [hp]
  have hZ : 0≤A*x+B*y := add_nonneg (mul_nonneg hA hx.le) (mul_nonneg hB hy.le)
  have h1 := Real.rpow_le_rpow (one_div_nonneg.mpr hZ) (inv_weighted_mean hA hB hAB hx hy) hn
  have h2 := (convexOn_rpow (show 1≤p-1 by linarith only [hp])).2
    (show 1/x∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hx.le)
    (show 1/y∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hy.le) hA hB hAB
  simp only [smul_eq_mul] at h2
  have pow (z : ℝ) (hz : 0≤z) : (1/z)^(p-1)=z^(1-p) := by
    rw [one_div,←Real.rpow_neg_one,←Real.rpow_mul hz]
    congr 1
    ring
  simpa only [pow _ hZ,pow _ hx.le,pow _ hy.le] using h1.trans h2

/-- Three rational anchors in this family yield the affine receiver rows used in the replay. -/
private theorem mixed_receiver_affine {p c t x y j : ℝ} (hp : 2<p) (hc : 0≤c)
    (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+c*y^(1-p)≤j^(1-p)) :
    j≤(x+c*t^p*y)/(1+c*t^(p-1))^(1+1/(p-1):ℝ) := by
  let D := 1+c*t^(p-1)
  let A := 1/D
  let B := (c*t^(p-1))/D
  let M := A*x+B*(t*y)
  have hD : 0<D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (Real.rpow_nonneg ht.le _))
  have hA : 0<A := one_div_pos.mpr hD
  have hB : 0≤B := div_nonneg (mul_nonneg hc (Real.rpow_nonneg ht.le _)) hD.le
  have hAB : A+B=1 := by dsimp [A,B]; rw [←add_div]; exact div_self hD.ne'
  have hM : 0<M := add_pos_of_pos_of_nonneg (mul_pos hA hx) (mul_nonneg hB (mul_nonneg ht.le hy.le))
  have hMean := inverse_power_weighted_mean hp hA.le hB hAB hx (mul_pos ht hy)
  have cut : A*x^(1-p)+B*(t*y)^(1-p)=(x^(1-p)+c*y^(1-p))/D := by
    dsimp [A,B]
    rw [Real.mul_rpow ht.le hy.le,show 1-p= -(p-1) by ring,Real.rpow_neg ht.le]
    field_simp [hD.ne',(Real.rpow_pos_of_pos ht (p-1)).ne']
  rw [cut] at hMean
  have hPow : D*M^(1-p)≤j^(1-p) := by
    rw [mul_comm D]
    exact ((le_div_iff₀ hD).mp hMean).trans hRec
  have hDivPower : (M/D^(1/(p-1):ℝ))^(1-p)=D*M^(1-p) := by
    rw [Real.div_rpow hM.le (Real.rpow_nonneg hD.le _),←Real.rpow_mul hD.le]
    have exp : (1/(p-1:ℝ))*(1-p)= -1 := by
      field_simp [show p-1≠0 by linarith only [hp]]
      ring
    rw [exp,Real.rpow_neg_one]
    field_simp [hD.ne']
  have result := (Real.rpow_le_rpow_iff_of_neg
    (div_pos hM (Real.rpow_pos_of_pos hD _)) hj (show 1-p<0 by linarith only [hp])).mp
      (hDivPower.trans_le hPow)
  have mean : M=(x+c*t^p*y)/D := by
    have hT : t^(p-1)*t=t^p := by
      rw [←Real.rpow_add_one ht.ne']
      congr 1
      ring
    dsimp [M,A,B]
    field_simp [hD.ne']
    linear_combination c*y*hT
  have denominator : M/D^(1/(p-1):ℝ)=(x+c*t^p*y)/D^(1+1/(p-1):ℝ) := by
    rw [mean,Real.rpow_add hD,Real.rpow_one,div_div]
  rwa [denominator] at result


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 3000000

private noncomputable def flipMinorityEntry (P : PairSignMatrix) (d : Fin 3) : PairSignMatrix :=
  fun i j => if i=0 ∧ j=d then -P i j else P i j

private theorem flipMinorityEntry_sameAbs (P : PairSignMatrix) (d : Fin 3) :
    pairOrbitSameAbs (flipMinorityEntry P d) P := by
  intro i j
  by_cases h : i=0 ∧ j=d <;> simp [flipMinorityEntry,h]

private theorem powerSum_oneColumn {p : ℝ} {u v : Fin 3 → ℝ} (d : Fin 3)
    (hRest : ∀ j, j≠d → u j=v j) :
    powerSum p u=powerSum p v+(|u d|^p-|v d|^p) := by
  let indices : Finset (Fin 3) := Finset.univ.erase d
  have sumSame : (∑ j ∈ indices,|u j|^p)=(∑ j ∈ indices,|v j|^p) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRest j (Finset.mem_erase.mp hj).1]
  have first := Finset.sum_erase_add Finset.univ (fun j => |u j|^p) (Finset.mem_univ d)
  have second := Finset.sum_erase_add Finset.univ (fun j => |v j|^p) (Finset.mem_univ d)
  change (∑ j ∈ indices, |u j|^p)+|u d|^p=powerSum p u at first
  change (∑ j ∈ indices, |v j|^p)+|v d|^p=powerSum p v at second
  linarith only [first,second,sumSame]

private theorem norm_eq_of_powerSum_change {p : ℝ} (hp : 0<p) {u v : Fin 3 → ℝ} {d : ℝ}
    (h : powerSum p u=powerSum p v+d) : lpNorm p u=(lpNorm p v^p+d)^(1/p:ℝ) := by
  have he := congrArg (fun z : ℝ => z^(1/p:ℝ)) h
  simp only [powerSum_eq_lpNorm_rpow hp] at he
  rw [←Real.rpow_mul (lpNorm_nonneg p u),show p*(1/p)=1 by field_simp [hp.ne'],Real.rpow_one] at he
  exact he

/-- At an orbit minimum, an actual mixed column gives the receiver inequality for its smaller partner. -/
private theorem mixed_column_receiver_at_zero {p C a b c : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (d : Fin 3) (h₀ : P 0 d= -a) (h₁ : P 1 d=b) (h₂ : P 2 d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P 2)^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P 0)^(1-p)≤
      lpNorm p (pairOrbitRow P 1)^(1-p) := by
  let Q := flipMinorityEntry P d
  let δ := signedColumnGap p (a/2) ((b+c)/2)
  let ε := signedColumnGap p (a/2) ((c-b)/2)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have gaps : 0<δ ∧ 0≤ε ∧ ε≤δ := by
    have h := signedColumnGap_swap_bounds hp ha hb (hb.trans hbc) hActive
    have he : |b-c|=c-b := by rw [abs_of_nonpos (sub_nonpos.mpr hbc)]; ring
    simpa only [δ,ε,he] using h
  have restT (j : Fin 3) (hj : j≠d) : pairOrbitTotal Q j=pairOrbitTotal P j := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,hj,smul_eq_mul]
  have restR (i j : Fin 3) (hj : j≠d) : pairOrbitRow Q i j=pairOrbitRow P i j := by
    simp [pairOrbitRow,restT j hj,Q,flipMinorityEntry,hj]
  have totalQ : pairOrbitTotal Q d=(a+b+c)/2 := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have totalP : pairOrbitTotal P d=(-a+b+c)/2 := by
    simp [pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have hT : powerSum p (pairOrbitTotal Q)=powerSum p (pairOrbitTotal P)+δ := by
    rw [powerSum_oneColumn d restT,totalQ,totalP]
    unfold δ signedColumnGap
    rw [show (a+b+c)/2=a/2+(b+c)/2 by ring,show (-a+b+c)/2=(b+c)/2-a/2 by ring]
  have change0 : powerSum p (pairOrbitRow Q 0)=powerSum p (pairOrbitRow P 0)+(-δ) := by
    rw [powerSum_oneColumn d (restR 0)]
    have q0 : Q 0 d=a := by simp [Q,flipMinorityEntry,h₀]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q0,h₀,δ,signedColumnGap]
    have eq₁ : (a+b+c)/2-a=(b+c)/2-a/2 := by ring
    have eq₂ : (-a+b+c)/2-(-a)=a/2+(b+c)/2 := by ring
    rw [eq₁,eq₂]
    ring
  have change1 : powerSum p (pairOrbitRow Q 1)=powerSum p (pairOrbitRow P 1)+ε := by
    rw [powerSum_oneColumn d (restR 1)]
    have q1 : Q 1 d=b := by simp [Q,flipMinorityEntry,h₁]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q1,h₁,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-b=a/2+(c-b)/2 := by ring
    have eq₂ : (-a+b+c)/2-b=(c-b)/2-a/2 := by ring
    rw [eq₁,eq₂]
  have change2 : powerSum p (pairOrbitRow Q 2)=powerSum p (pairOrbitRow P 2)+(-ε) := by
    rw [powerSum_oneColumn d (restR 2)]
    have q2 : Q 2 d=c := by simp [Q,flipMinorityEntry,h₂]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q2,h₂,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-c= -((c-b)/2-a/2) := by ring
    have eq₂ : (-a+b+c)/2-c= -(a/2+(c-b)/2) := by ring
    rw [eq₁,eq₂,abs_neg,abs_neg]
    ring
  have firstNonneg : 0≤lpNorm p (pairOrbitRow P 0)^p-δ := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change0]
    exact powerSum_nonneg _ _
  have lastNonneg : 0≤lpNorm p (pairOrbitRow P 2)^p-ε := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change2]
    exact powerSum_nonneg _ _
  have hCost := minimal Q (flipMinorityEntry_sameAbs P d)
  unfold pairOrbitCost at hCost
  rw [norm_eq_of_powerSum_change hp₀ hT,norm_eq_of_powerSum_change hp₀ change0,
    norm_eq_of_powerSum_change hp₀ change1,norm_eq_of_powerSum_change hp₀ change2,
    ←sub_eq_add_neg,←sub_eq_add_neg] at hCost
  exact mixed_receiver_inverse_power hp₁ hC hTotal (hRows 0) (hRows 1) (hRows 2)
    (pair_orbit_minimum_total_largest hC minimal 0) gaps.1 gaps.2.1 gaps.2.2
    firstNonneg lastNonneg hCost


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2800000

private theorem three_sum_perm {α : Type*} [AddCommMonoid α] (e : Equiv.Perm (Fin 3))
    (u : Fin 3 → α) : u (e 0)+u (e 1)+u (e 2)=u 0+u 1+u 2 := by
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp e u

private theorem pairOrbitTotal_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitTotal (P ∘ e)=pairOrbitTotal P := by
  unfold pairOrbitTotal
  exact congrArg (fun x : Fin 3 → ℝ => (1/2:ℝ) • x) (three_sum_perm e P)

private theorem pairOrbitRow_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    pairOrbitRow (P ∘ e) i=pairOrbitRow P (e i) := by
  simp only [pairOrbitRow,pairOrbitTotal_perm,Function.comp_apply]

private theorem pairOrbitCost_perm (p C : ℝ) (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitCost p C (P ∘ e)=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_perm,pairOrbitTotal_perm]
  rw [three_sum_perm e (fun i => lpNorm p (pairOrbitRow P i))]

private theorem pairOrbitMin_perm {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (e : Equiv.Perm (Fin 3)) :
    ∀ Q, pairOrbitSameAbs Q (P ∘ e) → pairOrbitCost p C (P ∘ e)≤pairOrbitCost p C Q := by
  intro Q h
  have before : pairOrbitSameAbs (Q ∘ e.symm) P := by
    intro i j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm i) j
  simpa only [pairOrbitCost_perm] using minimal (Q ∘ e.symm) before

private noncomputable def columnReflect (d : Fin 3) (σ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j=d then σ*v j else v j

private theorem columnReflect_abs (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (v : Fin 3 → ℝ) (i : Fin 3) : |columnReflect d σ v i|=|v i| := by
  by_cases h : i=d <;> simp [columnReflect,h,abs_mul,hσ]

private theorem columnReflect_norm (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p : ℝ) (v : Fin 3 → ℝ) : lpNorm p (columnReflect d σ v)=lpNorm p v := by
  unfold lpNorm
  simp only [Real.norm_eq_abs,columnReflect_abs d hσ]

private theorem pairOrbitTotal_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) :
    pairOrbitTotal (fun i => columnReflect d σ (P i))=columnReflect d σ (pairOrbitTotal P) := by
  ext j
  by_cases h : j=d <;> simp [pairOrbitTotal,columnReflect,h,smul_eq_mul] <;> ring

private theorem pairOrbitRow_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) (i : Fin 3) :
    pairOrbitRow (fun j => columnReflect d σ (P j)) i=columnReflect d σ (pairOrbitRow P i) := by
  ext j
  rw [pairOrbitRow]
  change (pairOrbitTotal (fun i => columnReflect d σ (P i))) j-columnReflect d σ (P i) j=
    columnReflect d σ (pairOrbitRow P i) j
  rw [pairOrbitTotal_reflect]
  by_cases h : j=d <;> simp [pairOrbitRow,columnReflect,h] <;> ring

private theorem pairOrbitCost_reflect (P : PairSignMatrix) (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p C : ℝ) : pairOrbitCost p C (fun i => columnReflect d σ (P i))=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_reflect,pairOrbitTotal_reflect,columnReflect_norm d hσ]

private theorem pairOrbitMin_reflect {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (d : Fin 3) {σ : ℝ} (hσ : |σ|=1) :
    ∀ Q, pairOrbitSameAbs Q (fun i => columnReflect d σ (P i)) →
      pairOrbitCost p C (fun i => columnReflect d σ (P i))≤pairOrbitCost p C Q := by
  intro Q h
  have h' : pairOrbitSameAbs Q P := by
    intro i j
    exact (h i j).trans (columnReflect_abs d hσ _ j)
  simpa only [pairOrbitCost_reflect P d hσ] using minimal Q h'

/-- The receiver comparison for row labels and orientation explicitly supplied by a signed chart. -/
private theorem mixed_column_receiver {p C a b c σ : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -a) (h₁ : σ*P (e 1) d=b) (h₂ : σ*P (e 2) d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P (e 2))^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P (e 0))^(1-p)≤
      lpNorm p (pairOrbitRow P (e 1))^(1-p) := by
  let Q : PairSignMatrix := P ∘ e
  let R : PairSignMatrix := fun i => columnReflect d σ (Q i)
  have hMinR := pairOrbitMin_reflect (pairOrbitMin_perm minimal e) d hσ
  have hTotalR : lpNorm p (pairOrbitTotal R)=lpNorm p (pairOrbitTotal P) := by
    simp only [R,pairOrbitTotal_reflect,columnReflect_norm d hσ,Q,pairOrbitTotal_perm]
  have hRowsR (i : Fin 3) : lpNorm p (pairOrbitRow R i)=lpNorm p (pairOrbitRow P (e i)) := by
    simp only [R,pairOrbitRow_reflect,columnReflect_norm d hσ,Q,pairOrbitRow_perm]
  have H := mixed_column_receiver_at_zero hp hC R d
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₀)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₁)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₂)
    ha hb hbc hActive (by rwa [hTotalR]) (fun i => by rw [hRowsR]; exact hRows _) hMinR
  simpa only [hRowsR] using H


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem receiver_coefficient_mono {k K : ℝ} (hk : 1<k) (hK : k≤K) :
    (2*k-2)/(2*k-1)≤(2*K-2)/(2*K-1) := by
  have hk' : 0<2*k-1 := by linarith only [hk]
  have hKK : 0<2*K-1 := by linarith only [hk,hK]
  have eq (x : ℝ) (hx : 2*x-1≠0) : (2*x-2)/(2*x-1)=1-1/(2*x-1) := by
    field_simp [hx]
    ring
  rw [eq k hk'.ne',eq K hKK.ne']
  exact sub_le_sub_left (one_div_le_one_div_of_le hk' (by linarith only [hK])) 1

private def ReceiverSlopeBounds (p c t a b : ℝ) : Prop :=
  1/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ a ∧
  c*t^p/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ b

/-- Rational outward slope bounds transport the strict mixed receiver to one linear comparison. -/
private theorem mixed_receiver_affine_rounded {p c C t a b x y j : ℝ} (hp : 2<p)
    (hc : 0≤c) (hc' : c≤(C-1)/C) (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+((C-1)/C)*y^(1-p)≤j^(1-p)) (hSlopes : ReceiverSlopeBounds p c t a b) :
    j≤a*x+b*y := by
  have hRec' : x^(1-p)+c*y^(1-p)≤j^(1-p) :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hy.le _))).trans hRec
  have h := mixed_receiver_affine hp hc ht hx hy hj hRec'
  let D := (1+c*t^(p-1))^(1+1/(p-1):ℝ)
  have split : (x+c*t^p*y)/D=(1/D)*x+(c*t^p/D)*y := by
    rw [add_div]
    ring
  change j≤(x+c*t^p*y)/D at h
  rw [split] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hSlopes.1 hx.le)
    (mul_le_mul_of_nonneg_right hSlopes.2 hy.le))


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- The receiver rows are valid at the true orbit coefficient and a weaker certified anchor. -/
private theorem receiver310Rule.sound_of_mixed_orbit {p k k₀ c t σ u v w : ℝ} {a b : ℚ}
    (hp : 2<p) (hk₀ : 1<k₀) (hk : k₀≤k) (ht : 0<t)
    (hc : 0≤c) (hcAnchor : c≤(2*k₀-2)/(2*k₀-1))
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -u) (h₁ : σ*P (e 1) d=v) (h₂ : σ*P (e 2) d=w)
    (hu : 0<u) (hv : 0≤v) (hvw : v≤w) (hActive : 0<v+w)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*k-1) P≤pairOrbitCost p (2*k-1) Q)
    (slope : ReceiverSlopeBounds p c t a b) :
    (receiver310Rule a b (e 1) (e 2) (e 0)).eval (chartPoint p (pairOrbitRow P))≤
      (receiver310Rule a b (e 1) (e 2) (e 0)).bound := by
  have hC : 1<2*k-1 := by linarith only [hk₀,hk]
  have hRec := mixed_column_receiver hp hC P e d hσ h₀ h₁ h₂ hu hv hvw hActive
    hTotal hRows minimal
  have hCoeff : (2*k₀-2)/(2*k₀-1)≤((2*k-1)-1)/(2*k-1) := by
    convert receiver_coefficient_mono hk₀ hk using 1 <;> ring
  exact receiver310Rule.sound_of_norm_compare _ _ _
    (mixed_receiver_affine_rounded hp hc (hcAnchor.trans hCoeff) ht (hRows (e 2)) (hRows (e 0))
      (hRows (e 1)) hRec slope)

/-- Ordering the two majority entries is one exact linear row in the chart replay. -/
private theorem pairOrbit_diff_eq_rows (P : PairSignMatrix) (i j d : Fin 3) :
    P i d-P j d=pairOrbitRow P j d-pairOrbitRow P i d := by
  simp only [pairOrbitRow,Pi.sub_apply]
  ring

private theorem receiver310Order_sound {p σ : ℝ} (P : PairSignMatrix) (i j d : Fin 3)
    (h : σ*P i d≤σ*P j d) (s : ℚ) (hs : (s:ℝ)=σ) :
    (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).eval
      (chartPoint p (pairOrbitRow P))≤
        (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).bound := by
  simp only [asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,Rat.cast_zero,hs]
  have eq := pairOrbit_diff_eq_rows P i j d
  have hdiff : σ*(P i d-P j d)≤0 := by linarith only [h, mul_sub σ (P i d) (P j d)]
  rw [eq,mul_sub] at hdiff
  exact hdiff


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem orbit_chart_cut_facts {p K : ℝ} {θ : ChartParameters}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (P : PairSignMatrix) (chart : ChartFacts θ p (pairOrbitRow P) o s)
    (hk : 1<(θ.k:ℝ)) (hd : 0<(θ.d:ℝ)) (hA : (θ.A:ℝ)≤3*(401523/500000))
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K) :
    (∀ i,0<signedPair (pairOrbitRow P) s i (o i 0)) ∧
    0<lpNorm p (pairOrbitTotal P) ∧ (∀ i,0<lpNorm p (pairOrbitRow P i)) ∧
    ∀ i,(smallRow310Rule i).eval (chartPoint p (pairOrbitRow P))≤(smallRow310Rule i).bound := by
  let X := pairOrbitRow P
  have hp := zero_lt_one.trans_le chart.pOne
  have hBelow : (θ.A:ℝ)<3 := hA.trans_lt (by norm_num)
  have hPairNorm (i : Fin 3) : 0<lpNorm p (pair X i) :=
    raw_pair_positive chart.pOne hk hBelow X chart.chart.raw i
  have hPair (i : Fin 3) : pair X i≠0 := by
    intro zero
    have H := hPairNorm i
    rw [zero,lpNorm_zero hp] at H
    exact (lt_irrefl 0) H
  have hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)) := by
    rw [chart.chart.raw.sum]
    exact chart.chart.raw.total_cap.trans (by linarith only [hA])
  have small := smallRow310Rule.sound_of_cut hPair chart.chart.raw.row_total hCap failure cut
  refine ⟨fun i => (mul_pos hd (hPairNorm i)).trans_le (chart.chart.main i),?_,?_,small⟩
  · rw [←pairOrbit_total_eq]
    exact zero_lt_one.trans_le chart.chart.raw.total_one
  · intro i
    have H := small i
    simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero] at H
    exact (mul_pos (by norm_num : (0:ℝ)<19/500) (hPairNorm i)).trans_le (sub_nonpos.mp H)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

















private theorem receiver310Coefficient26 (K : ℝ) (hk : (602896791/523900000 : ℝ)≤K) :
    (0:ℝ)≤(44257/200000 : ℝ) ∧ (44257/200000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (44257/200000 : ℝ)≤(2*(602896791/523900000 : ℝ)-2)/(2*(602896791/523900000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell26Anchor0 (p : ℝ) (hp : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (44257/200000 : ℝ) (3/4 : ℝ) (8493393/10000000 : ℝ) (30213/400000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (44257/200000 : ℝ)
  have h2 : (⟨(44257/200000:ℚ), (44257/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44257/200000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(347/160:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(40/87:ℚ), (160/347:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(127/87:ℚ), (507/347:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1337205815131/2500000000000:ℚ), (5358449165189/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5348823260524,5358449165189)) (right:=powerIntervalFromScaled (3/4:ℚ) (5348823260524,5358449165189)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(236722871041/2000000000000:ℚ), (1185744423519/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2236722871041/2000000000000:ℚ), (11185744423519/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(2943464669649/2500000000000:ℚ), (5889440517993/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2236722871041/2000000000000:ℚ) (11773858678596,11775603917889)) (right:=powerIntervalFromScaled (11185744423519/10000000000000:ℚ) (11777132339189,11778881035986)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8489770776569/10000000000000:ℚ), (8493392245467/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4011617445393/10000000000000:ℚ), (1004709218473/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4011617445393,4018836873892)) (right:=powerIntervalFromScaled (3/4:ℚ) (4011617445393,4018836873892)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(887710766403/10000000000000:ℚ), (22232707941/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(150729218453/2000000000000:ℚ), (94415554611/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8493392245467/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(94415554611/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell26Anchor1 (p : ℝ) (hp : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (44257/200000 : ℝ) (1 : ℝ) (186727/250000 : ℝ) (413199/2500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (44257/200000 : ℝ)
  have h2 : (⟨(44257/200000:ℚ), (44257/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44257/200000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(347/160:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(40/87:ℚ), (160/347:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(127/87:ℚ), (507/347:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2212849999999/10000000000000:ℚ), (2212850000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12212849999999/10000000000000:ℚ), (12212850000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(2677705998001/2000000000000:ℚ), (13392076672047/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12212849999999/10000000000000:ℚ) (13388529990005,13392076672044)) (right:=powerIntervalFromScaled (12212850000001/10000000000000:ℚ) (13388529990008,13392076672047)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7467101813173/10000000000000:ℚ), (7469079882157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2212849999999/10000000000000:ℚ), (2212850000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1652357624727/10000000000000:ℚ), (413198835431/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7469079882157/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(413198835431/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell26Anchor2 (p : ℝ) (hp : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (44257/200000 : ℝ) (4/3 : ℝ) (6037301/10000000 : ℝ) (3330239/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (44257/200000 : ℝ)
  have h2 : (⟨(44257/200000:ℚ), (44257/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44257/200000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(347/160:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(40/87:ℚ), (160/347:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(127/87:ℚ), (507/347:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(3732423203701/2000000000000:ℚ), (467392523221/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18662116018505,18695700928840)) (right:=powerIntervalFromScaled (4/3:ℚ) (18662116018505,18695700928840)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(2064823171577/5000000000000:ℚ), (4137078180039/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(7064823171577/5000000000000:ℚ), (14137078180039/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(16563693026179/10000000000000:ℚ), (8292009032757/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7064823171577/5000000000000:ℚ) (16563693026179,16571281506501)) (right:=powerIntervalFromScaled (14137078180039/10000000000000:ℚ) (16576412203525,16584018065514)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(376868861051/625000000000:ℚ), (3018650485793/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24882821358007/10000000000000:ℚ), (24927601238453/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24882821358007,24927601238453)) (right:=powerIntervalFromScaled (4/3:ℚ) (24882821358007,24927601238453)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2753097562103/5000000000000:ℚ), (1379026060013/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(1660090788147/5000000000000:ℚ), (208139884299/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(3018650485793/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(208139884299/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


























end HlawkaSchatten.DiagonalConstruction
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

private def supportWords : Array ℕ := #[874748886753801202674641262223377077464867447847259088712997529136729116612466164562590479232265925054884814567340324626886317282500067677781822383162827913446007928454570156152680096851437300809503498465396033334153108307386037860323511909874217514547726875268260037441201954406877102571990108708000467663853526513937592555954969211059608848588814107730486852876634998503718450804338362815270204685450501663635600,
  949730591572897098626529732454347607133835849215481184931144737855633129498133782846434732829788749902772388031996837597336858171894341051810065832635291898833472479407840546024551425796273154883967775641001860080009670471356093179704996264000664570237087776861448290088589780717233001563837996743656469931460095613147416727910097520387375795356607119649259671222673808041827511031942832271272771614841546598321551,
  919890332653043772918105485494816731330335964991931750519223478315116738652005904331882408609219881453770914361461156655561007641734062814242000122010442106460451934300753240165134561454777666268097806921377245350640848618608271948420438880699633778314513664722297229288524766544446439560666800113767041518085080674141957074970475616039384466621224903137378887142985778369606523142507642749621101150915055227432997,
  880182439270763911300837297652220259115096648558733547836196582789170539609020207559124413270001748774427357417046834048702667686538904146127097163345834743996710770196229489477763976400125248945446657762233734267123832244205284508937794494864343361824752482380124944149055929615241682279585213565465381823597372150912897690835793762555990238595690249210451847227988293156356000781334220319034203506741088655625469,
  979428085720041343486986232311466735102888636461552732306058300238365412728316127817909703678080888887658031125161492017901014126785641757342046570783326872328256079887337052763495342588712258968722435995765182323569515022546417845054487221753294507663761006196234113111473288680925090397282956325677342841365663923563855664516338973904430546948075991701059977530289207146950557858282331284335386421481199679446892,
  974329128411328534070244934207014803968617549802746201686453207914199231074323812019621153411202537965222778102395081653061521962484828473329809753782311334582435094952428284631098210732278477484601491851031560170831193518983020729441959156358394556982133914645861450101019316707198654723586883593688023980510937186158645503238568321848839141667203536423112068361126926632639999339652624076836663544267725347382657,
  1010093255102809131723887628460164042488459358442100156886712165756965076579522784176902202960760716032039838145393660751934264617512082868605009223459049476951028219302624129675353119313823731340474092115145791914556305434550152106614751714267775937292116996190457687617082804800191509805005465246970866286270752630043994177511590028532820264204730613817383225984052987814342076704020733586654153242949043971297818,
  1041157119484618657103542568117498855433367946437309058423583390591861038647917920977681041074189512248340929191508542695651609308817910818365637547372017318833607539806931931094049376938583512001775481377063435595942461110122251011965754656349062864123308734692455819395539656307212431867359112103447328990143752077619579470170322088093520203048038382964159799223840676437224392019854809534736302096991888714730285,
  942506491708671155572813190052792693768179291345845411024643460453775500608573597934606411009502475891765818536306850129191011781387877082390844645310557572171672351601582907377558280496471402770491528572406678398894782567627970200476738745296726892288370486813020485912011861380958687542567879092185718657856811098354691180964046983311102512130665535951606878673591980397465776201095974526861585629703550089879449,
  504876037207320728864925405459631204210565154176032078751155861944385355401580239193844475745894774351026905241310084410396738663830885458244638301480392130947189290150664376701498791292553993521694430137429374171400412097399979893989825917299179779678642061257028197322379538271520504586191673507907174753904660582519180860924096400561062603639570684086443032403214337990679991153112544273060479513060866639273690,
  530585707191739567287332814268077545312302300121561466638888248842226336608494000732122737861822808392149179277131808578335444887102570745667832321790974475210518797212041603627506108399825276941775636002574235129151447641978674359493352777312346383716155083074948936560152969890697850366573040206245604544777449219002412940642675310587119546666410664862728077488060240253725346237290045017981139204782996733841173,
  1024576750525984302976220983336422172187468787856840238845803885429359803175864412117418308466030383966264322125438783190804963928927517821833064680550038166752296279112978566868893550669246211861045034445461955442839063564681111785199584746491577442376103679375763455477359755883408028676402316130083559316233215040582051272631508646778355165416867625092425499939618878346386417849924302447657704537230305880734925,
  1041242979929956428442282067700236095873425815894146933582408792083980573246489246102059126144203632609750439110529178267676636687951171446398892208061467272628434768060291857099510832514626527465705480712430226808358585790275577348961063135668194890371609743240642322255675895496110171481505476770079429960201433813354186862005520768031428463781501313334670110021871647272896581689350866302565403718640476936009005,
  1121511999014127569230459379701433585717288948145414570973038587663864607896571850502189367729575034998503066893750720757709738512074250211262021262031672495809190755635511979322234914471397526381186734148092484501185683878510513548787140021902294873016996994482361486455606077794809081632449313878502594440844702300012550912333571605015408310977977637171212996262559247280762549179106553223032242293085942567963354,
  1171042022825908603398871502869910041989502561087427989413550238631049165265863255515303043517705683120623812206879624418394254027112114255901933767458648613494609784512062349642679333865054603305372453519183722999142776943554847545395999945433581239834450834925380108372183299146325165384359722672369271077932419382265283456680408144329195737010071508425526415468078544618807172102347087827550818306625835018221458,
  1088186070543460798842073482101226807153268389158563159261688918636942101481284767325338293699961297795363525238668941364230459807645647351184357398437857773732613417071517931328482749913722977972173491363470788415836054458203805065589239394931045031819350200696214471264935685143273128855509625107296798429518618710588042434720496450465058548577340442659768829155863388411004959900273820264876587605740664833639418,
  1098093373189818679677516293261959821984067079896075664019734042832791651288831040466840355716705217799530745698702617276036547761998874178374170121477824348824326878208008010566227591926321718204774953824067598646270855423435223640322988319150954787349961267642582169916660615208856387838671151963125244251006619395064060421044895314364262748811457988692902851276230863098677104777511846462522070808545553668955122,
  616433105418856416422640317398312547626592772783164361305630727680075058475665827047856016523171399450958447700339200338277171090187832279517410459457462177435315282924123273846024400381785319955362846379446949870448586404077424665282824920654393586097290548617279551328152311064981654400139310130793519635361519493471387926013652192702811669038938090573536754707336200842522124034525398341649437602170579667848339,
  1054502217900189072751806432295107140840062736691624016398483871780362266207785139519272101053933606604828667763153749678432540605988101704696681015977218210764375990954535910958765369226423680208310866662715597424662647217997202198055794403134235501089236148357993556869198087176881162390602599453141683900228051406681123344409613622668102183134437047661935144961983471798675419958991779764677827648675704075656394,
  647137953118237314767456549215640833379300720298649442559226144321182082531027618946936374656160083400821175969939765018562497553295519065991475019635169925043866822134035709110763004105170143782431562483087430476858559108364719547029893736470031300328152694818904297760238567718836281574243358282940959949479645748039953641275365723100403258506588450895580662700931339429105381865339531365806296199653797392275517,
  1029861046499100459135378012927943822882323009155634758923735304133755918419300622396621694234240411616423070515989722688826725643466150759527702888323063980968796077457201228774749957299983727719100521167070493887940492934783716807792856511398648322618751046075544550251914313615093493661172519094858256979624569726135815081135968213840896783299377756301337269321092069338495679357100680610581446250207227697032122,
  1017804262238594779124692472785649083940109567667922920142167139069873142724851613642085250091377801779539156895180385897674555057089747998239460418660556072347186627213872830137200234284681420426549267245206561257677471474558176721032918292650544053059761369646003569243680132649905067315991145215722822402214744412861737412410513285287851470591372656005457008828390765596238848288728817635895191520512971208294660,
  647609775251461430522525493606622838959132213584484380301375619041392001310689203510008310404146704466237117755198185039407877455785175223259611675834594522774516870235984183432747197009181338520649015087967360666853264159765092803230714612958566925703746601513825720219772360054471434309350429864198190986847733295831466904357484631056664562244776822336793247857877466263889983555243205739263725649363684437264403,
  1206649627050101249110399186972325821949307133740974014060429104118801329605368228567292494044879073038395157315283713835233682196967832557065237103874219907689467664416702140068767658884530692932240431250253733349431576073300534771995910770595005267552318818220030289850623302897888895111094664790273425984637069455875296471010787261449012653508772846371373254899290107638028833641343347617877811322801631695819106,
  587879643370013256411003488506989472164602171938921762579083388422143677055422443286652495863095704616583768895765105231278220594402603188061528874894857311512493542632251334471463658304814185467140488449736292747574263289394528320038591834472946708654793077038580671802903137146457649975361152341945462645619251229395773352965536319955880284896217393646267549883452761658221216957092149737840846447563811933911400,
  1034510611122303698044455715055317659917919591092980384102346519843523956216145672277432275921557220377570825820812286431928482535033566749799382661288504233917152982756041356318936227989394287465795019959014385545062484520572687131585005115244248212472987074708802941558359957021431321090292498607073812205538680837108429112592014945496434472483034555379906363072957184439259893916262920345361059157983662772594802,
  614702863284978425585988034136935301753595570044243833007213975616187975028665346741612469049744568056590147197934924855892221995785046448432312072379508451161305548695375452640090373422930525224149838886059529861647240804216309765669547373207092479822505529077260374722863365841963002378493262382400682075048940465001980800592826154489969566494336730991086511547011440644346735622809520772593787793932918083367214,
  483256137485433417459967643593807051556644493636736529952780814456326199147547442522265923393643839142798390616567482158176392027668937116991969532417180545539475098597297120283833225651085292626791260556922295521831184546132531342404720732600937740527458154267973476331464481810741401850648066019520463462440110916038547484728760905754816445311822124905340640578253493212933414186468706787358976400741259559000987,
  1012111449254966495211432690332652466422560754889205934953018322483059810427465510601508338901713379170131463280104177783099226361084727597529194270764493233829934251080467812618761322588581529379808124230298572575992271383826316103776976485620770337648608510059193145459937498417063699749586238188152225868948301108479195460627244268934618761004221276407073857083978297613129562433088385518276302041002954340584535,
  1033664444931608883418648859158598077046006768814687150215491582143298698095474751564413117676322441199343659371160210556820375707486945138189294588073640610746430360464998243226806494507535931608752161854529349713337156552062808823013946529947029825516988555326375880511939924506385543928030205746902324762125917887788613402695154799726722804831682219040853292999233926980469534901375358392435342236797988190515458,
  747431570525921825072996401263058494856847462600779640742536799665954951353134492304109572091189276221759382775160444020961470395337199612383393884668827643558310079915459986969105379023694585744137932276961779835776859310247097453618168526188734609693261922155669273361803280464967586937530054803646214833412418804876410009451487305728933145088318847331158401153239680340986231233894740474244317834759710504409245,
  613601644505227187953974118906743624346315740998155190389142675641503596059945598506936611730453485761827862801120900906203766080951433041700256199068031650758184355327644941886961986965494532490556560300645162691856407402578178162063078309418001285032220642858664112785560432703043521832200497007127742068141102536549055441098840578392450875514894060971053035122472674604022110148122456389085854936803155291502064,
  707201482824332264204930255058848180590105484729940503214372810120215619152618985231346493452051366041570306430620865185407136509282653134749992841837038420130569874139546957226755191407935470723490596214367513772807574022017294061035486384272866357565040373185640018140184917219496508631927328752895623879822335097930375274973697932823413767974193647546845940851020230029022931958916576742156395425169709090517646,
  93481944262395437900955066517014559301855659844189229644986951518332416425291252817861387715097167453643385387059869858634761336465859797705324903875281444097068692870389778723844508721421470275219323916280806195553270384055686299076968570618103222831915595093966156497409652203212607196135600424547153962053836156905581202793858881500239060523632326485958262464]

private def model : ClippedChartReplay 128 542 41 7 where
  core := ⟨⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2168759401/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969814801497/10000000000000:ℚ),(17261358653/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(107530289/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34490484767/1250000000000:ℚ),(-12909760933/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987988996371/2000000000000:ℚ),(34490484767/1250000000000:ℚ),(855887407/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398795170663/400000000000:ℚ),(34490484767/1250000000000:ℚ),(107530289/31250000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4869683220429/5000000000000:ℚ),(299493795251/2500000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(338354031359/5000000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2436025060047/2500000000000:ℚ),(148563447793/1250000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(148563447793/1250000000000:ℚ),(-109864975819/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9500533265793/10000000000000:ℚ),(148563447793/1250000000000:ℚ),(27973678257/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(338354031359/5000000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8231573288357/10000000000000:ℚ),(2106780743003/5000000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434706385759/10000000000000:ℚ),(1002607097151/2500000000000:ℚ),(53585010511/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4869683220429/5000000000000:ℚ),(299493795251/2500000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(876508157727/1000000000000:ℚ),(157327245409/500000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9500533265793/10000000000000:ℚ),(134581742579/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7392200232547/10000000000000:ℚ),(631616817727/1250000000000:ℚ),(53585010511/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8231573288357/10000000000000:ℚ),(2106780743003/5000000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8780964155289/10000000000000:ℚ),(195335508593/625000000000:ℚ),(15437807751/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7164556710531/10000000000000:ℚ),(660072257979/1250000000000:ℚ),(15437807751/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7164556710531/10000000000000:ℚ),(660072257979/1250000000000:ℚ),(67812730637/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8532102988221/10000000000000:ℚ),(195335508593/625000000000:ℚ),(27973678257/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8689548890317/10000000000000:ℚ),(1449180779/4882812500:ℚ),(120187653523/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394997637241/2000000000000:ℚ),(82093799597/156250000000:ℚ),(120187653523/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7999944229041/10000000000000:ℚ),(523710706981/1250000000000:ℚ),(27973678257/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8899048581861/10000000000000:ℚ),(1449180779/4882812500:ℚ),(67812730637/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438226320031/2000000000000:ℚ),(82093799597/156250000000:ℚ),(3028986637/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1445264795339/2000000000000:ℚ),(631616817727/1250000000000:ℚ),(47527037237/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3582284030163/5000000000000:ℚ),(1002607097151/2500000000000:ℚ),(1484478367477/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2130852124421/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3582284030163/5000000000000:ℚ),(1002607097151/2500000000000:ℚ),(1484478367477/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(876508157727/1000000000000:ℚ),(157327245409/500000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8268830129907/10000000000000:ℚ),(1002607097151/2500000000000:ℚ),(47527037237/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7597075362949/10000000000000:ℚ),(1002607097151/2500000000000:ℚ),(525985532427/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1438120181341/2500000000000:ℚ),(56968763979/125000000000:ℚ),(19169856701/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7870611727807/10000000000000:ℚ),(1449180779/4882812500:ℚ),(649843888301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6306852497989/10000000000000:ℚ),(631616817727/1250000000000:ℚ),(649843888301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7050002633233/10000000000000:ℚ),(56968763979/125000000000:ℚ),(525985532427/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-30213/400000:ℚ),(-8493393/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-413199/2500000:ℚ),(-186727/250000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3330239/10000000:ℚ),(-6037301/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 542 41 7 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389403908954960869147763675905608665121816277205500792917475252861888531982685999611755047857427093859996970863357051089705020334442792004357420401776273157082949324704975786621601024118236186258912313384713519078855790721331489466989930203615488 (-10226015083333981475458611/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388648131194084807276759176925106576340934899640862144197377650174022795598414004212805990007182227296624606600151881655673333096927771990577347229988437257014616497861202020765746327539929755375945550037394483794306763745070816084402256951939328 (-10223735018017050343085163/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390161457907171974160425463793371924042230735728713794696121420837390845507870761560577384385502523067900054469160169418726867614454659781847754612935596683407182067859469442244556115432233939983222719753954870002343271612813515251223379184312448 (-5114150279978951600801247/1309750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388641541320446112575509748068900590070749861185173967597593773412891507587898181768957273303526512437958526841915119159947861742121392088833446165078704843724001417292810014345956965667876676271159021476594136994260470888183789340307590326554883 (-10223715168301179073044693/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388412484605903664209119833371826660391170351911624155304563032061030221846765777916739932612665458098131059007098462256789794369589086860388745328550343319112166313003816272786865529447249833383454460692145059067416313221333743860212960301658370 (-10223023999709788392687609/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377652653535059820702289721824348193989127946017534608823918825766262412154815047067983377744672160927950861374007471883184814735094823485975163407437881462692065665852260426182580810274302562755350073515665288110841228879963307154732230723277059 (-10190561114419396315511577/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376691052922430701352984000098651427765011764726362260123691167756765878366851659794671411735615050564188646891105876568710299814071550171246626342271037468519961164517890587416307164548137781616302865335013424833340907831508127096528127305904386 (-10187659720649363965351269/2619500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388713482944912641287775525820722694876680351808861509223555781188760079758449243926406047092129162787688160075042284925351957839612838759235196143001707373357322448381340180785263172373226490957002050730675490234206626108720758246194523166085250 (-2044786434357126959214351/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389216214767448476252056123645009511704966705109034601968252589671485770680086618575615258266500001756617924903281249112869991280581976502517528461513531818367263354479175384370593857063079259064838231888118625819198896809937120182441097938440322 (-1278181087075896276709671/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376787973554089420027424319681500601512296797812169489263900319326072026544184243968922448851211630262487346761145838665410314960861476431070910861103378302127566037642824008368987366705846598614728095304791904538925111013018358407917031447630084 (-10187952072041688571389381/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3375487814927403850701656806318743344644571492657910215390116999829869285631154632162730005398172813861647152387918412539051673539379840389937047860530117037089793501037494978695945191999038062629911512871415768514994165446163249921621547555709058 (-10184029418319578876428083/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3380471348261108411031036926731916573371264154936098622769259231614946705166557879497182489071418599901376384581303861317126647405474578185548906028903808756545582666048917372738109658673561534062495033153971599568867461991890990203279623879168261 (-10199064951882308210948247/2619500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3383196560550440666097817818143660710739713454864149348888761704421675103702766983828009731236788330987339744480181437980011435669917624176298149850854009871561128287044150823510286917999632574953832527372299318908720912420819418776686821482729733 (-2551821739323116498188017/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3369850555709963110320100707223120881163581758186545514510489891541057320781608883473580160798928695785062508173843294300617065025459503849375352959378274112769847862401238240928005273762841100504990470460659746852983368380039182370121330426941701 (-1016702162778119865203331/261950000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389667061102677393988083149600068295809062818310079582693680880032640035755889818718284160620567885895365251181459966743010066518836766391929652722176514517367197822081610686792032477294564180482936752491114542971760426291796784308386485709623424 (-2045361811148219062708221/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389646353792231923618091509693982321721720160137208143201237011804878532962329742821742486441430211689569597480477877688469950917656886132913057800952867136538009546827650938516712718462731010276528234742856484489180272988888615945172277776048258 (-10226746423345714778438619/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3371239872982756958677896584247505299610073984128022372829512715641705775053534369926243842122606588785819329686124276048673252621220478577955674188904982748764520639991827881966030772368120600756790074622400322395969706455863822080841228762079496 (-10171213458953543298229299/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382929787879262270134399734166051425487605285573896428141065376812307931364579056299264255070095823764526678173658455549819618163870106953358292670588292639125485278634442241515682748373402154963835192962102736846189506481201361622160705356218632 (-2041296478446601457164719/523900000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3376795553211121093016786107511621117220196656131040378765950430528140812673962929459499127754202928076946551902741816971597048967413604142279942980124616990890231949517012532333394333449397477602627682949669732847817814764722710834584257936167042 (-10187974986065803920878061/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3372648777547948154168130858255522731112388530443466153702836124752558110838398658429305134945262912131884333371022062361723304664129161463394437043823061318256877324336142987051030705000571672601413697673537165090641070409022240259690799524995202 (-317983249278997170621009/81859375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353074743039434928770726971010530839408900497714536049272043221506403544533650037505203001526590785129049259461117018572217301741667050704165196161442264009561000269847571269854298906854267609821196041350373883208369680592112123130250735190184066 (-5058203933014956131061801/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341607268936901942831066286850065713457046876762711413385290842951955573264687107224765869924033712384703789539867425621079832175290888368080359427840432844075628751633637844829146818498522663461709716230931292013242729458351323405193969692512386 (-1260226241895575335875417/327437500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3388304728450790911494910665353594826214248102669228090737059844250815556811146328079629393479190073613590845909500136763064197898957307424939321932263884693201958710784675990861239801418178106418832690370715506026743686062316292530949206879015180 (-10222698728634860233063839/2619500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3389684746969083590667061427232019107743810401862546363964106901927024846006596644728660667389698343761869758774298855560784023710095898170400134309923174119791881082222485821640919421180376058562492250149342503741531864955861304213714608542486796 (-2045372502198069967902303/523900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347657424110553539783748578656642513669536994781825817631900535462083357101250632523080223256428281246155150072116416637653256037725573602602717118597202108871211179475336187045465380238633929968516416784368787511809048784829105036181626466644097 (-10100063759820914466576543/2619500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2957668936592034124621243622094859453970749867338068686325740397278768443283342872196286363700368388039099041317852972363662696325302647847116411716912549423022849333790259981476176549512467502483538400909780102369244523469525442446213293172101392 (-1277700001084476962463849/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2702232593217126240499492367870533072152042418297734286089183760543620476535337395226518240338835069562337625524486647458272885246044188281415448697591655657441806274695778351386498916336513721042277838315156365224674775158252418289098494687273234 (-5112428392821011356819131/1309750000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3387021344047912649607223138389831409750634549741233410726793545997098766709685611369238557042295386478810472740417886927819618830305839834179587636457111011493326731998379393975429051921726961863447861747365500456210083489978387069572195028865293 (-10218826736857305381966159/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385054566306458524938798937419736975133003050044715216000375762939873486373317038051036486939661332018680418563652648910109527119306077983647213513071125574697423196305902473968122157775662857712022566184450710343443970221559165433886545700356367 (-5106446512959832062995229/1309750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3380911853964580733352270938964921943261076027451191233569303951917086089295720402418276147402338391265649255999608854293012365334114482931999193503141306746989711511596128370381014843528457388135971276474197395234009653285207271999406352249950484 (-5100196953503795066916243/1309750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347326732269772955303271926928345024209060251084557824061296484695661429596379617072646019682631599460454243236122182685299121523424928750432421398790769148845327330735956806288284161766487578386565722503854719281417191370075894519657451166814485 (-5049532922054774185220283/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1552081604393634119016720181631740994707417455077940615847371323701727114542714079196085163776241215467548021155640247682415252873554499479487982954473248559832989894642832229175213555609297701775818043255612715971676538494417810713632469313904918 (-1268824715322704107077849/327437500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3385474807497318073730375101956081559935620253542483609654418752377103292424965700089932603310905864327423128152671054648536551859000356307759874618108679471844316111578335994311034471709926885952935627498662271486578099523537848267276998599131264 (-10214160783083674888866039/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2913241050396873283384990727191713926354498024578355910813534905752120609607241748868549969703931792484817107758393756786001252656547321094559128254057291822982521945075129588530393212757453734008235591476142506403394725034257741648561039818424602 (-2043021554134226436543273/523900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3228046424931966656026067226428141999637075990105442594998396643460729102408499228292420194398486349218867035710295786519343652461792510205879035180053955627469406815468226430868680918007702656407154114091534711493743487199231009392710821186318619 (-5111269513325753738852421/1309750000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3362162361115783466319713978725184540426993744717052878905112652754980483207609224746919481852538773949109432577792415464125874891101421423355740894847394274611218989824636067785166220273752548359718672887672095358501866046799392683211517567836291 (-5071912897212660285413091/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2876210518760120797936819128064827951400680897683490054539316759704379102637214994882041991959300256668267808885928898658934697413345506656948968480875891307000397191306981159865653931906443230894923204794054962947060022709680832128604588068438145 (-10217845501533250144071609/2619500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2212111522743441689036612350509818122449637786913359530892243194372326872987771383833084559687016477701293462973309692978802755063358082884139066058871142418076586463373265542681242534231908047971128345789691530120716149508066705319629338885816597 (-784777507557596122241577/201500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1462986564891670725663437163764860416659440215316132894508018052110158688482642238859815456458339285762460666868619996469217731840840313445908528563278188630533683427464538800892490459494412632658466601759779163347470827067363555416104694003740950 (-10136244227564967918838071/2619500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3128073118962181300633077786647553911037937168723678774666572837004659108056199450279495938626819968147045298435642781271970906482172896351488750952404847747577580387572946918401343839790470317748364570459778680399991122508576164981469895549673753 (-5068758601020649301583951/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2268892713130385548664951425820169885051820240837243870348825633612478689801680851572664306912982643514758602975515661900582209395464341143565955707739714913320030178416166983340002962464340659722170232662888981992358663745364193604616280996954240 (-1274591085081496475555781/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1785111700176595029466047281094279351400475644206107133945620721763318306694635314957661089380061259053180398227911811656121608647076410802958799619190300185055213750657516194106298814120254538734744442670345023252390059976478108940609693447627034 (-10226085158733451814845137/2619500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2641205753015497559107182561653035238135507620168173332048593773835392032388744120911573525689506894470889493227266481468744841861672064911106986905120849944061529890147881869805791746975535380651244385337687493696230170872660305201998988879884416 (-1277603534916993754673979/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1941600127129292720823286211129647255096141227431066049465270041730005694883138761566003359727437722784250757835079100003407628352761421339093415540588330307658994909404352039030598313752051962616980042373028173659096912360696294982552382561271937 (-5101791286240067478824151/1309750000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2912787573321574975596974830299256878491493399455826317545325292455852001950534506852856450346192554944121106776069563742489309757296450751769099429142853619913639208397323191522168293092720104312145742838432918885664260982167350277324111813054732 (-10134031103795053974081909/2619500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292288420202154944881203541509962834081287036195834014946025256526138747531915612217453557639966746658327158290705014202993271705191620649197210602665440217080410484930613943985036866806060079850945795990100968655643875486488988784732586409849100 (-159407076312275027281089/40929687500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279797379837243548870666178113879787165836201832140447508448705746563726008869334926323604667869419253230094412036906559665275197238756597845354277768463966740897523450358359562151626227668937863067063010301929504066587303325402136829335716581646 (-5055321536818636113188883/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3127941087067023998591083070888030291715084437274740934384585579792755222797123550023662517478313864386496931382899529135463724571920354744436195533467764881186086881083986940992948110150559367549433798929474779838574611638385282318301344904093970 (-10222558376268275997206853/2619500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2797981738090613408801853755296708017642162260218103983600220367848204324172746616289769927806785427414046423049222224344976057706348808121243480521401376054955183631412109984445756207367112142268108608813515078839079936607294467822197013648158991 (-5093360069256980536578963/1309750000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3337384800891143824195614086791327194766658327541084006686690585358283922693320443843303109166110419706617977926552222045135735222432657676075740057708796839459184634616833799611842348297532308235530968398685144659675152786235586470588626651123988 (-629316923812816559897337/163718750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3176625719069637436873692154482852152738261620613731642040310552853842954224877498209209481256032591204034269748722940167348521801221119303976325698770289606287627135311433844612371551395915697491389937528607176728603096829040202581909594912645396 (-1018337374465792807895121/261950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381293337321549189489159583705385592482685813790385564773526445398935650962242809985557108629752257181451175551945051366651114836639920013718829442640139231101112224208881648350055373304324411555475318356592898435769503253348213032678219859165467 (-2040309015325024620180081/523900000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2959040802420804794834268041488365522340064706717502378274338311099623457426115393772489270185865166455522588806354305776142006946781281320669853068775315166080063286917792603168487807423746825168114664628772914999388565104187073386681212917633300 (-5112357884196597491834049/1309750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2913947208753474244702288912907894448946989398341743574664763738994570126748842651056566296568275280465608441126415155309318677739751562976181777362475795423902238183242678775476320148470805037988304533741270879905687009598093769885541969710928162 (-10113273206005366304095251/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1791911616269975292859969175159911740881889414189920710316765258730889239069119618525695397524236251036568219812539626544840748180388460522462715981754553702746877324291734759324729648243394969625600401517635385302279739076323145032847439250538626 (-5050572480635714322698259/1309750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3025634887688329073109559889291203840008248469246953339666230855411310480885903333388719810733690958337736358648435417630909074496238282162958815434102463572524165055187882411681974617181316630810379864617673618929330776013804749478678977995776283 (-40558096390632099335847/10478000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2523723361163019072656407191118694540114020809324967651695344461529125286071706227760274912162681957512766957005109193230931095848791463271940462436975981535195006673230432039379253733954012355277031803247096899536156422322438846940770292704362624 (-5107222384049488847202237/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2508517318905875914518378626712234574185622398686846462108392080393675225615984127658447391522428876538420299964854569724800037697668020890252667745458911561007970829926272647502386049058827916383031743799878683550079591901364243224379247813238914 (-1265966779659939266510259/327437500000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3106717265971932214796835623316405303493443117565474185124613020408496548556418686693679770309211682354683599281744408488314837254882817785666861231574445550077572652613679954269564707869188143328337922458351960903435196134440627555847655854477580 (-2533975289943618005239497/654875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346788394292043386052329188128329179102005141497631902528883836245839966511169066500700422626185222353078760131012248714635804089368708780953154229360786212654462912716740964284975666617956798991375438834232582211471841171885242900180221774565644 (-201948834597805176488031/52390000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3129791278743628661842597855249048670677297438381334184873002520376854026462383009264834396643923192575779313077529351685453620052256338727184123873690203878824806751900748970754712893645992882049415808059811985408603921341896045904734749810651265 (-5049224051494084393386933/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2978750020503172155294105404840760533539485655368621859132074095270591146844013853864613904974341211959345940425437287367114765634973565432051135461294451430642926004671561464377230701145001171500154866064345429907113599600549219300543220757352722 (-5111082049680386686176339/1309750000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2983345350371612564643036807436642094032073776257651413004304878244444843368745787600045349997408956047510261736123055492335533543333499387265692422837343564801248090762066402451226044295796790279546472148054062016203750597016743333083161963303042 (-10199533941006633341849751/2619500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353558538742858726193439712770713863039768719203078335668653015884763852165466100250179650654847947221010876102407049462519566218217395486122344309180259794558829087812864347383580318006694668583857780052101030622032059752808326918684761795109133 (-5058933782851459512795531/1309750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2670351175256850768595813050487481525563296789609627578019289964020627674107533100011636565562992460969219443445422306294681431169259328358319416791332991204485714551568137306324747184714099033834437976684921473042843167480416157543813979153109120 (-2039740764954331966208361/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2413824272912058996681064399931575910084925612467629203792621256123824812629366883252521575667321690865970988159495954937151277413319464411381561636838512896742717474727471991158517332562490958349671809162787011453627701914419218062973821981417602 (-10205147894851918349050977/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2241120537205166243817723672644558047767814472203515834297345674417707732219561930240481808403786015893429131397689345895944741437262032420531388302414287110981289012598543667038774922185910240210804311646785585693490302175094566281364327003439234 (-5020882258251683620615959/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2649641260117855447673490316580784957199048344357050124004773487792525134499240730321788103390557556908911605047033780906678445929853341989281419829280851483965194021738169473627274630948813294404728895890610528220959394310258943914976418884432002 (-5092510701866644191438801/1309750000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3376073792742624254699179997057132613749711752289041437277455258421791525900594902442806260115385326193031052028972072284322662840017690895714606482986491359057495630867804559732615855774678514299848772980848846485235476705507935579667893809496332 (-254644936861224196638657/65487500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3119230107618408118115020640821350385448426833860545561662310547456341928342357973375657496631390405081087817943768551141466443824925603084298382841266749854716689448944001628809044158946144887017389534692937507528823773882092352415390448465105026 (-126085868945336744724843/32743750000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3348250721113491984146650664735033186798849388546825494242621992754035194871508861661622758555678129415204006676356187574696945675291882441152876957084067453484991001065894438520201214175674490837869126766318806249220452724054260357918316444356738 (-2525463430780379347815273/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2560513036825315911832354693710165756430972627007295204112382490974753472080719201909990453946333001184108338425873995868494841979090864453011194254785989658658026092982620174932226182313674590326114666040523690928254699801542839226186689237283103 (-5108707791592557808876737/1309750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2962178962760210375218086371504187623922429113494183440722464833642655310856436708151641748362625424616668730705951627031396296914419061353901678850307487111790490240405809562453718352704788571491412553332531265950148968206890704515342590115012895 (-10228077784774201307757537/2619500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2248217362269329422182294234723845232503362434982084875938574293081556289922490801359153707465680265760519355873740751954551216322150564875579139219198804894278180249823701951932724301683495575976435045936608185243263951410231301980889581573009538 (-10177033309041001352676189/2619500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2237070057047299505377307055925030920755956272602532059933959666857544076034666262187670146649833591523067523716423373987276690519683608881661029327603674123981396734510073281187710044221721736266452600989151041331173661978229162627442210886906150 (-5108089634277500719920387/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1228024307739057260632890718491958744572419899689653081635839564052764591659682952267411120703620321398166980599679667494298845177250892787809509217508335137452166719943902921570405737178592713291522973484634319089467554156430948834821155851952423 (-5095654308304083069884589/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2066861565272598351067827615113114962012196303594520703566591957351319665779833873693857103452553851802643646929892111511837465797261907074707235180948773508085821789465888432605851175870870618949306749242090165347370708881985412600272796211343490 (-2556548230977453449432061/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1995995001851069263803614172510712923296809589203108305757005408951169081953775387892750632176455767540691902715223999896681006785407863946020797617615878110711862646170752409652900864764848833727554004082349477767594442927423440949342384481534082 (-2042194161247097449002909/523900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1314665101178818998965280506081873602414153957010861287211208342201512331237124841661670048028788026417068639170922344489641709754350292499114029460273026315991260470690283217708481741658103242449810639999002443240811123321243369457688043345064066 (-2503734594793078443085047/654875000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2621218926738499350780805549122345915854774323907182702597824430361794827214475493095241163127950817454382888824960418964510755147531670693037901681815028945287287978534196294187021394719870462892634729901823741705588336311404307868533592374935839 (-10034813174592249287842671/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2167738387198039199614413801036479051861327347723485117562081399979543632930801347730393514020418171577164840305462630507252809171326336095841640571956472879422938326641117169835241435953500866355905718359439268691085469137479854212148249295323266 (-157752332802678984260169/40929687500000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2411042590875498550124654201336692037842266252870473237994121926771820716206916918346798351190587929274232171379000862604081118410083127651221756601164971469543784277472243133372896372109808410338016595502027664485971175229177281939504941943669023 (-1256348262918445054665537/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2494085912387927582669019303672383806783121672966572957913071227540414298591139114014814580734755651683938512836636836232572148811256164256603210541319418584635410057207100357598992251071600470453607456742972727744487740655475658148277854521761922 (-100518181071219805896777/26195000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2872285767140017914382396592843658778959959753869209438621828446480808561377564224143271357399283700915005401308736430295770142343823581864079345595109006661698127504078093497685440533919871647464483163068558124876642795549005657800460932540022914 (-14971411738977258039837/4092968750000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (507/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤542) (j : Fin n) :
    Fin 542 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough542 : ∀ j : Fin 30,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h512 : j.val<512
  · let offset : Fin 64 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h542 : j.val<542
  · let offset : Fin 30 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough542 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 542 41 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389403908954960869147763675905608665121816277205500792917475252861888531982685999611755047857427093859996970863357051089705020334442792004357420401776273157082949324704975786621601024118236186258912313384713519078855790721331489466989930203615488 (-10226015083333981475458611/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388648131194084807276759176925106576340934899640862144197377650174022795598414004212805990007182227296624606600151881655673333096927771990577347229988437257014616497861202020765746327539929755375945550037394483794306763745070816084402256951939328 (-10223735018017050343085163/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390161457907171974160425463793371924042230735728713794696121420837390845507870761560577384385502523067900054469160169418726867614454659781847754612935596683407182067859469442244556115432233939983222719753954870002343271612813515251223379184312448 (-5114150279978951600801247/1309750000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3388641541320446112575509748068900590070749861185173967597593773412891507587898181768957273303526512437958526841915119159947861742121392088833446165078704843724001417292810014345956965667876676271159021476594136994260470888183789340307590326554883 (-10223715168301179073044693/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388412484605903664209119833371826660391170351911624155304563032061030221846765777916739932612665458098131059007098462256789794369589086860388745328550343319112166313003816272786865529447249833383454460692145059067416313221333743860212960301658370 (-10223023999709788392687609/2619500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3377652653535059820702289721824348193989127946017534608823918825766262412154815047067983377744672160927950861374007471883184814735094823485975163407437881462692065665852260426182580810274302562755350073515665288110841228879963307154732230723277059 (-10190561114419396315511577/2619500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 542 41 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3376691052922430701352984000098651427765011764726362260123691167756765878366851659794671411735615050564188646891105876568710299814071550171246626342271037468519961164517890587416307164548137781616302865335013424833340907831508127096528127305904386 (-10187659720649363965351269/2619500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 542 41 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 542 41 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388713482944912641287775525820722694876680351808861509223555781188760079758449243926406047092129162787688160075042284925351957839612838759235196143001707373357322448381340180785263172373226490957002050730675490234206626108720758246194523166085250 (-2044786434357126959214351/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389216214767448476252056123645009511704966705109034601968252589671485770680086618575615258266500001756617924903281249112869991280581976502517528461513531818367263354479175384370593857063079259064838231888118625819198896809937120182441097938440322 (-1278181087075896276709671/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376787973554089420027424319681500601512296797812169489263900319326072026544184243968922448851211630262487346761145838665410314960861476431070910861103378302127566037642824008368987366705846598614728095304791904538925111013018358407917031447630084 (-10187952072041688571389381/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3375487814927403850701656806318743344644571492657910215390116999829869285631154632162730005398172813861647152387918412539051673539379840389937047860530117037089793501037494978695945191999038062629911512871415768514994165446163249921621547555709058 (-10184029418319578876428083/2619500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3380471348261108411031036926731916573371264154936098622769259231614946705166557879497182489071418599901376384581303861317126647405474578185548906028903808756545582666048917372738109658673561534062495033153971599568867461991890990203279623879168261 (-10199064951882308210948247/2619500000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 542 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3383196560550440666097817818143660710739713454864149348888761704421675103702766983828009731236788330987339744480181437980011435669917624176298149850854009871561128287044150823510286917999632574953832527372299318908720912420819418776686821482729733 (-2551821739323116498188017/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3369850555709963110320100707223120881163581758186545514510489891541057320781608883473580160798928695785062508173843294300617065025459503849375352959378274112769847862401238240928005273762841100504990470460659746852983368380039182370121330426941701 (-1016702162778119865203331/261950000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 542 41 7 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3389667061102677393988083149600068295809062818310079582693680880032640035755889818718284160620567885895365251181459966743010066518836766391929652722176514517367197822081610686792032477294564180482936752491114542971760426291796784308386485709623424 (-2045361811148219062708221/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389646353792231923618091509693982321721720160137208143201237011804878532962329742821742486441430211689569597480477877688469950917656886132913057800952867136538009546827650938516712718462731010276528234742856484489180272988888615945172277776048258 (-10226746423345714778438619/2619500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 542 41 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3371239872982756958677896584247505299610073984128022372829512715641705775053534369926243842122606588785819329686124276048673252621220478577955674188904982748764520639991827881966030772368120600756790074622400322395969706455863822080841228762079496 (-10171213458953543298229299/2619500000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 542 41 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3382929787879262270134399734166051425487605285573896428141065376812307931364579056299264255070095823764526678173658455549819618163870106953358292670588292639125485278634442241515682748373402154963835192962102736846189506481201361622160705356218632 (-2041296478446601457164719/523900000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 542 41 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 542 41 7 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3376795553211121093016786107511621117220196656131040378765950430528140812673962929459499127754202928076946551902741816971597048967413604142279942980124616990890231949517012532333394333449397477602627682949669732847817814764722710834584257936167042 (-10187974986065803920878061/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3372648777547948154168130858255522731112388530443466153702836124752558110838398658429305134945262912131884333371022062361723304664129161463394437043823061318256877324336142987051030705000571672601413697673537165090641070409022240259690799524995202 (-317983249278997170621009/81859375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353074743039434928770726971010530839408900497714536049272043221506403544533650037505203001526590785129049259461117018572217301741667050704165196161442264009561000269847571269854298906854267609821196041350373883208369680592112123130250735190184066 (-5058203933014956131061801/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341607268936901942831066286850065713457046876762711413385290842951955573264687107224765869924033712384703789539867425621079832175290888368080359427840432844075628751633637844829146818498522663461709716230931292013242729458351323405193969692512386 (-1260226241895575335875417/327437500000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3388304728450790911494910665353594826214248102669228090737059844250815556811146328079629393479190073613590845909500136763064197898957307424939321932263884693201958710784675990861239801418178106418832690370715506026743686062316292530949206879015180 (-10222698728634860233063839/2619500000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 542 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3389684746969083590667061427232019107743810401862546363964106901927024846006596644728660667389698343761869758774298855560784023710095898170400134309923174119791881082222485821640919421180376058562492250149342503741531864955861304213714608542486796 (-2045372502198069967902303/523900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347657424110553539783748578656642513669536994781825817631900535462083357101250632523080223256428281246155150072116416637653256037725573602602717118597202108871211179475336187045465380238633929968516416784368787511809048784829105036181626466644097 (-10100063759820914466576543/2619500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2957668936592034124621243622094859453970749867338068686325740397278768443283342872196286363700368388039099041317852972363662696325302647847116411716912549423022849333790259981476176549512467502483538400909780102369244523469525442446213293172101392 (-1277700001084476962463849/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2702232593217126240499492367870533072152042418297734286089183760543620476535337395226518240338835069562337625524486647458272885246044188281415448697591655657441806274695778351386498916336513721042277838315156365224674775158252418289098494687273234 (-5112428392821011356819131/1309750000000000000000000:ℚ) true))))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 542 41 7 :=
  .split 1 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 542 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3387021344047912649607223138389831409750634549741233410726793545997098766709685611369238557042295386478810472740417886927819618830305839834179587636457111011493326731998379393975429051921726961863447861747365500456210083489978387069572195028865293 (-10218826736857305381966159/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385054566306458524938798937419736975133003050044715216000375762939873486373317038051036486939661332018680418563652648910109527119306077983647213513071125574697423196305902473968122157775662857712022566184450710343443970221559165433886545700356367 (-5106446512959832062995229/1309750000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3380911853964580733352270938964921943261076027451191233569303951917086089295720402418276147402338391265649255999608854293012365334114482931999193503141306746989711511596128370381014843528457388135971276474197395234009653285207271999406352249950484 (-5100196953503795066916243/1309750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347326732269772955303271926928345024209060251084557824061296484695661429596379617072646019682631599460454243236122182685299121523424928750432421398790769148845327330735956806288284161766487578386565722503854719281417191370075894519657451166814485 (-5049532922054774185220283/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1552081604393634119016720181631740994707417455077940615847371323701727114542714079196085163776241215467548021155640247682415252873554499479487982954473248559832989894642832229175213555609297701775818043255612715971676538494417810713632469313904918 (-1268824715322704107077849/327437500000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 542 41 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3385474807497318073730375101956081559935620253542483609654418752377103292424965700089932603310905864327423128152671054648536551859000356307759874618108679471844316111578335994311034471709926885952935627498662271486578099523537848267276998599131264 (-10214160783083674888866039/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2913241050396873283384990727191713926354498024578355910813534905752120609607241748868549969703931792484817107758393756786001252656547321094559128254057291822982521945075129588530393212757453734008235591476142506403394725034257741648561039818424602 (-2043021554134226436543273/523900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3228046424931966656026067226428141999637075990105442594998396643460729102408499228292420194398486349218867035710295786519343652461792510205879035180053955627469406815468226430868680918007702656407154114091534711493743487199231009392710821186318619 (-5111269513325753738852421/1309750000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3362162361115783466319713978725184540426993744717052878905112652754980483207609224746919481852538773949109432577792415464125874891101421423355740894847394274611218989824636067785166220273752548359718672887672095358501866046799392683211517567836291 (-5071912897212660285413091/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2876210518760120797936819128064827951400680897683490054539316759704379102637214994882041991959300256668267808885928898658934697413345506656948968480875891307000397191306981159865653931906443230894923204794054962947060022709680832128604588068438145 (-10217845501533250144071609/2619500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2212111522743441689036612350509818122449637786913359530892243194372326872987771383833084559687016477701293462973309692978802755063358082884139066058871142418076586463373265542681242534231908047971128345789691530120716149508066705319629338885816597 (-784777507557596122241577/201500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1462986564891670725663437163764860416659440215316132894508018052110158688482642238859815456458339285762460666868619996469217731840840313445908528563278188630533683427464538800892490459494412632658466601759779163347470827067363555416104694003740950 (-10136244227564967918838071/2619500000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 542 41 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3128073118962181300633077786647553911037937168723678774666572837004659108056199450279495938626819968147045298435642781271970906482172896351488750952404847747577580387572946918401343839790470317748364570459778680399991122508576164981469895549673753 (-5068758601020649301583951/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2268892713130385548664951425820169885051820240837243870348825633612478689801680851572664306912982643514758602975515661900582209395464341143565955707739714913320030178416166983340002962464340659722170232662888981992358663745364193604616280996954240 (-1274591085081496475555781/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1785111700176595029466047281094279351400475644206107133945620721763318306694635314957661089380061259053180398227911811656121608647076410802958799619190300185055213750657516194106298814120254538734744442670345023252390059976478108940609693447627034 (-10226085158733451814845137/2619500000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 542 41 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2641205753015497559107182561653035238135507620168173332048593773835392032388744120911573525689506894470889493227266481468744841861672064911106986905120849944061529890147881869805791746975535380651244385337687493696230170872660305201998988879884416 (-1277603534916993754673979/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1941600127129292720823286211129647255096141227431066049465270041730005694883138761566003359727437722784250757835079100003407628352761421339093415540588330307658994909404352039030598313752051962616980042373028173659096912360696294982552382561271937 (-5101791286240067478824151/1309750000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 542 41 7 :=
  .split 1 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 542 41 7 :=
  .split 1 false packedTree25 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 542 41 7 :=
  .split 0 false packedTree24 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2912787573321574975596974830299256878491493399455826317545325292455852001950534506852856450346192554944121106776069563742489309757296450751769099429142853619913639208397323191522168293092720104312145742838432918885664260982167350277324111813054732 (-10134031103795053974081909/2619500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292288420202154944881203541509962834081287036195834014946025256526138747531915612217453557639966746658327158290705014202993271705191620649197210602665440217080410484930613943985036866806060079850945795990100968655643875486488988784732586409849100 (-159407076312275027281089/40929687500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279797379837243548870666178113879787165836201832140447508448705746563726008869334926323604667869419253230094412036906559665275197238756597845354277768463966740897523450358359562151626227668937863067063010301929504066587303325402136829335716581646 (-5055321536818636113188883/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3127941087067023998591083070888030291715084437274740934384585579792755222797123550023662517478313864386496931382899529135463724571920354744436195533467764881186086881083986940992948110150559367549433798929474779838574611638385282318301344904093970 (-10222558376268275997206853/2619500000000000000000000:ℚ) true))))

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 2797981738090613408801853755296708017642162260218103983600220367848204324172746616289769927806785427414046423049222224344976057706348808121243480521401376054955183631412109984445756207367112142268108608813515078839079936607294467822197013648158991 (-5093360069256980536578963/1309750000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 542 41 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3337384800891143824195614086791327194766658327541084006686690585358283922693320443843303109166110419706617977926552222045135735222432657676075740057708796839459184634616833799611842348297532308235530968398685144659675152786235586470588626651123988 (-629316923812816559897337/163718750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3176625719069637436873692154482852152738261620613731642040310552853842954224877498209209481256032591204034269748722940167348521801221119303976325698770289606287627135311433844612371551395915697491389937528607176728603096829040202581909594912645396 (-1018337374465792807895121/261950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381293337321549189489159583705385592482685813790385564773526445398935650962242809985557108629752257181451175551945051366651114836639920013718829442640139231101112224208881648350055373304324411555475318356592898435769503253348213032678219859165467 (-2040309015325024620180081/523900000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2959040802420804794834268041488365522340064706717502378274338311099623457426115393772489270185865166455522588806354305776142006946781281320669853068775315166080063286917792603168487807423746825168114664628772914999388565104187073386681212917633300 (-5112357884196597491834049/1309750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2913947208753474244702288912907894448946989398341743574664763738994570126748842651056566296568275280465608441126415155309318677739751562976181777362475795423902238183242678775476320148470805037988304533741270879905687009598093769885541969710928162 (-10113273206005366304095251/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1791911616269975292859969175159911740881889414189920710316765258730889239069119618525695397524236251036568219812539626544840748180388460522462715981754553702746877324291734759324729648243394969625600401517635385302279739076323145032847439250538626 (-5050572480635714322698259/1309750000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 542 41 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3025634887688329073109559889291203840008248469246953339666230855411310480885903333388719810733690958337736358648435417630909074496238282162958815434102463572524165055187882411681974617181316630810379864617673618929330776013804749478678977995776283 (-40558096390632099335847/10478000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2523723361163019072656407191118694540114020809324967651695344461529125286071706227760274912162681957512766957005109193230931095848791463271940462436975981535195006673230432039379253733954012355277031803247096899536156422322438846940770292704362624 (-5107222384049488847202237/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2508517318905875914518378626712234574185622398686846462108392080393675225615984127658447391522428876538420299964854569724800037697668020890252667745458911561007970829926272647502386049058827916383031743799878683550079591901364243224379247813238914 (-1265966779659939266510259/327437500000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 542 41 7 :=
  .split 1 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 542 41 7 :=
  .split 0 false packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 542 41 7 :=
  .split 2 true packedTree36 packedTree45

private theorem packedTree46OK : packedTree46.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 542 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3106717265971932214796835623316405303493443117565474185124613020408496548556418686693679770309211682354683599281744408488314837254882817785666861231574445550077572652613679954269564707869188143328337922458351960903435196134440627555847655854477580 (-2533975289943618005239497/654875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346788394292043386052329188128329179102005141497631902528883836245839966511169066500700422626185222353078760131012248714635804089368708780953154229360786212654462912716740964284975666617956798991375438834232582211471841171885242900180221774565644 (-201948834597805176488031/52390000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3129791278743628661842597855249048670677297438381334184873002520376854026462383009264834396643923192575779313077529351685453620052256338727184123873690203878824806751900748970754712893645992882049415808059811985408603921341896045904734749810651265 (-5049224051494084393386933/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2978750020503172155294105404840760533539485655368621859132074095270591146844013853864613904974341211959345940425437287367114765634973565432051135461294451430642926004671561464377230701145001171500154866064345429907113599600549219300543220757352722 (-5111082049680386686176339/1309750000000000000000000:ℚ) true))))

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 2983345350371612564643036807436642094032073776257651413004304878244444843368745787600045349997408956047510261736123055492335533543333499387265692422837343564801248090762066402451226044295796790279546472148054062016203750597016743333083161963303042 (-10199533941006633341849751/2619500000000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 3353558538742858726193439712770713863039768719203078335668653015884763852165466100250179650654847947221010876102407049462519566218217395486122344309180259794558829087812864347383580318006694668583857780052101030622032059752808326918684761795109133 (-5058933782851459512795531/1309750000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 542 41 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2670351175256850768595813050487481525563296789609627578019289964020627674107533100011636565562992460969219443445422306294681431169259328358319416791332991204485714551568137306324747184714099033834437976684921473042843167480416157543813979153109120 (-2039740764954331966208361/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2413824272912058996681064399931575910084925612467629203792621256123824812629366883252521575667321690865970988159495954937151277413319464411381561636838512896742717474727471991158517332562490958349671809162787011453627701914419218062973821981417602 (-10205147894851918349050977/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2241120537205166243817723672644558047767814472203515834297345674417707732219561930240481808403786015893429131397689345895944741437262032420531388302414287110981289012598543667038774922185910240210804311646785585693490302175094566281364327003439234 (-5020882258251683620615959/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2649641260117855447673490316580784957199048344357050124004773487792525134499240730321788103390557556908911605047033780906678445929853341989281419829280851483965194021738169473627274630948813294404728895890610528220959394310258943914976418884432002 (-5092510701866644191438801/1309750000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 542 41 7 :=
  .split 1 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 542 41 7 :=
  .split 0 false packedTree47 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 542 41 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3376073792742624254699179997057132613749711752289041437277455258421791525900594902442806260115385326193031052028972072284322662840017690895714606482986491359057495630867804559732615855774678514299848772980848846485235476705507935579667893809496332 (-254644936861224196638657/65487500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3119230107618408118115020640821350385448426833860545561662310547456341928342357973375657496631390405081087817943768551141466443824925603084298382841266749854716689448944001628809044158946144887017389534692937507528823773882092352415390448465105026 (-126085868945336744724843/32743750000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 542 41 7 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 542 41 7 :=
  .split 1 true packedTree46 packedTree55

private theorem packedTree56OK : packedTree56.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 542 41 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3348250721113491984146650664735033186798849388546825494242621992754035194871508861661622758555678129415204006676356187574696945675291882441152876957084067453484991001065894438520201214175674490837869126766318806249220452724054260357918316444356738 (-2525463430780379347815273/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2560513036825315911832354693710165756430972627007295204112382490974753472080719201909990453946333001184108338425873995868494841979090864453011194254785989658658026092982620174932226182313674590326114666040523690928254699801542839226186689237283103 (-5108707791592557808876737/1309750000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 2962178962760210375218086371504187623922429113494183440722464833642655310856436708151641748362625424616668730705951627031396296914419061353901678850307487111790490240405809562453718352704788571491412553332531265950148968206890704515342590115012895 (-10228077784774201307757537/2619500000000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 2248217362269329422182294234723845232503362434982084875938574293081556289922490801359153707465680265760519355873740751954551216322150564875579139219198804894278180249823701951932724301683495575976435045936608185243263951410231301980889581573009538 (-10177033309041001352676189/2619500000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 542 41 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2237070057047299505377307055925030920755956272602532059933959666857544076034666262187670146649833591523067523716423373987276690519683608881661029327603674123981396734510073281187710044221721736266452600989151041331173661978229162627442210886906150 (-5108089634277500719920387/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1228024307739057260632890718491958744572419899689653081635839564052764591659682952267411120703620321398166980599679667494298845177250892787809509217508335137452166719943902921570405737178592713291522973484634319089467554156430948834821155851952423 (-5095654308304083069884589/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2066861565272598351067827615113114962012196303594520703566591957351319665779833873693857103452553851802643646929892111511837465797261907074707235180948773508085821789465888432605851175870870618949306749242090165347370708881985412600272796211343490 (-2556548230977453449432061/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1995995001851069263803614172510712923296809589203108305757005408951169081953775387892750632176455767540691902715223999896681006785407863946020797617615878110711862646170752409652900864764848833727554004082349477767594442927423440949342384481534082 (-2042194161247097449002909/523900000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 542 41 7 :=
  .leaf (decodeClippedLeaf 16 1314665101178818998965280506081873602414153957010861287211208342201512331237124841661670048028788026417068639170922344489641709754350292499114029460273026315991260470690283217708481741658103242449810639999002443240811123321243369457688043345064066 (-2503734594793078443085047/654875000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 542 41 7 :=
  .split 0 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 542 41 7 :=
  .split 2 false packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 542 41 7 :=
  .split 1 false packedTree57 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 542 41 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2621218926738499350780805549122345915854774323907182702597824430361794827214475493095241163127950817454382888824960418964510755147531670693037901681815028945287287978534196294187021394719870462892634729901823741705588336311404307868533592374935839 (-10034813174592249287842671/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2167738387198039199614413801036479051861327347723485117562081399979543632930801347730393514020418171577164840305462630507252809171326336095841640571956472879422938326641117169835241435953500866355905718359439268691085469137479854212148249295323266 (-157752332802678984260169/40929687500000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 542 41 7 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 542 41 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2411042590875498550124654201336692037842266252870473237994121926771820716206916918346798351190587929274232171379000862604081118410083127651221756601164971469543784277472243133372896372109808410338016595502027664485971175229177281939504941943669023 (-1256348262918445054665537/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2494085912387927582669019303672383806783121672966572957913071227540414298591139114014814580734755651683938512836636836232572148811256164256603210541319418584635410057207100357598992251071600470453607456742972727744487740655475658148277854521761922 (-100518181071219805896777/26195000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2872285767140017914382396592843658778959959753869209438621828446480808561377564224143271357399283700915005401308736430295770142343823581864079345595109006661698127504078093497685440533919871647464483163068558124876642795549005657800460932540022914 (-14971411738977258039837/4092968750000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 542 41 7 :=
  .split 1 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 542 41 7 :=
  .split 0 true packedTree56 packedTree69

private theorem packedTree70OK : packedTree70.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  exact packedTree70OK

private theorem numeric310Clipped331B2S11Grouped4Support16 (p : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(507/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (507/160:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S11Grouped4Support16 (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (602896791/523900000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((6145736991/2619500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient26 (602896791/523900000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (44257/200000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S11Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-30213/400000:ℚ),(-8493393/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-30213/400000:ℚ),(-8493393/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8493393/10000000:ℚ) (30213/400000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell26Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-413199/2500000:ℚ),(-186727/250000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-413199/2500000:ℚ),(-186727/250000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (186727/250000:ℚ) (413199/2500000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell26Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3330239/10000000:ℚ),(-6037301/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3330239/10000000:ℚ),(-6037301/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6037301/10000000:ℚ) (3330239/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell26Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 2 2 k)-(fun k => (1:ℚ)*coordForm 0 2 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 2 2 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩

private theorem physical310Clipped331B2S11Grouped4Support16Ordered (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (602896791/523900000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((6145736991/2619500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12445134774363/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)=(12445134774363/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(3535988295971/2500000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)+(((1698818409521/10000000000000:ℚ):ℚ):ℝ)=(3535988295971/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (507/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12445134774363/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(507/160:ℚ)) ⟨12445134774363, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3535988295971/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(507/160:ℚ)) ⟨3535988295971, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S11Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (602896791/523900000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((602896791/523900000:ℚ):ℝ) ((6145736991/2619500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S11Grouped4Support16Ordered

#print axioms solution
