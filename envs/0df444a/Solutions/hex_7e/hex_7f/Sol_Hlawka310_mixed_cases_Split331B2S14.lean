-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:23:42.197153+00:00
-- url     : https://prove2.me/submissions/ba8584ee-4f03-4fc0-b69d-6c94d989c043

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









































private theorem receiver310Coefficient29 (K : ℝ) (hk : (60969263/52700000 : ℝ)≤K) :
    (0:ℝ)≤(113933/500000 : ℝ) ∧ (113933/500000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (113933/500000 : ℝ)≤(2*(60969263/52700000 : ℝ)-2)/(2*(60969263/52700000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell29Anchor0 (p : ℝ) (hp : (⟨(51/16:ℚ), (511/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (113933/500000 : ℝ) (3/4 : ℝ) (8465543/10000000 : ℝ) (771067/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (113933/500000 : ℝ)
  have h2 : (⟨(113933/500000:ℚ), (113933/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113933/500000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(35/16:ℚ), (351/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/351:ℚ), (16/35:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(511/351:ℚ), (51/35:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(5320049174047/10000000000000:ℚ), (666202911999/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5320049174047,5329623295992)) (right:=powerIntervalFromScaled (3/4:ℚ) (5320049174047,5329623295992)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1212258325093/10000000000000:ℚ), (242887988393/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11212258325093/10000000000000:ℚ), (2242887988393/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(2953148097491/2500000000000:ℚ), (2363540533211/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11212258325093/10000000000000:ℚ) (11812592389964,11814352882296)) (right:=powerIntervalFromScaled (2242887988393/2000000000000:ℚ) (11815938680531,11817702666055)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8461881537029/10000000000000:ℚ), (8465542253449/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(798007376107/2000000000000:ℚ), (799443494399/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (3990036880535,3997217471995)) (right:=powerIntervalFromScaled (3/4:ℚ) (3990036880535,3997217471995)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(909193743819/10000000000000:ℚ), (455414978237/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(9616862193/125000000000:ℚ), (6023960533/78125000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8465542253449/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(6023960533/78125000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell29Anchor1 (p : ℝ) (hp : (⟨(51/16:ℚ), (511/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (113933/500000 : ℝ) (1 : ℝ) (1483339/2000000 : ℝ) (1690013/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (113933/500000 : ℝ)
  have h2 : (⟨(113933/500000:ℚ), (113933/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113933/500000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(35/16:ℚ), (351/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/351:ℚ), (16/35:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(511/351:ℚ), (51/35:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2278659999999/10000000000000:ℚ), (2278660000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12278659999999/10000000000000:ℚ), (12278660000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(6741547496831/5000000000000:ℚ), (1685837529283/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12278659999999/10000000000000:ℚ) (13483094993662,13486700234260)) (right:=powerIntervalFromScaled (12278660000001/10000000000000:ℚ) (13483094993666,13486700234264)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(115854877239/156250000000:ℚ), (1483338952177/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2278659999999/10000000000000:ℚ), (2278660000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1689560797243/10000000000000:ℚ), (338002513677/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(1483338952177/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(338002513677/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell29Anchor2 (p : ℝ) (hp : (⟨(51/16:ℚ), (511/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (113933/500000 : ℝ) (4/3 : ℝ) (2977909/5000000 : ℝ) (3401293/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (113933/500000 : ℝ)
  have h2 : (⟨(113933/500000:ℚ), (113933/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113933/500000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(35/16:ℚ), (351/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/351:ℚ), (16/35:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(511/351:ℚ), (51/35:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(2345381522443/1250000000000:ℚ), (9398409368829/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18763052179544,18796818737658)) (right:=powerIntervalFromScaled (4/3:ℚ) (18763052179544,18796818737658)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(4275461647943/10000000000000:ℚ), (1070788974619/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(14275461647943/10000000000000:ℚ), (3570788974619/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(3358061201537/2000000000000:ℚ), (8405643121309/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14275461647943/10000000000000:ℚ) (16790306007685,16798091779052)) (right:=powerIntervalFromScaled (3570788974619/2500000000000:ℚ) (16803482563296,16811286242618)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(5948384826527/10000000000000:ℚ), (744477199777/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(25017402906059/10000000000000:ℚ), (25062424983543/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (25017402906059,25062424983543)) (right:=powerIntervalFromScaled (4/3:ℚ) (25017402906059,25062424983543)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(178144235331/312500000000:ℚ), (5710874531301/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(847736373101/2500000000000:ℚ), (3401292703473/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(744477199777/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3401292703473/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[925956323710790276889779739892532664237042283007687740383712993988311916417066498055810013809499735968878585036424089488901053889864998015763907377455713297808035171835044148885756275949020455538359500327988924563492405755131650006317372637479437028108729392879734992372095236971602289087104271417311891103052101146314128460762054590889396559170312945342399967517649879282617086636569831594623339650326528786957609,
  976656984446372538840805815278646572872826125975210223947398797607697920918277112788399299936857278119266460765565647099908627618156400829237478147657637725547279071035034482246476912399540795637578759451798519474222886046533657881796835717929734343968342356048389481420971855179283993287731043879142028845458218920336807442710203759391893851277185947160722632961051659326777704069746908054000209848991368616913732,
  941436328740911875595786220242751039302942252330443598447959803918288326420957936186203380103225982098355993067319988581249869891118577285395517451631514396255034387279890664493732872718598266316037676045060820026796724218880869375155305283214468572197822769469862147729819058709519624769322140445489176798803637938996920760948774149941063338141467945175660778695508469349583292798989675385414111742250988619945317,
  397409285361136111508777142926665061028743758124751329365858822746159004317139732785119745216195562457355292787071975664448357464477710736345087773749541982904440714306599584736392956892791908075826818670317102550439694679051888528167589728501992158363170906773550630432897041445561302118952497795123142287280336246671121829924552088970610541411602776954355746119802737964598536499677851063812169331853014247690361,
  870420129426295928147810618735288861143339771160389958052929847635153535898571986362060402286944051757712176071538246480779375175978579457600105348025079306739562894990508382391082646887466417855677935664343134308544255612855715780774504478267260910980787722441360116420925557902126825146951903595071702104940828288038868655569890283236927901788992065139383924581099162214191342081891728446190348873779746851980209,
  938786697688834342947875934712389785738148057523584015580580539938162461415095805776295666449671683864285068620753485358312181773568681062181348799180283312188018463194790885010121386895465044485656787906779676332674187016295452802430414697270926557843021938777228349266765397652467701247552907401637079575806217710749947361953310266002239422764896003634400748142584926385408879202524795152601227882729032962511272,
  804575101167606598927057636698853573221084857323255381742105309157455766057608826075578866439114608249074597072133107517408814222505655610722022452163810309005020223722105970174301887421431193304789543175162467305201901486176069830251996019122406728582091588107340847817679770575881022137604193609400079825257108606798312640110175313079551225680460657961368641776935876439338950835813842912498439268330783960226254,
  1011232639757407286004687359455718220614158224569321615477625201846582313139527278630101061489868403709335060151458662596780723506417779713058526036344607837245391525820656827323884479811492621628719630056823948643439593326674229270623966870516592689365122066974603059811546045065119037007994542535626234430150585730312678522053764490017372699073637663341689307107417784880751118878132035852693855620793912170938099,
  962185331860112206484788386967058378888264583914178855264068275903909143907939457110525616675453442834830066885100311757407253554729953864037880357137730104029708376336679011538712150107466604108660771753098709018042098563137868263829903679131231591038445774436907626005388949139249499145837597263501244363132764124072489835422305355012638223403071191921167371880200979440468407476891890235384110558327124085205730,
  488387712019181876450100372580159287917270957224712271184658507426170406836780300923072439498689386686591041257950066900987515626480163669600024456348193271554727729320028002408388375048246045513198561945954764491104838847785744870053473334546192467648360352589950040365113973140542264418866558910980405027478837089405742652548849493885983267993229094232378238813655297935140810351303522802699476512060581708991042,
  946828454159576277073926632379076177706052012496814892589595505790688689396407263333175673198651242138333961847481107181009426375061477022805574223872921558131731935053234059069909774567345285295995730779772294105225831556448689465230282541934140042272209124195468110028213483692925339322565200903604168927677626250934587516933803795226423471731637993943122510625082797514574404501693077390454912418850294317146548,
  1001352549790875945796397305567060840939588831171051060882075892138623091056635245479971222793282305693866869151221921288971534940274859101574138596834264678780184818573567099510716736192045723444230986540384797150677111899055082747041405859269423708832318731489228233323375479426885561935134751724064354307236755950029140410004049378277458173405161100059787846110690331665331515316024380013346168155985856443932669,
  513920356332097989596558056837869544030353547404985201263779528379385540230915881977814058094742817681701720077578251340063832182940807292700224196025531703869146225589090358515291567835554356356109117759184039876103639256155062779875893078781323713905600114735624832758597580773076998518438440257609828810700026034428421976759400661291344644549740083528337691540604273701280418162470249374467488830046897057159157,
  602576245124030850479562565334389489813443998899273767522911612902993346416336353418609928215111817596981829035062666631336533834747083210973865362225214253538302158077631448291820255752670374623243888621120361930619346367605467269106249976277307429134327886380271100523567634188879225398067786111709460817395142749218964998975050633868198400721222568190735871510825948781699305420728884478056930024828012509474759,
  1076360802290352005937042097483495387570277609210546973423661511029880638558897945784926474598758858839889432711490602678901410374993355269238498856849433365459738469705964376725487851943697251872051124975777234379496972906775539478450557581786171633869551193005658284665728971549266430340393749601990985499570018110059086199424337921549690682719678886178588428182865209912012800587183363525968742022893018356428132,
  1138190737334437640359432420406490737023864372707568954262140990322346361872184725644331505925534359955236444198874995705203939110156114195273989755776031031227178344454077471138819036850578711377235262506887139873110678837178889671710007310687515581569227689899188001638520861934222871979666614993865183378479265843631652145468678852244668247735845030004362723125522386802361615627584888174996297494369232582722891,
  1148839111431417078967705539827389916596116951056394303626219685935505238821513105030444667446446231422206580937867130676930700719529517309543079372234996963334915879606638707173377321146806680535270975377962764792676695649910897484765814327485752384259304601624018213431669503355570966667192124204712990006820925308293371303300934953877037794538799819190400646382723964819697562231143632380775320703366075915461429,
  1190057275877117501293850399530875530052593592601928979103254826454230186135239902170613495468588363951818910392699711734086994497557587174563852228371702087521578078849294815168960502614285411320374956327764278407164084067830975777401186056937714251835853885432629544910516027646074877695490668694051907913448414135492746659742443763892020058853715651038070646408397921296008331908276534117145767015456238723989854,
  1054774017813630010238894315174247315846882381034229391825254957361205846593937568115607769593890729378186965129550096691066002413684406378988289409233964768549757143990390306592853442020434460750490525816775660934204452648553119105674722388861323673214950821036715391893527196962035450147059618225803245039161138486983474948953801981325910467518372665902049327244820033898763940027842724388022347718700373158666838,
  1055881958665541216373161184361623963715788530692308570184450927475791772552212468763744588923961785883445216607922821328743303588204241022641135645860563546938695669648753307356581725991782239107246494034775113473788322194633036853740281074261333966273586288191152402442504446736197690465497079434667295861645843412193668439275920840246368176972590561390731689567035073695438412642955238743107977137316305494042705,
  1066255388249629781550486777648449361086905578230717840255905039000592718057020247159975726472733925706354742656758426832412361858417300125526771855522860339996828456091212996719641031500834885667532554321059286709085635319382107945259543315113718409050183589050784623983902814810980352950612709934885022902285401543668429691833884784315099750085115026422312209066600709509503519846685210517384798828008906870652011,
  598393463762823266136505795356524789870526187786234404432548317127057843776698847317219399506084172307979887730468770789778966190544779889816538098340734916548661994940657800191511034462669790833184435563892196174190612460566385799048120123770213847271596828481180546653331624728611612672098181188657868829404536299131213332687288997047499736897381920367882854943179618296616599795760427116851770889698032997853814,
  1064957974951751615537790221676245197005634873445307853112106271283488284526933317776011583424574856560329431083487969002507476809253457395110585560830778764617022502796549325322785535385769691675136675583543493211652457977850463581925495081837336033351314578689590700847347538354727887591151151756927679545851351275180226528632816629965342422453518585297306794473030723906436544945598312847415331314245981378103693,
  594951822339243884332208052717731093582067599495132595670632422879894316639318579214539779857785503782864324035297552992962927115812712102998916433708421760212451797483607634169797453284606024777038554615225138032302838999280923701612929868153183077988525681081862592771490969946538433611319234140385426354756367938624874095099241274301594882665253605900142113266631170088623293173404743567650903899238859499671492,
  1194222468183323959492914736059650693827630588778727759046107232645815981834018577929938204216480527587930744556591495091667991464846832599954161352984384843086829469019869573974475756320425553113325599205496644198008224858952695953876871245205554849797991693390252424095392339367512633184434356278115138354865669035690433466910101169986060463554980120364308374081271126284662005487311968040816588001442602796637962,
  1029091305566461261929934639326364913663040826440800229791341051393156048720268457843940119212081162050989701587729832779598248951733781954828232633747594118287115427941686878406962945052542443277551877446076411452739693855547002590650386852036514517603843086473294593186027740764105385944698578583970790554878994724646849320016174489438422471085047610336120188027098606984413138205379574466210239579007804303508127,
  1191849042132998475895001620473965718684408910995985572457559420463422778579196753335876589426000357051587951998040089123469231550356476267987200185676219378355573368803547207131274298795845945703824769561431988563580015239954370437728864856345494642954104217173509886174431569555380191015291598037825294854443600646630788047253607467527524742000931118482620694449408512621349203173004658867485144066682784628748827,
  970389031863716605150486065044630009817228230066517577492519926785507561369144272961767824636997690339686285590338855030655816826244149609726884327695106913246645466694507621830606237533440945435039340917568601812881955433643421508704758890593220258526619793914631560745145717117521751287848547522662920248670357405062740941663190951600585074299405694204103694151300017842519153286501482870362010601685569092244922,
  614676819899383457516071329377673884910192452607281613531387884460988895195767297362927395988702367149807648418660244705028032545755310344419923630179785931041300257056402514667940468231241629056217299397298060692594595865722763609353505952064825063172289441407985606426670560414458661075331591177728848172510336494846062638279426568459476747290343010133249635564405156396412367432162312018349780540489459750904365,
  488401781205265678915248223081138579547249689349197476936326221516542752927940464400806375246219711716037199063867048455288347911547523548527185652968047865399527422110738844231932232932448073636999439941077889186949668971068084193587921280273756410661486233723415880921003479278633769959673936790278779348747362680802428776599031498292272469421892391895983330384178393156081165571296955011483123668423338977840272,
  627622794155182583953528285572608937221677503352385945300895575868075605151579471430218771794146050400485196761114729253844322735028057379567110721793934673663712667613803115857695107652025420535446661173493472412103038449621928759839396490468377576918781459080540486741632985798648825236490612574488077686503843110732734306282378223173392797143907399509763240691599931579573528384202958670585779493613161099009059,
  572844299296868364309647531584870582719124901313660489067077699562484006799637588832118859164790835538756424301885624610331542130994963399124618745100653880304099456696853141622122872427256431537034933787484295885386904660299261275212065118147213259091791981042503663640375031435799813615649395295817851664212448315365312169617775236902649596452548708588412923548537241053131309359524756101063452789394816018571928,
  614060951730204654406606152234745397429225700823685135339091451299177397781516553474882165722211760230209424085588256845208891036977386769018153615228700574824734949642788729156242789139186352192876553038763241531642435255570947211996335502971677660592839027890538479434963737445744313640125548332779517823808002509307789595422116156575957367553667525321286550219679590308705454084064638134962577578753241616773144,
  1126678610640519068678933522592565182966725938029114259687865436493623828579068805994125400872816510817684215366362954816212751903027808299924241991070066715576526322859192373083589157407532492741904596808943956417005084144548857531631644521626074817568115037108452010936444093094312130119537610742330461971770713136321320432181398040726862913305573656702022235044386597481673698579925250089245947037178565464234097,
  515403582388331972952505297004115386627761419790435992661528902673930499191995629467130823794146794408813803145054968181216261906722081611345185845718340847078562866959776086067901957584468223363209999777160964976180942268195460351888469013881615754228235470678608952079426401622723918776555216686938580707327864694788116305133273547994967901847250904032167173023043605665506569561090657240970531805456087508173581,
  4889887046663551779358702577988266792392866089756518006643136420862010349752111804329883146173420013160796147088836003123749821025750536619696270961998301644853452516581035636404807]

private def model : ClippedChartReplay 64 567 42 7 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N64 (by decide) (511/351:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1948629927999/2000000000000:ℚ),(147247210667/1250000000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(166069241331/2500000000000:ℚ),(4382696537/312500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9747701989013/10000000000000:ℚ),(11688729873/100000000000:ℚ),(4382696537/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11688729873/100000000000:ℚ),(-54309109673/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9507529985913/10000000000000:ℚ),(11688729873/100000000000:ℚ),(68808393849/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(166069241331/2500000000000:ℚ),(77573786923/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1029393182869/1250000000000:ℚ),(2096993019711/5000000000000:ℚ),(77573786923/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2108885725407/2500000000000:ℚ),(1996794300373/5000000000000:ℚ),(105048214177/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1948629927999/2000000000000:ℚ),(147247210667/1250000000000:ℚ),(77573786923/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8771147640471/10000000000000:ℚ),(97561927637/312500000000:ℚ),(77573786923/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(738814456837/1000000000000:ℚ),(1260246733501/2500000000000:ℚ),(105048214177/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1029393182869/1250000000000:ℚ),(2096993019711/5000000000000:ℚ),(4382696537/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8786568466269/10000000000000:ℚ),(77535514583/250000000000:ℚ),(2992129703/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3581570553957/5000000000000:ℚ),(263299519723/500000000000:ℚ),(66586823367/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3581570553957/5000000000000:ℚ),(263299519723/500000000000:ℚ),(2992129703/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8541256187903/10000000000000:ℚ),(77535514583/250000000000:ℚ),(68808393849/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3612466289347/5000000000000:ℚ),(1260246733501/2500000000000:ℚ),(37330841803/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8006592812809/10000000000000:ℚ),(1042686833377/2500000000000:ℚ),(68808393849/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(517020681997/625000000000:ℚ),(1996794300373/5000000000000:ℚ),(37330841803/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8902991203143/10000000000000:ℚ),(92068445859/312500000000:ℚ),(66586823367/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3594528709339/5000000000000:ℚ),(327504630231/625000000000:ℚ),(23442219339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1739297300747/2000000000000:ℚ),(92068445859/312500000000:ℚ),(118212998219/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976073641579/10000000000000:ℚ),(327504630231/625000000000:ℚ),(118212998219/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3584865101087/5000000000000:ℚ),(1996794300373/5000000000000:ℚ),(11530540061/39062500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2128486726071/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3584865101087/5000000000000:ℚ),(1996794300373/5000000000000:ℚ),(11530540061/39062500000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9507529985913/10000000000000:ℚ),(66264259427/312500000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4129192084433/5000000000000:ℚ),(1042686833377/2500000000000:ℚ),(23442219339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8771147640471/10000000000000:ℚ),(97561927637/312500000000:ℚ),(4382696537/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3801736346841/5000000000000:ℚ),(1996794300373/5000000000000:ℚ),(10421666363/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(359372996369/625000000000:ℚ),(2272932939/5000000000:ℚ),(477412904829/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7879611332309/10000000000000:ℚ),(92068445859/312500000000:ℚ),(644863582151/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3154256916211/5000000000000:ℚ),(1260246733501/2500000000000:ℚ),(644863582151/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762798854107/2500000000000:ℚ),(2272932939/5000000000:ℚ),(10421666363/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2429131502373/10000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(548828800117/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩],![⟨(1998608735997/5000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(548828800117/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(1998608735997/5000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1998608735997/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-771067/10000000:ℚ),(-8465543/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1690013/10000000:ℚ),(-1483339/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3401293/10000000:ℚ),(-2977909/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 567 42 7 :=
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
  (.leaf (decodeClippedLeaf 16 3421545379478118639845852338886488101154403773865649363362757935884163443128499195256973303018742480197191945891421733277522891818856079784201754280788923067955100145949456915334989343197285926988455522939338264975100782095770121418762241239159040 (-1038407049902953930610019/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420850369208147885531761673113851760863530398292399258198418006119616852611700262480957751704610573712363415133412443186788473919261521943792643569859363408029648290717088526479188149463941983398798457131521411520046903761530016049797687036088576 (-41527845509326141762923/10540000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420353419804378704366821512588746641999903964135333963495285023822265885008718725600635644375266707474791566723950797497091743829388955961373222152027944011212866934038726319407407212924282473014497803279364968192562275327381253414025237789286528 (-519022651312936746465009/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420206436970610090604060534427033668942086060063119601347941133658939756997359022751695611505633084964169060933038535006503186662356686159858715993393016033637617489326529322601269177423987294890139135249723315320084439503543912792902241664942208 (-1038000672561382747932681/263500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420899754190041807543221906178125414808564405363858984171784701434079901646271834643832663263833119646345993118254498804152412941893843053837299995084931847537100734885327559485467801441145352885626729325522944725961436716827160915059661022695682 (-207642218850116741269959/52700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420664680634351010733805166840622068900169267886584726720529016944550694120827669074517765341341365530542151669388238642157161554519615596774665782211140058103725543743559831759105913528456992645564184490434761921889601874126270406019174107975938 (-1038139773646180157899983/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3408999770791969097914141525305083964222678832629255525582350892513786062173434967877948447335276591900765766933877828932670604042886972985835202003220193071710317915205065789364448903302026611949436514668205785031116778823266429560051438254297346 (-1034599578117256540172139/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3409549256856328463815747814262156076373901927680075209219538744259296052240880345760547581653325627005309659784102375772136487072518356078530234591793164697114539302618100559392468879483583437135511578494730250225312639958355809414472005395415299 (-517383170323738869488889/131750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421113234839619134512371177669553485405084712805684966006806351475710255806600619051069616971661129295111045952455284746465969421413891668691211349617009366795159516713605293263448895631380700391784730433393250765013449302898568412431497741963394 (-1038275876642238290482617/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421021836157412581086854276667437732633195788967847763565450279192977754600170395236648199226749900583259106576192457133497257447675571008001999011432694430914995982619536675706851369664576270318529501241226899816697185952639338565093302066368642 (-64890508747871674706091/16468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3407485844999460117944356619301011349322301893488291355580252221833470870486971354886608577394020811946715332191507637090838667431477160531713362437490237352366991309767124156338245865700730776235447622331181586094857692227727853245078467028717828 (-4136560521469997296047/1054000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3402837926376566466948572186170905603646140751606513704286709974362089678827127225716604984172299040768249566939613810795747833876388433286976616367165794810214740015379448181606519717970023924399077579715214641761560930388845505414393678624555138 (-516364759937216700227127/131750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3414195430334820520334260355806491644178649864881829300379442642495567489177556119410755768983365301287444216601184956276945029491195110467626253408749946322065532389006086248105084189364248985061845472715787908370362547297165750473746349302747397 (-1036176413074741474190331/263500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3413882997392935751113084059637437594896208367044300094620996661050430003245821052191694889328618250759468535427407108685942218334963732141086888786107274611870445078312696145820917577191119718763964671508040724265047341768633447135279348548636933 (-259020392878156267069887/65875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3401482860818534717487769694515450108610161988193683736185690449974890541793265896295879554875010603832303045815039912560311141106137611564336135192241626909107055998731724246452839462729318315102607087653963038572068998932081850808630679234679045 (-1032318248000818149632289/263500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421244589514560798504470380736192944040322542150436006027114183582202731973310875048333291776406848461965033268570619767040802715891026403302123623704680153993101611643276624020133693131199725693836486784153770272085882499486773768513383013458048 (-259578942450183140297667/65875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419353035310927186191297402223446556274252349438958726584293064000976571093588729565745108213385881807932331537811830916645825106617133985384370485081291534988434636677214893148976036759566326665499576487973323216548748017136685335297490785407238 (-1037741695099341989142561/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3401689152515052025669745330042984167944684879121593931545025055640926432148361215560067051732406603274767226231770796551953806021608008919961421254091825778526010908751139214532168892638992869809196879419922677195445520862535439482838018940084487 (-129047607785031063611871/32937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3417579447659506716685662657187152704152979543791191681173984267820349591409337311399488626444904075188415342269719381351317822071353238376371447820755755312393763598094454426391545928013142662555946207048397359790263109327521583281536122761056519 (-1037203399457123271769041/263500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409077442741339850711434912213194974997774520730765538220134789035386097801404703199280975455776421432233451435254225321379626694485935443974035360514647858023309011602007002623410419434748764346875111274450348511605804251986690533937272983224450 (-1034623146832260454731471/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3407445836912863380498928116997793443515193184183851686308590685348078418159459885240349779645466172579567288478539586044830499171239588613017951064663725591215193516935755204648450629064735720977892386299741001345907502566466883452271312794046594 (-258531988726159005627699/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384723067010804944600186329289645478269452291972377421447619682064045250552953617425886067231341257459126989962666253334198493267423964700712610724580633267661392918291258068093201366363195483875422976995278523901134411279986989243937661622423818 (-20544636186024918565281/5270000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385633719825657771200634889056690944927137974909315342425609323026993792478345863829573041726394303195814059547947668346907178485130013859691261980094510998825235802074561497620935507288286104882804708214236808872770640394473882538712031315104010 (-1027508209277767844036199/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421224950128301337449900393875240285557276070525456697109263245981318130564422999839445702545674880321310453884206079422151180348256126854992733962475857731436089113172867694429325625359073341816832884800915438479490076767739840793134639759495435 (-519154906889067719533101/131750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420946143774826445224759631704756577040067634069193480995969614267010744456709555805198976740891859136184474001751630209819559716363806962531846726981264512761316411046500054745681855650150522831289037212172933288779296726501620996661543432884491 (-1038225175500254184111219/263500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3377639890538684524038841370251160814495000889821176924488531815512636610974457864709876865035900121069571467277065380241414449391384682763041841591629122806411277423223208127105197181885991374724971117786101674453177997801570744112258292914946177 (-41003285696570202005571/10540000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3033200635658098265667890721382920639490679642266672716038952995044990590933747815840596911107823596951311360603879483764218468927117121179965131879549305889981745859721868264509936786040762265213429927030458909768552863671851664769061774722601231 (-517782151232320741623441/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2713073013493654871631249329666096396179094910317356594983660486566781723774284251833499250315493155853321268004459345624641997835702568741847146583063264775211737362037829935885582485820373041237876140126949259379089154263644315549037734122524943 (-1038339605316203905176039/263500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411798435427787875796801033510867901660174397830266107677169108134737483873960586539234187279035733669658680691300495548518202559928021218512527888087611747486328342412835023715125496158177149306599543323876198887262273729332100376884264338985228 (-1035448932336837889268079/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419368142531126743580910401275692724953669490426867563432057107355322856770437325139360109193496648968110268235618732727408620149921875197990316408267393760432590294319384011285005143009581303504044826998194017131308762878406718392208389307904270 (-1037746253822845775764383/263500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3416398193274563008006084276297701511087503961620980544990845796295992422564890765038979040533448010574846483637834616452347892698798994931461650888773341006242362691675125537345604828891275458310856279369862544413351317089906655843340979855429906 (-1036844917626085450001487/263500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3375603567490449208734887748313597153569305244363604944456912635467894317197705553285359837590668565169544933297301177904598328360402791688513699639532729478895618568875588579225831392924231485972539293630778968030441561014471494248945491776053379 (-1024464114120962917083273/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859328836662920775828011811525986977354414141629768870822397645502300576342740801919810219978124607153961340986000863305385153644262968834675077399090802329285691894601305155921588032721029929658843769257749926043226092779386443940370434111778946 (-515248355449544519676843/131750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389516535886241298662734950979366902663546961025689871561912502648788494894889678728378057694331673291163731304310564982253734565189494863727351270680132596773739991653742772492674611479944913993911463334257118269008717017174500629146664819970176 (-1028686575684122059968159/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3135513112347255523995847572623092863069654193596563154140995777432322330212272673336239607049972040275043871322370358281354447914552689233438791645204514685335888961862766023134357216449236669247442993397367191521775878283413433401062690101719169 (-20759631553140856624071/5270000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290627251106564458482493325261893763607884733427161970923079775215102415092366350067854580494381835149163006054739445151981979013677487234118920870895853128787743656141239466496526080619408414490048714424455748368691132479483527439956269538816130 (-519098294394982456737561/131750000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3386170364752847900015059944051884562225554595896841837800515658136202794211339980409468687513975088128102529550011364327269453101828284563178460684607367140600411278265399694049369859781300682797614469242789386886539244085797932936322705860952195 (-64229442336894322143981/16468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2916869309797095447918847212787286872052526955070794508355726225692332549182333698369840960007142355517736818930612835216068054021075327535077679903893097197124449092706633191972308561756988571841903293571734423722729328497916198320596708274933889 (-259241195270102738519331/65875000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2324109733194190824618513351905768877369764536524836996590136711626815451095745441860694788277454187219065389178229330891267177492135744223700544767468733654655655719060026795454388090195589829338592560728467237314421192066568197605307984607084819 (-516785169271550295704919/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1374679158547660061945420106895704887572264226352396421779182132484928189891861195698293510714881197604045485615924614579254533458306566348966710583440465572815688435070330305590082990887506516571752123111298980511449731358707156086316003536613653 (-514251652278306211947663/131750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2500068866478623328478996870769905109502350771919853957096139801520224511260171144850967329261642676383678666491786335140777858723874782652637597748992341806580149757219534347853891717127854367610097776453174443165876464759900959482267892427350294 (-519267358523574955057317/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1710137900333725496012409109811601444713823681521659254726410184944392470989046744746548276732078598039326283499257181104824386670641210619644483951632372890978049901319652362106401186872619561529740134147533022902326538467796895880290743875993730 (-1037991109949181812093301/263500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2294942978516038754517981114115666062618932038423023407507442247541302543056068559945988688110436469031210864452668393107531480160587914677786599080341479883009337548340664836976136474154294894304770614174273395579923124386981362552407335655993472 (-25952136753146645946249/6587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886188302065708453054639429455826572188476729886138551990649796940033480021413434034912863858635860049862649059856432231671295404065861515186239600503559121094135473279110637469148197925509789240499223873205010069466257349778185205972081400381569 (-206483133216303084465957/52700000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330751819580967266415985446259315211546609886510708589671328010557705348906439926353042913328521142489248842942046189596062224978430706554691150066530165200459447024957396253443145494713409206773586650473018744900549396308501015774660414887694603 (-1026219285499929385118211/263500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3373667785597335704595039232699787259183550932738992652357528186829486301548753742885371013096814826505877489160769539508316937457551856838498732288679407797567921986134971932351306280845572300222808431077191811158421492506939947133250625985118475 (-12798457872492801316509/3293750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3201787367344383499214975913580745686543142818842516209917942568108463695797690329131649333636149001110427781294191260504467644588191450090873659996269296515810599325989132040038297838719940965300393750087566753809676134334556449943606861252722957 (-512196038357422495249683/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3203576739436219399985073977721663356724213361989528222748308650053541224107180799469691201960545326938531507096942168399068149043398069192086827973387799226304070426590963068890720439034101276657768196465376254946617675968204470363875631770599713 (-25922464626370457682009/6587500000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3081282203058506658046970761221093307454554925322053798821415489489599476529650874537707171009481053133544875135770855998840062406372404422934988692783929189199465008471330172312456151989957170397255506978952921596783375047379738469705115564544268 (-41004832018862591421243/10540000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3363483617756886607114910206960322272319119815872619970850261622354053389084778275024021560856974238731522644625190831527717658032777860380451212419815822226655905027772260807077723769719066504837348097589068889526962552670189227562445708854677778 (-1020785837802817102620129/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3145164333924770483689522731865617832397708427841193511232869313899546560585270595642618043370154110972552928120466260454679304348594438341563518950655900642030430446722931096697296398499821680682101659303581864130663776329715989857222660603109650 (-1033474944546883009164603/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411925883063022848780305936773131881473232753761266174270306079957616339394144379557659895878004824197876138882086578674352057828187441184056542413208486060863874900037375420935379977238373731594420998983517977317315853138540206577085557638922520 (-41419504832197518405507/10540000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2877503722856128104891921754925880064511801379093987115455357943778242115707101042204728009990271538442964403128462209906602188801038415956766171423852857647949672001229452995835203002064145689837691764386944414798626590724451543869244293005262979 (-1031194882414073071473543/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577653350253553172741039836201753228088719624502224892491461496449037327495136165847073164453687232534875157752929177901985546954200269078216242346192494043085461646425554210405331057783360536331683546343165020926768979088268998179585033858117906 (-518093486924983469957667/131750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2828726129355426029533466597140853643251625188225691729102831373187085338249901992591486177202332550461743745905271383762154331339376775929922933927821702086393072407107640289940965363632492782224366646523685670923176158087131497515235717082349698 (-129261805668542612515233/32937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2488660753332701039779828806449844598515798837068754888346503759624427585760903206773858928701090637165097892074554391003783605321536342173478578563105556272618792214655391887042639135723988409048473817260503411789347727082925352268946961932738834 (-517702774518703084845081/131750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2940087049536137950115090305155690584841009522008014773448725561202820878367419868634264522977945658145541722517867349808766408671549558571113991889196443341881762401079001176791503547318513786148504101735054603465661956741795470771396633530396953 (-1030140556305211448662737/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2227663129639182838999497097744385763569216762963115093765045983342469675759698608892252553480407661444506913428216689927315364915894817851232074764548954663467830992871112608325113315625677691981016414618905487959637136389430291640450274472952088 (-51813075998190583272651/13175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2462883173271648242553350023618549291205724956040213112838042948218113169235100781963629085067742400321009425955574518794229272004607934651976343214519876549742568623194848057269497367254584808618059141536780335940958864075671609175709180623245442 (-205471538896088791175043/52700000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2917288352829111783423903768192056485110732825109931648475015051534495772750136141223566802485499889027303002317175744591887742548521828816151452941882177024141381451908268690643780411129444655533599465562848857641536980827338613387561490740678923 (-4022655996129069347847/1029296875000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182744924658373687023639990898352931018568805130470473466888606636163837919332756229379916413583804763416885457565934384971132112397508700204945035999747796255495309149714610193580050244506565436737248415325160582156013915809941813046352856776971 (-16192200429497023890669/4117187500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3386169583344906497472051751051561812385740787016405754754560250271247091476608636182409131513022677359266868766349971594286710407197346297367658063985499616269537699005856737269230373888541446158120350224700998187548490699687347840021326115598465 (-256917709090725322892667/65875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3163041515041703716226798458066349843335850633678487639958771542985324980582300731354701881386847943939484998614133951136020734562142947340252362504786755974910956696879568857434397520016161779800327938791157823873028087549377519487237419043635471 (-259339709913778756782867/65875000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2947864845574258764793165550150417681024261174041732895506057589575221874405566684834464011129712595098486910130775587430798931169347209503033169481333944801154705528812895277241106389636179897506891874647325351508868219517263640312559325644886146 (-20691369880053004687659/5270000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3377219649347824974658734255144240418608849098169082192226476359114936035338248254142994857328875453614345574420315756772361117644588098167117933921669774662368882033387293171144915945821186294439587678850099041127010354894463474338696508127998220 (-1024954603109796886483107/263500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2750798320977996895466738629740848008814021037943862788536841715995197556806922051787300201849341787040061387718245892187322703062387854718972666284972063459763220262802381289641695769025340976617756433985867909182534083645511921601032871430385792 (-64733622439943626192029/16468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2436396178987573142759024454662201852093545637941593151863988113037339614725551688965247239528241611314110149828763583567450390226104025793539480912053464911650765853763687983248927451372184530219150748147897932386613866753655112395841108388991106 (-258988633700333524531473/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2454845559093027408083012274085083489763497753065552673292273337434558006431590404613200154878397195295783383543124633614895632900236163186548657640623460777916895272993639154990620223655038544224475585758631575792721113184106300833766015081115778 (-102108100685511769384089/26350000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2350033592821864177695098206970332501389638767812828910588646328803070425231487388001298322673464645519730095464479401856875367679128377351453626923973763165518587893974233954264510138668543122971099258852246199715625319519256551612711607719858456 (-1035280114058294645720109/263500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3163572455690921570461589326969234239584689047811081284615975445268021391132859456672298509426030215955586523727813344454632529836420054845292886383330809773222089283242547546940309159297726981115491051078904486305069030072698270480614173769187595 (-103759002557665666749843/26350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3163043989500184886006383628511460745936297252281342039432717421976532267376678831235427251881175062659662116472739176959937247683659777211485324064498140375801238288336944197326514747214170771117627029006512536697845698557949606527518450465206402 (-127677074183154331644441/32937500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356355145671098746626557329849610421585224301430307689704374159489669238479022173946754974604601455085296482217903377700717116435406415277740304541813070168138892001495155711669948714757910021698695608570782566710764908865799480876432190183813250 (-31984799856151358950419/8234375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084210633506452397932377826234576346897518904872099673990772673081467640182535490764129676588122343254298258630600515440987873237068828897102667233378890409432113372541224157352066870151202163939147209747464937716807345054796831401960373788274974 (-1035240376369332975365973/263500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2668431776883573293439942166757136299061030491041500604237356378160618361302686077262595601192920157158107048655192083249559838675052949689950828189127397811610799537138721354029857651222567268019863217076375394451335583818730680713476066426089758 (-1037873679865763992191759/263500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2313987921707461568864088337731510105550232501719758924526429486351494096989726051494449487111633469605718242526399131407348426448384848258152825380708730814438410442603149859640405419385011632629965789486474548867190616247562774287754111088296066 (-25808944393118094480183/6587500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2126539460945069270179819985914044214256410254500614807529995650062860247179670714331311780229573972722027238361002141816454236675554444622083491275890655305188797549999221925507721059027842308906143117482024410111766445379776291377357282894565504 (-1661266115899963693041/421600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920833195257510203900609227927794122118967341743292053947663570057885704821658091393303254877102248203317601646107477404420548006937446597757862631310553811256571613811189312246224913893690031849861740825041514294142848228400645740517536348545153 (-51886179901644005939223/13175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2033743829714445547691425748126043294754143352055654021044853259934472759761872374506873958724639235318003292950083269778116299709198784552608963424364742030678470548472258110701423336004393444007165787314333216635913564620513942492602673171468418 (-207520867578840986580087/52700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1576682436188871969104944557776911384015278955351629271582025365026688024123260116881363743964798216345669465950654170588923357847637827634380383759626490508375946650612015564066797973362144084677853555390601503437606984556574358487080801514483842 (-41458592944322015315541/10540000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1204054410762600187742274228186480231020320091839843155779560894220635268244553431592840435355987305568099963212395825523770739996283693702354194231007964854944483638984187619755768852948181229743614115562149046220533010055015712098438872523935874 (-508447363273116215873163/131750000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3128584836976042051691561405761668659855367922629080990214214673737801566615560142447274228148348793692916093922786631574126015793239826796807509111056515358086766563567735332830568292922768610946506294797159416484008431260276391686303166112256286 (-25417071038246096086413/6587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274229573088238896511718163472377291288932578787303437138939738004940101500873331609827999340350027057998392298489373974211769759785402734667459064756865776150535857782580272633067722193753437062037028134536885226744802267304055895446525536305282 (-51211220208906000085557/13175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1444761605146972711682510966542943914482497880327514255670146934409123726347622368011600260160035047975814722719269410370852293695505001708600654874018986693072012980103614193012801798897956115001031738022121071530551226957638485105301353684275486 (-259488734124335214683373/65875000000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤567) (j : Fin n) :
    Fin 567 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough567 : ∀ j : Fin 55,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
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
  by_cases h567 : j.val<567
  · let offset : Fin 55 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough567 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 567 42 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421545379478118639845852338886488101154403773865649363362757935884163443128499195256973303018742480197191945891421733277522891818856079784201754280788923067955100145949456915334989343197285926988455522939338264975100782095770121418762241239159040 (-1038407049902953930610019/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420850369208147885531761673113851760863530398292399258198418006119616852611700262480957751704610573712363415133412443186788473919261521943792643569859363408029648290717088526479188149463941983398798457131521411520046903761530016049797687036088576 (-41527845509326141762923/10540000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420353419804378704366821512588746641999903964135333963495285023822265885008718725600635644375266707474791566723950797497091743829388955961373222152027944011212866934038726319407407212924282473014497803279364968192562275327381253414025237789286528 (-519022651312936746465009/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420206436970610090604060534427033668942086060063119601347941133658939756997359022751695611505633084964169060933038535006503186662356686159858715993393016033637617489326529322601269177423987294890139135249723315320084439503543912792902241664942208 (-1038000672561382747932681/263500000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 567 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3420899754190041807543221906178125414808564405363858984171784701434079901646271834643832663263833119646345993118254498804152412941893843053837299995084931847537100734885327559485467801441145352885626729325522944725961436716827160915059661022695682 (-207642218850116741269959/52700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420664680634351010733805166840622068900169267886584726720529016944550694120827669074517765341341365530542151669388238642157161554519615596774665782211140058103725543743559831759105913528456992645564184490434761921889601874126270406019174107975938 (-1038139773646180157899983/263500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3408999770791969097914141525305083964222678832629255525582350892513786062173434967877948447335276591900765766933877828932670604042886972985835202003220193071710317915205065789364448903302026611949436514668205785031116778823266429560051438254297346 (-1034599578117256540172139/263500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 567 42 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3409549256856328463815747814262156076373901927680075209219538744259296052240880345760547581653325627005309659784102375772136487072518356078530234591793164697114539302618100559392468879483583437135511578494730250225312639958355809414472005395415299 (-517383170323738869488889/131750000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 567 42 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421113234839619134512371177669553485405084712805684966006806351475710255806600619051069616971661129295111045952455284746465969421413891668691211349617009366795159516713605293263448895631380700391784730433393250765013449302898568412431497741963394 (-1038275876642238290482617/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3421021836157412581086854276667437732633195788967847763565450279192977754600170395236648199226749900583259106576192457133497257447675571008001999011432694430914995982619536675706851369664576270318529501241226899816697185952639338565093302066368642 (-64890508747871674706091/16468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3407485844999460117944356619301011349322301893488291355580252221833470870486971354886608577394020811946715332191507637090838667431477160531713362437490237352366991309767124156338245865700730776235447622331181586094857692227727853245078467028717828 (-4136560521469997296047/1054000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3402837926376566466948572186170905603646140751606513704286709974362089678827127225716604984172299040768249566939613810795747833876388433286976616367165794810214740015379448181606519717970023924399077579715214641761560930388845505414393678624555138 (-516364759937216700227127/131750000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3414195430334820520334260355806491644178649864881829300379442642495567489177556119410755768983365301287444216601184956276945029491195110467626253408749946322065532389006086248105084189364248985061845472715787908370362547297165750473746349302747397 (-1036176413074741474190331/263500000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 567 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3413882997392935751113084059637437594896208367044300094620996661050430003245821052191694889328618250759468535427407108685942218334963732141086888786107274611870445078312696145820917577191119718763964671508040724265047341768633447135279348548636933 (-259020392878156267069887/65875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3401482860818534717487769694515450108610161988193683736185690449974890541793265896295879554875010603832303045815039912560311141106137611564336135192241626909107055998731724246452839462729318315102607087653963038572068998932081850808630679234679045 (-1032318248000818149632289/263500000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 567 42 7 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 567 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3421244589514560798504470380736192944040322542150436006027114183582202731973310875048333291776406848461965033268570619767040802715891026403302123623704680153993101611643276624020133693131199725693836486784153770272085882499486773768513383013458048 (-259578942450183140297667/65875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419353035310927186191297402223446556274252349438958726584293064000976571093588729565745108213385881807932331537811830916645825106617133985384370485081291534988434636677214893148976036759566326665499576487973323216548748017136685335297490785407238 (-1037741695099341989142561/263500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 567 42 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3401689152515052025669745330042984167944684879121593931545025055640926432148361215560067051732406603274767226231770796551953806021608008919961421254091825778526010908751139214532168892638992869809196879419922677195445520862535439482838018940084487 (-129047607785031063611871/32937500000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 567 42 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3417579447659506716685662657187152704152979543791191681173984267820349591409337311399488626444904075188415342269719381351317822071353238376371447820755755312393763598094454426391545928013142662555946207048397359790263109327521583281536122761056519 (-1037203399457123271769041/263500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 567 42 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409077442741339850711434912213194974997774520730765538220134789035386097801404703199280975455776421432233451435254225321379626694485935443974035360514647858023309011602007002623410419434748764346875111274450348511605804251986690533937272983224450 (-1034623146832260454731471/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3407445836912863380498928116997793443515193184183851686308590685348078418159459885240349779645466172579567288478539586044830499171239588613017951064663725591215193516935755204648450629064735720977892386299741001345907502566466883452271312794046594 (-258531988726159005627699/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384723067010804944600186329289645478269452291972377421447619682064045250552953617425886067231341257459126989962666253334198493267423964700712610724580633267661392918291258068093201366363195483875422976995278523901134411279986989243937661622423818 (-20544636186024918565281/5270000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385633719825657771200634889056690944927137974909315342425609323026993792478345863829573041726394303195814059547947668346907178485130013859691261980094510998825235802074561497620935507288286104882804708214236808872770640394473882538712031315104010 (-1027508209277767844036199/263500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3421224950128301337449900393875240285557276070525456697109263245981318130564422999839445702545674880321310453884206079422151180348256126854992733962475857731436089113172867694429325625359073341816832884800915438479490076767739840793134639759495435 (-519154906889067719533101/131750000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 567 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3420946143774826445224759631704756577040067634069193480995969614267010744456709555805198976740891859136184474001751630209819559716363806962531846726981264512761316411046500054745681855650150522831289037212172933288779296726501620996661543432884491 (-1038225175500254184111219/263500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3377639890538684524038841370251160814495000889821176924488531815512636610974457864709876865035900121069571467277065380241414449391384682763041841591629122806411277423223208127105197181885991374724971117786101674453177997801570744112258292914946177 (-41003285696570202005571/10540000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3033200635658098265667890721382920639490679642266672716038952995044990590933747815840596911107823596951311360603879483764218468927117121179965131879549305889981745859721868264509936786040762265213429927030458909768552863671851664769061774722601231 (-517782151232320741623441/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2713073013493654871631249329666096396179094910317356594983660486566781723774284251833499250315493155853321268004459345624641997835702568741847146583063264775211737362037829935885582485820373041237876140126949259379089154263644315549037734122524943 (-1038339605316203905176039/263500000000000000000000:ℚ) true))))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 567 42 7 :=
  .split 1 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 567 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3411798435427787875796801033510867901660174397830266107677169108134737483873960586539234187279035733669658680691300495548518202559928021218512527888087611747486328342412835023715125496158177149306599543323876198887262273729332100376884264338985228 (-1035448932336837889268079/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419368142531126743580910401275692724953669490426867563432057107355322856770437325139360109193496648968110268235618732727408620149921875197990316408267393760432590294319384011285005143009581303504044826998194017131308762878406718392208389307904270 (-1037746253822845775764383/263500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 567 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3416398193274563008006084276297701511087503961620980544990845796295992422564890765038979040533448010574846483637834616452347892698798994931461650888773341006242362691675125537345604828891275458310856279369862544413351317089906655843340979855429906 (-1036844917626085450001487/263500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3375603567490449208734887748313597153569305244363604944456912635467894317197705553285359837590668565169544933297301177904598328360402791688513699639532729478895618568875588579225831392924231485972539293630778968030441561014471494248945491776053379 (-1024464114120962917083273/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859328836662920775828011811525986977354414141629768870822397645502300576342740801919810219978124607153961340986000863305385153644262968834675077399090802329285691894601305155921588032721029929658843769257749926043226092779386443940370434111778946 (-515248355449544519676843/131750000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389516535886241298662734950979366902663546961025689871561912502648788494894889678728378057694331673291163731304310564982253734565189494863727351270680132596773739991653742772492674611479944913993911463334257118269008717017174500629146664819970176 (-1028686575684122059968159/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3135513112347255523995847572623092863069654193596563154140995777432322330212272673336239607049972040275043871322370358281354447914552689233438791645204514685335888961862766023134357216449236669247442993397367191521775878283413433401062690101719169 (-20759631553140856624071/5270000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290627251106564458482493325261893763607884733427161970923079775215102415092366350067854580494381835149163006054739445151981979013677487234118920870895853128787743656141239466496526080619408414490048714424455748368691132479483527439956269538816130 (-519098294394982456737561/131750000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 567 42 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3386170364752847900015059944051884562225554595896841837800515658136202794211339980409468687513975088128102529550011364327269453101828284563178460684607367140600411278265399694049369859781300682797614469242789386886539244085797932936322705860952195 (-64229442336894322143981/16468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2916869309797095447918847212787286872052526955070794508355726225692332549182333698369840960007142355517736818930612835216068054021075327535077679903893097197124449092706633191972308561756988571841903293571734423722729328497916198320596708274933889 (-259241195270102738519331/65875000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2324109733194190824618513351905768877369764536524836996590136711626815451095745441860694788277454187219065389178229330891267177492135744223700544767468733654655655719060026795454388090195589829338592560728467237314421192066568197605307984607084819 (-516785169271550295704919/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1374679158547660061945420106895704887572264226352396421779182132484928189891861195698293510714881197604045485615924614579254533458306566348966710583440465572815688435070330305590082990887506516571752123111298980511449731358707156086316003536613653 (-514251652278306211947663/131750000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2500068866478623328478996870769905109502350771919853957096139801520224511260171144850967329261642676383678666491786335140777858723874782652637597748992341806580149757219534347853891717127854367610097776453174443165876464759900959482267892427350294 (-519267358523574955057317/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1710137900333725496012409109811601444713823681521659254726410184944392470989046744746548276732078598039326283499257181104824386670641210619644483951632372890978049901319652362106401186872619561529740134147533022902326538467796895880290743875993730 (-1037991109949181812093301/263500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2294942978516038754517981114115666062618932038423023407507442247541302543056068559945988688110436469031210864452668393107531480160587914677786599080341479883009337548340664836976136474154294894304770614174273395579923124386981362552407335655993472 (-25952136753146645946249/6587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886188302065708453054639429455826572188476729886138551990649796940033480021413434034912863858635860049862649059856432231671295404065861515186239600503559121094135473279110637469148197925509789240499223873205010069466257349778185205972081400381569 (-206483133216303084465957/52700000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 567 42 7 :=
  .split 1 false packedTree25 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 567 42 7 :=
  .split 0 false packedTree24 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 567 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3330751819580967266415985446259315211546609886510708589671328010557705348906439926353042913328521142489248842942046189596062224978430706554691150066530165200459447024957396253443145494713409206773586650473018744900549396308501015774660414887694603 (-1026219285499929385118211/263500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3373667785597335704595039232699787259183550932738992652357528186829486301548753742885371013096814826505877489160769539508316937457551856838498732288679407797567921986134971932351306280845572300222808431077191811158421492506939947133250625985118475 (-12798457872492801316509/3293750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3201787367344383499214975913580745686543142818842516209917942568108463695797690329131649333636149001110427781294191260504467644588191450090873659996269296515810599325989132040038297838719940965300393750087566753809676134334556449943606861252722957 (-512196038357422495249683/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3203576739436219399985073977721663356724213361989528222748308650053541224107180799469691201960545326938531507096942168399068149043398069192086827973387799226304070426590963068890720439034101276657768196465376254946617675968204470363875631770599713 (-25922464626370457682009/6587500000000000000000:ℚ) true))))

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3081282203058506658046970761221093307454554925322053798821415489489599476529650874537707171009481053133544875135770855998840062406372404422934988692783929189199465008471330172312456151989957170397255506978952921596783375047379738469705115564544268 (-41004832018862591421243/10540000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 567 42 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3363483617756886607114910206960322272319119815872619970850261622354053389084778275024021560856974238731522644625190831527717658032777860380451212419815822226655905027772260807077723769719066504837348097589068889526962552670189227562445708854677778 (-1020785837802817102620129/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3145164333924770483689522731865617832397708427841193511232869313899546560585270595642618043370154110972552928120466260454679304348594438341563518950655900642030430446722931096697296398499821680682101659303581864130663776329715989857222660603109650 (-1033474944546883009164603/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411925883063022848780305936773131881473232753761266174270306079957616339394144379557659895878004824197876138882086578674352057828187441184056542413208486060863874900037375420935379977238373731594420998983517977317315853138540206577085557638922520 (-41419504832197518405507/10540000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2877503722856128104891921754925880064511801379093987115455357943778242115707101042204728009990271538442964403128462209906602188801038415956766171423852857647949672001229452995835203002064145689837691764386944414798626590724451543869244293005262979 (-1031194882414073071473543/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577653350253553172741039836201753228088719624502224892491461496449037327495136165847073164453687232534875157752929177901985546954200269078216242346192494043085461646425554210405331057783360536331683546343165020926768979088268998179585033858117906 (-518093486924983469957667/131750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2828726129355426029533466597140853643251625188225691729102831373187085338249901992591486177202332550461743745905271383762154331339376775929922933927821702086393072407107640289940965363632492782224366646523685670923176158087131497515235717082349698 (-129261805668542612515233/32937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2488660753332701039779828806449844598515798837068754888346503759624427585760903206773858928701090637165097892074554391003783605321536342173478578563105556272618792214655391887042639135723988409048473817260503411789347727082925352268946961932738834 (-517702774518703084845081/131750000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2940087049536137950115090305155690584841009522008014773448725561202820878367419868634264522977945658145541722517867349808766408671549558571113991889196443341881762401079001176791503547318513786148504101735054603465661956741795470771396633530396953 (-1030140556305211448662737/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2227663129639182838999497097744385763569216762963115093765045983342469675759698608892252553480407661444506913428216689927315364915894817851232074764548954663467830992871112608325113315625677691981016414618905487959637136389430291640450274472952088 (-51813075998190583272651/13175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2462883173271648242553350023618549291205724956040213112838042948218113169235100781963629085067742400321009425955574518794229272004607934651976343214519876549742568623194848057269497367254584808618059141536780335940958864075671609175709180623245442 (-205471538896088791175043/52700000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 567 42 7 :=
  .split 1 false packedTree36 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 567 42 7 :=
  .split 0 false packedTree35 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 567 42 7 :=
  .split 2 true packedTree34 packedTree43

private theorem packedTree44OK : packedTree44.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 567 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2917288352829111783423903768192056485110732825109931648475015051534495772750136141223566802485499889027303002317175744591887742548521828816151452941882177024141381451908268690643780411129444655533599465562848857641536980827338613387561490740678923 (-4022655996129069347847/1029296875000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182744924658373687023639990898352931018568805130470473466888606636163837919332756229379916413583804763416885457565934384971132112397508700204945035999747796255495309149714610193580050244506565436737248415325160582156013915809941813046352856776971 (-16192200429497023890669/4117187500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3386169583344906497472051751051561812385740787016405754754560250271247091476608636182409131513022677359266868766349971594286710407197346297367658063985499616269537699005856737269230373888541446158120350224700998187548490699687347840021326115598465 (-256917709090725322892667/65875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3163041515041703716226798458066349843335850633678487639958771542985324980582300731354701881386847943939484998614133951136020734562142947340252362504786755974910956696879568857434397520016161779800327938791157823873028087549377519487237419043635471 (-259339709913778756782867/65875000000000000000000:ℚ) true))))

private theorem packedTree45OK : packedTree45.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 2947864845574258764793165550150417681024261174041732895506057589575221874405566684834464011129712595098486910130775587430798931169347209503033169481333944801154705528812895277241106389636179897506891874647325351508868219517263640312559325644886146 (-20691369880053004687659/5270000000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 3377219649347824974658734255144240418608849098169082192226476359114936035338248254142994857328875453614345574420315756772361117644588098167117933921669774662368882033387293171144915945821186294439587678850099041127010354894463474338696508127998220 (-1024954603109796886483107/263500000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 567 42 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2750798320977996895466738629740848008814021037943862788536841715995197556806922051787300201849341787040061387718245892187322703062387854718972666284972063459763220262802381289641695769025340976617756433985867909182534083645511921601032871430385792 (-64733622439943626192029/16468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2436396178987573142759024454662201852093545637941593151863988113037339614725551688965247239528241611314110149828763583567450390226104025793539480912053464911650765853763687983248927451372184530219150748147897932386613866753655112395841108388991106 (-258988633700333524531473/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2454845559093027408083012274085083489763497753065552673292273337434558006431590404613200154878397195295783383543124633614895632900236163186548657640623460777916895272993639154990620223655038544224475585758631575792721113184106300833766015081115778 (-102108100685511769384089/26350000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2350033592821864177695098206970332501389638767812828910588646328803070425231487388001298322673464645519730095464479401856875367679128377351453626923973763165518587893974233954264510138668543122971099258852246199715625319519256551612711607719858456 (-1035280114058294645720109/263500000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 567 42 7 :=
  .split 1 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 567 42 7 :=
  .split 0 false packedTree45 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 567 42 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3163572455690921570461589326969234239584689047811081284615975445268021391132859456672298509426030215955586523727813344454632529836420054845292886383330809773222089283242547546940309159297726981115491051078904486305069030072698270480614173769187595 (-103759002557665666749843/26350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3163043989500184886006383628511460745936297252281342039432717421976532267376678831235427251881175062659662116472739176959937247683659777211485324064498140375801238288336944197326514747214170771117627029006512536697845698557949606527518450465206402 (-127677074183154331644441/32937500000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 567 42 7 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 567 42 7 :=
  .split 1 true packedTree44 packedTree53

private theorem packedTree54OK : packedTree54.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 567 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3356355145671098746626557329849610421585224301430307689704374159489669238479022173946754974604601455085296482217903377700717116435406415277740304541813070168138892001495155711669948714757910021698695608570782566710764908865799480876432190183813250 (-31984799856151358950419/8234375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084210633506452397932377826234576346897518904872099673990772673081467640182535490764129676588122343254298258630600515440987873237068828897102667233378890409432113372541224157352066870151202163939147209747464937716807345054796831401960373788274974 (-1035240376369332975365973/263500000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 2668431776883573293439942166757136299061030491041500604237356378160618361302686077262595601192920157158107048655192083249559838675052949689950828189127397811610799537138721354029857651222567268019863217076375394451335583818730680713476066426089758 (-1037873679865763992191759/263500000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 2313987921707461568864088337731510105550232501719758924526429486351494096989726051494449487111633469605718242526399131407348426448384848258152825380708730814438410442603149859640405419385011632629965789486474548867190616247562774287754111088296066 (-25808944393118094480183/6587500000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 567 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2126539460945069270179819985914044214256410254500614807529995650062860247179670714331311780229573972722027238361002141816454236675554444622083491275890655305188797549999221925507721059027842308906143117482024410111766445379776291377357282894565504 (-1661266115899963693041/421600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920833195257510203900609227927794122118967341743292053947663570057885704821658091393303254877102248203317601646107477404420548006937446597757862631310553811256571613811189312246224913893690031849861740825041514294142848228400645740517536348545153 (-51886179901644005939223/13175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2033743829714445547691425748126043294754143352055654021044853259934472759761872374506873958724639235318003292950083269778116299709198784552608963424364742030678470548472258110701423336004393444007165787314333216635913564620513942492602673171468418 (-207520867578840986580087/52700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1576682436188871969104944557776911384015278955351629271582025365026688024123260116881363743964798216345669465950654170588923357847637827634380383759626490508375946650612015564066797973362144084677853555390601503437606984556574358487080801514483842 (-41458592944322015315541/10540000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 1204054410762600187742274228186480231020320091839843155779560894220635268244553431592840435355987305568099963212395825523770739996283693702354194231007964854944483638984187619755768852948181229743614115562149046220533010055015712098438872523935874 (-508447363273116215873163/131750000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 567 42 7 :=
  .split 0 false packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 567 42 7 :=
  .split 2 false packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 567 42 7 :=
  .split 1 false packedTree55 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 567 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3128584836976042051691561405761668659855367922629080990214214673737801566615560142447274228148348793692916093922786631574126015793239826796807509111056515358086766563567735332830568292922768610946506294797159416484008431260276391686303166112256286 (-25417071038246096086413/6587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274229573088238896511718163472377291288932578787303437138939738004940101500873331609827999340350027057998392298489373974211769759785402734667459064756865776150535857782580272633067722193753437062037028134536885226744802267304055895446525536305282 (-51211220208906000085557/13175000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 567 42 7 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 567 42 7 :=
  .leaf (decodeClippedLeaf 16 1444761605146972711682510966542943914482497880327514255670146934409123726347622368011600260160035047975814722719269410370852293695505001708600654874018986693072012980103614193012801798897956115001031738022121071530551226957638485105301353684275486 (-259488734124335214683373/65875000000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 567 42 7 :=
  .split 1 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 567 42 7 :=
  .split 0 true packedTree54 packedTree67

private theorem packedTree68OK : packedTree68.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree67OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree68 from rfl]
  exact packedTree68OK

private theorem numeric310Clipped331B2S14Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (51/16:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S14Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ))
    (hk : (60969263/52700000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(51/16:ℚ), (511/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient29 (60969263/52700000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (113933/500000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S14Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-771067/10000000:ℚ),(-8465543/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-771067/10000000:ℚ),(-8465543/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8465543/10000000:ℚ) (771067/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell29Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1690013/10000000:ℚ),(-1483339/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1690013/10000000:ℚ),(-1483339/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1483339/2000000:ℚ) (1690013/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell29Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3401293/10000000:ℚ),(-2977909/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3401293/10000000:ℚ),(-2977909/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (2977909/5000000:ℚ) (3401293/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell29Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩

private theorem physical310Clipped331B2S14Grouped4Support16Ordered (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ))
    (hk : (60969263/52700000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((613807863/263500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S14Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ))
    (hk : (60969263/52700000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S14Grouped4Support16Ordered

#print axioms solution
