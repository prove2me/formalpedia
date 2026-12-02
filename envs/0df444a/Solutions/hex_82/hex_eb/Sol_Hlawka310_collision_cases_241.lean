-- Prove2me | solution 1 for Hlawka310.collision_cases_241
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:51:47.591509+00:00
-- url     : https://prove2.me/submissions/9cfc7fab-dca5-4765-aada-f9afac6457ed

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

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[88612663244271917249900265565212038992431580896150820559947553456926187606349539656230271086880390283722914219843953891560053477402426442774687907241866390122071647337185135176449719313909792163990175205190729755862404305965044678852070746923598839368462862552712819492487027811308322672695433004360222200415330687589904133882941590644081204577439353516027659114008903688740536287827098392542942995617601392440025,
  599451589438257441179416745371344464468671241774401965165353144713848209232356031440368023574300351992815232922425045222107725369146200577968883073128476359586738996782735360229619686741987348107482109082303140960803537390575167573463237895625489710783604202280828379487961720224569115313255253499872813108431766048492565901629588000687460519323626832380033242252207801927591136959002883293779742445594656870087045,
  350465675718658180218886863414400774230252621805713834193254143587020825507432142054626418577503766698559393576212790744135971230734141802262213130605116585342359381382924589431117196412707392253076688077127377852235009832038212184526198577669684182335545926630923413369768404010521636696426419450941370875836068198304439064622816690669652871926910605306731583827267091800994146773053416280217130014595563925342580,
  629834025514385195593134660680846110295716665698767960994129755476492802160341699982383812510766901386005763707468732614252742245138012667084775139141685698778945962687444607278414424492318150984130390983419226676954413856773763698795634513708585878464722196898842918923969493484794815499046465165302971003534311107807082475261020609985860866566138131064601619046037368060005150115946232950281091554998372436195812,
  71362149879018903566538369201216633519667362899122596585282817165023381416118908888533529753117015055648724000019326160153957684283001908008388658767926307871609693607517877826421048477470127104808720474228382275110048895968585725483801743708513248773398707886985791665701336659512794262934581414070254508370078206688666637261927336732416619258641242582526316942649160288888871784920811545866221731339580919862495,
  183016550110840110104693455249459199197678857726047339702965715210454129375193743613144552039191633839840841278775557662590478425532115547226986147597244918083997316778449425589409557909600891543058525793271083871728283834042971183410399268612724864724933721817468383725842942929160399164693202922939392496879099789060474285955884734773619436972731664744697711851364037870986955026631913570167793393367047140407010,
  98849487586872095237482156867982640543936996104973192778203796404303370557594981060662882327661352779883509119193738007826272779013681420983589732632508108681114755440694914715844370923562635849304849437384874511340453115146008690221522493388299222396542828207567360067048346367958166556032632958623542051045369382411878102304413862876081666669737835973218983571588300227467377060070479018455610351367998075130320,
  161135194859709517725323298161305638162719551970270561142514498145300743876560145619179799625083276452403829573330324288939762342617413794902628969534433650211046190091709241278902566077457395658511221674020650370099209488231398517744793250644119637270842131011397010606261008498511879735522829309696485803978642492363966828675180525214232785920639313542726208300135133640698824386584376306896131116298004759513793,
  74138896445030765112658113710953860745775371262617458714014559286519668656371332758265300221493281019781244425573019883239729860217941668639006094409329033047182311688197035136220301443432319618109902230727667424328182656664698280061438854827156902531114161720010973921709681423637253728709903512491898032648603578694675159025183165803158620626729011057740545612814775933021031570410055517733773401083478538328945,
  615036720972382812625292557114101425668020334344519694431545986820666488826701225822175824282314703993109413606290219922367923099145380426587351968415299349455379904240657991157429353580834594928082217332683749737146308322147396230765489455068495977742580680513990465089956701609014848181614286964448726914695713016753534907820692138093891636631672451051540672346480265465422412539395046037686883711671525174466122,
  212268888124780334056252920226243068154173950696515895985155842956419843253857648463763861969339841226364504267388363259705682460009211159768007278645210364198031506111343201944178062859052592229653576949068828306351617903469708456527433019588262564048928346872073839757315213512661540079609605744396182889599511391968190880466527565411090537887517664904229507478810984680146864626717905204775875124791117114165214,
  558095319637144416527023920451517272298349599058703725157076539162074338921046286732826155121040655714356781647836106855890140180545090943432451147263433841345683735127146719628658344925693137747069727710747329837213630951659554382161858320358302953961440813450319444840443092436895209422796686217867049202160419863687398796990698321760485522343256561095535060483378981010435821111339460759378311301089305554976485,
  731048525461269204172027107203365817212535461737872781713820060085844783103712688235855248514130862220705619118044614397831231558750588399036967679033896305415219573433357185239776685425403107844365320850778006458486600148453880732350687633682953342952662771852048043600840775750714605908696886075855476539735653846299031041293096983984561905597334883773364915183746176293390342541974525576297737808032274021104198,
  185993131538250366287064260048761139138650652889179138643341933977082347491575181088780914926344566302210790717637119690781398324693717058210607728369667257686887736890523784896219143523506317137360744549293749388009003132520466825165731091869670068547384759103694618338654904196053229275196185691745202937429736350012593410115216543867913492458009791059967258907747546124992713626676354627001390768084446889907858,
  744687707026156920992903124290443243249666301935160880472271213793666147077997683221181743897596401990866776024423253951598155493741258270981462842622525748309916893890070448336364824655469312179602047266190562995225350423464763925378138526489859578236708522985474120075606474950751737479351015583839419879154716431648961036591070621724991210314486360228775291299609439874388596568315500453059793837946489894721155,
  56550943010795684665820158923389504286874059688716302371168920028661897302202957872043662040220590832401413018266528962464633114810483765899911112055888392217486149865086210482736293068346566842755105480332852435457285500354600728319577801603020893457423060760674087498782159287506283640967496947165081294897626066441791935924921731870763965499681271259934670275467174494727266798719275604295209496145144418512064,
  227178458392860644524710908837337364428050319017422847629801081086772413713099080973880240341385859011527170784951124326921456657439623071902742422358499414472645684646365427337756205393129367929735395997868093640773566009722997035706931387761761511260545099215022569405972304856064668898933341555357021818462833128522925019704611608551789568112884687522972913772949873940104643904972459153988256207920959501772296,
  79544315508857482082740322390281361085754641981192140648065346207880392812491172546242954830127568228351402807591186914591981970573292292189863587012579877871596254934718982514165228914436229232649340908394006019843612942241117156081949859009704928842115736245832803612020174195335845010215872439022088867189641204511540019107649656006795103334244562121942937263039553962165686703842736690618758301663095051061065,
  96173019048619559017326964902304257769190535477623263598396816045264552790957694184227715422171557987751509592547247099794654283839195193044403641428103108585679156718946024268399777941067344488273270788089858808774732794493231688751127823701630434953668459131939909952745267876378780778488045626767468762676311858071347918188324087810278410136846524289343552373055526652314682406529852016205571937385756616312213,
  614070535155954739232949220409547924735251861688638162388801496815380669687620410646875321900544287990300880841253219478639659721870440897814021551974533451128308434819186844330998877411255587055955798010746466129479192491518099381432609483534515401756128775764309551404110114825077197829142947791083650996395494839376948525677741259381888988219061379794642736550634053319954938433623068440877867021654165352463611,
  28862809355989310626730787805139154358325152304955508089956169657340981544024801836993038428658057507411141979620926077561645721226756808214479981683711016936324633744504416942315809102530447690001000191674423868949898559706046454359579720061820511589479333898786775120847594730003506856538756217953092230404161513006963744399157300562819532356715641859370493475821003145678369176203694888470023295287089764864289,
  29112262165752317963129083108862039526507900949600845457474030830305139113594989479673815785956918040932072343326810951502960940853216972615557098386193388786888687784210090745592462251521739903860197002982384786758288090618591656206740967346100338142891924801855980713459324082791031114059471850098465291155234]

private def model : ClippedChartReplay 64 348 36 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 348 36 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 606842345662933265263558771396552694761477327642688287412375073446666871367987342537067896278358552729263374677911548944539344840183257180810086033291272189955453435359781720430880506247374916858646925549031342274244223490000455688226520623382784 (-1876038735685483659/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 575750201817287113967147211204765261286685755471002274654337875620635057598712192556815299540830409649611924373991327839948852751944153462759716134272231797690544492447866921412766793307059586116647180056299961986291597708459555812599763208302722 (-376111509851315658393/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 843622860954280936192892834511067575904017521728302066557742930146808967248065525005077126007929154383877273640523074831026978812356594329663910983194184949256824906208032312540435263636081486337030427386788527604959082456224830179041788417478785 (-375136353080759942127/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 629296233092372290409256919477114528678992368723840070846525814281259315504925024250253210739164499290970916250248065077949734345264636918919362315383821701566343545590098040590048157080749336576774746179748585259856544743668625766372818041278594 (-186791168547375785853/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1429711688196511644768270204393490278461978631427781305027427272912814161994532105089540015188892602934624135319429111023588400816809946708182857692687378004530953720563113111044136365031486629066084197108270443642936254865663887672520569093890308 (-469986294031420548891/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1492616407962800034288952695352078397361435087703803253120798153716237893762104045822851662842656982675966209503337623428226492851986095190020483523638677526831433194446152463485956031793156698877046586875957189308486849059907639382307582826942593 (-931587094845003787659/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2453945403191520675059207255343945735403117649056010437111079325712961037299743077383979502958046678051966583790202648471296240310360780261272277475057786395653503097030568477310038886058137850733718142702406836351863609211812041953956337251922050 (-463475159161714847217/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 236349934187311402793014959049029793402476542392308477592258441761597016299145817715459776592663213876595363117380650983998745254212253025586436229039494979939848616522883615097089038880762427771312534743115148482604898063269950179328619934810368 (-374904601062999471693/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 729905917689594826272000920949967009164854141510849264069087007935874033250680944500417595211296194906277705897166095476060659787652160339926373569055330021118365802362765373351242755191656121942789783657194425227510902136061445916614084352573570 (-470363499787238483397/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 790705420274152965507498423961053931983772290568680793578428646214709431699183711924666300012692259386797169212988089884189833968133376639377878313040379774882564390822120353814487336700282520058080742521437574535559349894181330791876918416347266 (-468149046469857838671/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 464895660029503647412599296082652030004423076156277966644655942336523086150718384017409814141455867714745706403043023677123184609589228030640191348131839599630095237185114228503687891710785242193589929515911203015975906251310578909894573702799490 (-233474831105730367173/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 606062943335296197034106956663973711306577144376695679010466446184574743890168684427155933326112205598066780232594673056086460836878665111235320194459259321697801521646592365444409252542303884672323306921983845722133620531625884550891990680269060 (-94151550574416642813/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1013504880491084891079606052215281641295459690109928903878663250032522557102127402557466286860879079814135359480344857404644503782999687814245278387271437415057827417491182534670882478743198131725788053387262018934514005935929113091318865875026178 (-928061576944522805643/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1418810578569870992077019066665908918022675443765453042069202465470074057119532626145138794699841757232076636360936990468234730253320277317181990054144268807556006191517185056217010611411507309225308592427742724706552875177270962542748461742022786 (-447485034487070251479/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2995286878625233537415665731533735326807115593003945502468490009391140487383818869597220108129075180433291468148127833879209301470111817701463212655474047481357422851494417057175064314291961521242183067044703900054042592996699780234739243974295821 (-188090594499421476783/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1375793055568058589418124806552505032515534519785513642480773860191020440847040821907546682859026797555559970894967147002373680202678561888853998088373879268289091787525746893998473506483439418011097313305609814028778460418709411084601676213510274 (-468004212811714834251/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2439039994616346715152215808859047801658623341146407279188425727899812311974893471267594098806676987257787649643731854125783396666867617071564223866697246615562723282083326588060902279632661930386425599385281795093696148972277998661302151888666895 (-1866693707189334420783/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2403050402545201814394249925683892093029105612890068525723146083925446284233169770301295545824778271002781347258975156819111573373616392370245776377137500483857720458455493348933521246432302832735648859225836724340821524163735773802467675034517776 (-1870203594895924932777/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1937277795148629571265493387305537110265043428035157922815938085518299715134640759805609851734418172500890078217008081250876493095183980186655734576120443242044603446766109140045181205841524394609790800308742385727887548621814879514365904507392130 (-1882694586688722783633/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3264208317454180512615059129961726151865359177038355418944647332695526565733079939871121371125578546243261939857830758051429020791326238546488641546367860783100073169799850042178242826833597381613750473161749618943095635653285711416745770153312525 (-29371938161725844577/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3005301533036272027038787864196004476529525797018259545797580262664930548426447175406204862863928205022811559882600222363347382095657109052714046501301614391217178307420583683067722104889103132432788451719911165647884143599214936498038899867762818 (-58832802826928652039/15625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3238182015245395474254954819578065377799297979412157744240517468401727484822760663901876285497792393483314741275855562203816437289142723765311979863830617505265317879573683955914729882415738050071818154152960919911870219768659317806546205718511888 (-116550994510732440717/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107717155573688153936844666182292276801806672579626122093591159891504333415054382332063025352142041391613866310919609434297809602791490496164098060009548956085602526125262822138224578241689310149831118597956224400777055172626672791571633664589954 (-375001295372078008431/100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1144085466678906613961428543974984380024887593455467534273652137087591999919796548326971709645197892166740751887872825656369970858410599061318040406289599954771028042558043950867307982173520970180690635783548477835725541459484468522846234369581186 (-934137660888672410523/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2389114643084453441327474130856620740581338931309027999064770719951564407745734929715555687302423691517857022786913233899729793031746681633394955375449080235943600332809086312621378032599993157392335082792180497495873175088245145614880258043334784 (-1874994296085788798907/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087434566390887433641694337058409817592982140505051463090652088096710373720001526581983034440217806943693561939746378889795216234966614666393780784380534703021030520574908128556875022521905554651545164182421905845135367981935772833478683511390481 (-1866288566777424777693/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1740158629704051140947777517079265358966160732158759017172851324367137899178127395209358191249425982043813706953570372233513347965145790273686819848347234041602253677079417110249353922720054472052141157985166196548999823114268571057555882043302018 (-934561861579185712881/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631795882304134913548335838211264378065856245159721699630263939433662658211319027486289443169135368975666645954046651965433241996900785613145678367776273969399230022988366875385594898215870495426229446545046857270104974766399478144703565501960322 (-1864420692561235401429/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2317051405494604629528090893771823055837273529280005119537624608733968235020635759656832183375484136853389102496187622349890428511410942248791692519596050654196899383266722984253150882490175246838589289679291122412291031970379276765414307087544592 (-117229733520224537871/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312801275607722792311303207612085697013820261609571525594663517329316122947847194177137403303983432796648578489482973337580879121678325853132314871008811220842965580550226165108891231824003417367838147730075527521084279853950687733268464888500354 (-1879015994287652015211/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1495925045468077227218672702993396124584240919452599868661625160640610672207018029634194493283003537929625087164294370127537185487038585837020473251522310104026047796391244939818465873998283543096305463916199251987818425474334961277959305298870547 (-935365107054243860037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2401630428034174952237339797334115341321547996107225108539874419691675482559618206622391095706450781345194142655424529691484092712086596181488916458500007010295956597402979826453590915434610629167372031988547589118174468740326414547937807180923153 (-18656963203563748413/5000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1480112839023895530548892304162217376834365281048611507662049022755680495364104316105705553367487462828516836461247317352967294673960086995776430884573527889426846048659017606845651083390475396783140252702577851573627969433265470855614757513683074 (-235318643186108038791/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2329621029451485483923937619295237959146164056257811142361401576923329378367177331286250028820790240513899314987980701528567862827772870494558052297504750184887263002662244386822382392870664232161303538300295083359552443060293280398844698898448514 (-1882605309064605626457/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1562951119092513252120850617391379314708445216441974268268067100779372156788159258671930161143599051850408586234302355835084462758796664264609504666530949813396725783110107698774264834822777043297926572893432517934557378065009036947440419225088128 (-936268927145919290199/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2292188489475837233060250906068829855868473485280365678739671830186501257210061844773078515221423762756916285483854675445736177013760670397102352785367114080603158456917659832205939899065262458389993260122018151931559129466171443424593338270957845 (-466583068773501911379/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2453850592361302908251702186348597043546613758038183923909204345188080304395982723431408754721181495979803538317709711333864315206863447141564455259441513139813502564399235123762384032555916537263472129280871423260168528634927957390414553281265794 (-234718489284433815483/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776669785529118403542075935286665527140506219923170153932948059987786880262256173187282006383892638023116769750498596091184041633668515705767295953998898083056017432896032855457693170318542864081586085867613068068228794096643756413107887852650626 (-935625529091781834117/250000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 808374304080852829598074046485295057311964647781112525058564524868757296278728798821810659655151618340478934610212924617113651256023994821744435406835742160511368145885443414067677378981443126558925201913135025751966496856605813706128307969925249 (-1873151806856368959153/500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1370639331584726845202026536903889959542495112358626753266937137248706041003690994672901316657516668661164704967957910329763877121141466480637125134991692096367878464019120684319293189579664072098401199978128682942131851883586247655460163661586562 (-370910906635191480993/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2044902413257762095626158347963875350682067116859171354574367680881038634633518308462348838707403666349951874444612657215060929899499832851648265386364874579908982857957843622854075205631637509096904917347713451419737104095157020813113334648696962 (-235381530843063399627/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1987258470362770817974032410294356055059932194786769591443728570007342134063688413176249449116943696977345855514971239225590709733007011988330370481266739759883468050301522595836165006869001625336101932704600858098130775193805708358192314892021889 (-46690358944714214271/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3255087932338158104337695070772567379285789638682867859776400305260821470656506356434783429990943029057368889424381721633364707941484631182633856163152978602984591643550117905293677231069626150800120246323387365815208136100707037531536177718264075 (-117159482473218891/31250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1579879540733986772303909930486403857191310715517703240052535802481250808739128339147069866109412338696340865603519453156754890774635022097199124082578885303087036190392337281986216604461787413847153071446222392635038016102661391878847500916314241 (-46503422125515987291/12500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2267038379991691195299949973040526379403315374243967202791690774386915959849497798637806552505641699249268315198446693149952927322101344583882875541157480347844821746026696580981498119455605917112461957581939772254602669065934528830546831694790941 (-1881457293635211462387/500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2408581833080451884537332607971311877918383672901052237286635318530268278133000765024208899538393262502448966546539900504322182594632044832725100927490153376799563267094372708761847189952353697217195614129740504734722078380395182987376996076982402 (-376288203681937517997/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2262865505303277508599887460957729257903556738912574440101204680140049691380732132254657033970717970364560357916570573941617823293336877113143018881481386258543582360756648605860538073270431962661796637599685535039182658585689542593376260142780546 (-939129954466598771187/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2185843036166700432824587862386559825402803681878665803656074733472677397863754465655102564783024114936745722898351304221208330899663733714836636831610445538197269221354301277080192423432920023385546662284922004155040652377274134186330099927761026 (-1874403407130999283641/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2472476232051395562704925249460839342065508559885471444065166501691993192451336812546717571711757269786778283743671384684152606366936377388812740680502588586313415282276236129039922649704797314726104757144258113864972015255995523512944650108838017 (-1859665664394256015149/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3016264243655623049874551672836422426353246836555011989404191007045808196755064955373440553793768965485852468545095666820770847536797045897288690668447014831545915943394120626102248250633439866975982873821353227774191946404327995602563577475182721 (-217127135345755287/62500000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1094527298738655163806511400597934827109447028177266163322755389744728153786008206349703522327987965945473474925465040403451627318196928818992383347366865356099714204690722143086664188632695586456232221671951115919092249285454363113447396972568706 (-376162113221715167241/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2052972221443566607352361152365142909462368542643274782239607435979669468425407983007244384543316161172841301415531487688908057358591397205804327082473182987716011441189443224629224485812727950516876609167214956215294969533475543457570957038956674 (-187453152723754112481/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3164280150816473671712049167227555835922993177686413604247627621379103373010867064090960170386015718310888636498433555519883494239692040220799193924977616114448398540858653064132869081676218468890925262481062833406201667837320983730779822001815682 (-1881875498177545903551/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1534746173402440781748635702086963717580916824018898159032825445134467248195275146898851208825366024820071081864730771235455729963715488621140212596165111917041537370011518586815517826901734386814032573333496436019530566023379455704970347461017872 (-1876947036984555245889/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1479971508374235582315126826540376621094145663478501991320601732710404739201918131210265121788429989428253408772263240071013782133189923882577013513883738479531117974905620252374137027235024198462462927997376591615625771005452681998900602631520386 (-75114625173369478539/20000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2664062977177330790522475489757183299150081917606695319525814791002354626163068293395002581901356409305787046275110735947427254673017663835559199492709600492183731464844167853836325740845626105349217805121340345097501782750882469228626006044307586 (-75132520837996928469/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2109640758852298311636844975805828711587034919225575839423059534773697306726919896777372975864364071107648644996707279938701539597587658189828082458718678144540648130337996747377564896181810566359172291740080440067155120957639703540180127694291074 (-116569031946119829021/31250000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1265066612588794051757804515899483578172784808387267956448489603015793391665405315810743025937501468241395340349565875253491824056895571831394963310395657087496692501309371639572081270790379694196887794304894013521351767960325721718746280065282178 (-1882211112656799296241/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1869843514015631312942912431758993343669249471569035095881143839075263484292900110951594296555858818456025627744417828953538092846272654505569368124793774943228420485853084352892197156749786657211189513714486468521960370128009978239285444333797506 (-14638515724877052939/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509250004388001471609610917135657384012702519747061864761954820814145830144189603639315327986739892295386529227575651454010262484224499435229125148769235668468916990685949770388197514919325192813503876336840444515366968068746717283961016744226945 (-930768379811080013769/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2025046550951734192825485971708767923630448707423945600676559414418642991428274014176247969536361647579080474767779714716005948206571595939352378474912965194125349846106969138008093932897180414551745132671783335526211360388193207437793308828303490 (-116876857801891154091/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1863615770863840693904496134127904785602591987577219655150076203642457351172965057563386645201331739918438163870925453925059868400856998568691997980183659111220713376232859175164918809387453427713306085136151980339484080594297106310643711068999810 (-374228371353715817607/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1464105931767658890993786086468218543863713872236299922869051110518212192500527522211570285724922528274731305268428637192960136100641771224191147470073498969457724183855239615669828755286421706528891306900924983386757650315615577621888728361500802 (-940246570469712121173/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2354804322726207845814936373775238612832419659948598476470446874605523821225341311054358785883749274473294234215969665423388948710187637950387169359826619032585014454357707688459756306097120867936225182326212062890023829684275973900151275034546305 (-1877322397725397395081/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1346257398200794222961744219565708758501703302145163226847327533043512875710059583889448887586904308192907326301379953289966249840305183114394097524101107106848758055254166340133716750262395986218728560643710244893150701235757735230294719085682818 (-234387337885739898261/62500000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 891995867469882325544285434423879892870131797980116644930792510175921358160939122431020791154674692714966103404744783134281723042531713239257022239514984383089410092329850428589998263675983889098158671901746267592105381932025610339420298220429442 (-930483869280092239803/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1106410716288370796138614032314675904534056146257367810771917788007265494159834602902831041496135349145228706610241453714384432607569547966511644752225536250699690067265611961403334563814177691851978709477449531671945382236289217031307276413739138 (-58730964708486135663/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1274151000845650902898808795951828224005896415669331624560664711948276602770909705711974637003573881170702010746092297019804923198755995127670767342856655056370312528994619829191927002869118482991104923123154417104932451021459380662818444275859586 (-1855826902242143416743/500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2074150486455677239444570608205011803976146029951663535367698143839617489896282000808907952126936091674131854447655863711562698522878388440753598125104735521345034252982517587707018799155845157446208494312929010815338159133896505230410306276983069 (-233684303439281719929/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350269812442535065643273081571409430779927100480543533717971849891489248521950363632269030198995689999012866527478119097056934010668066179975238824414480925883951582692934377481666816807394771888422848254560957845442522520991360999322220164608130 (-1851855689852632238781/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1277779781184500705492282510091444443217886455113362254452851252772220643529491018070656874245629196577589688747459253860873567953397107393755350419822100461363982564991228525717627121937863107586326702706118192547459416270873946798811021731524738 (-934505004887250874431/250000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤348) (j : Fin n) :
    Fin 348 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough348 : ∀ j : Fin 28,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h348 : j.val<348
  · let offset : Fin 28 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough348 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 348 36 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 606842345662933265263558771396552694761477327642688287412375073446666871367987342537067896278358552729263374677911548944539344840183257180810086033291272189955453435359781720430880506247374916858646925549031342274244223490000455688226520623382784 (-1876038735685483659/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 575750201817287113967147211204765261286685755471002274654337875620635057598712192556815299540830409649611924373991327839948852751944153462759716134272231797690544492447866921412766793307059586116647180056299961986291597708459555812599763208302722 (-376111509851315658393/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 843622860954280936192892834511067575904017521728302066557742930146808967248065525005077126007929154383877273640523074831026978812356594329663910983194184949256824906208032312540435263636081486337030427386788527604959082456224830179041788417478785 (-375136353080759942127/100000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 629296233092372290409256919477114528678992368723840070846525814281259315504925024250253210739164499290970916250248065077949734345264636918919362315383821701566343545590098040590048157080749336576774746179748585259856544743668625766372818041278594 (-186791168547375785853/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1429711688196511644768270204393490278461978631427781305027427272912814161994532105089540015188892602934624135319429111023588400816809946708182857692687378004530953720563113111044136365031486629066084197108270443642936254865663887672520569093890308 (-469986294031420548891/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1492616407962800034288952695352078397361435087703803253120798153716237893762104045822851662842656982675966209503337623428226492851986095190020483523638677526831433194446152463485956031793156698877046586875957189308486849059907639382307582826942593 (-931587094845003787659/250000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 2453945403191520675059207255343945735403117649056010437111079325712961037299743077383979502958046678051966583790202648471296240310360780261272277475057786395653503097030568477310038886058137850733718142702406836351863609211812041953956337251922050 (-463475159161714847217/125000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 348 36 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 236349934187311402793014959049029793402476542392308477592258441761597016299145817715459776592663213876595363117380650983998745254212253025586436229039494979939848616522883615097089038880762427771312534743115148482604898063269950179328619934810368 (-374904601062999471693/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 729905917689594826272000920949967009164854141510849264069087007935874033250680944500417595211296194906277705897166095476060659787652160339926373569055330021118365802362765373351242755191656121942789783657194425227510902136061445916614084352573570 (-470363499787238483397/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 790705420274152965507498423961053931983772290568680793578428646214709431699183711924666300012692259386797169212988089884189833968133376639377878313040379774882564390822120353814487336700282520058080742521437574535559349894181330791876918416347266 (-468149046469857838671/125000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 464895660029503647412599296082652030004423076156277966644655942336523086150718384017409814141455867714745706403043023677123184609589228030640191348131839599630095237185114228503687891710785242193589929515911203015975906251310578909894573702799490 (-233474831105730367173/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 606062943335296197034106956663973711306577144376695679010466446184574743890168684427155933326112205598066780232594673056086460836878665111235320194459259321697801521646592365444409252542303884672323306921983845722133620531625884550891990680269060 (-94151550574416642813/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1013504880491084891079606052215281641295459690109928903878663250032522557102127402557466286860879079814135359480344857404644503782999687814245278387271437415057827417491182534670882478743198131725788053387262018934514005935929113091318865875026178 (-928061576944522805643/250000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 1418810578569870992077019066665908918022675443765453042069202465470074057119532626145138794699841757232076636360936990468234730253320277317181990054144268807556006191517185056217010611411507309225308592427742724706552875177270962542748461742022786 (-447485034487070251479/125000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 348 36 4 :=
  .split 2 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2995286878625233537415665731533735326807115593003945502468490009391140487383818869597220108129075180433291468148127833879209301470111817701463212655474047481357422851494417057175064314291961521242183067044703900054042592996699780234739243974295821 (-188090594499421476783/50000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1375793055568058589418124806552505032515534519785513642480773860191020440847040821907546682859026797555559970894967147002373680202678561888853998088373879268289091787525746893998473506483439418011097313305609814028778460418709411084601676213510274 (-468004212811714834251/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2439039994616346715152215808859047801658623341146407279188425727899812311974893471267594098806676987257787649643731854125783396666867617071564223866697246615562723282083326588060902279632661930386425599385281795093696148972277998661302151888666895 (-1866693707189334420783/500000000000000000000:ℚ) true)))

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 348 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2403050402545201814394249925683892093029105612890068525723146083925446284233169770301295545824778271002781347258975156819111573373616392370245776377137500483857720458455493348933521246432302832735648859225836724340821524163735773802467675034517776 (-1870203594895924932777/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1937277795148629571265493387305537110265043428035157922815938085518299715134640759805609851734418172500890078217008081250876493095183980186655734576120443242044603446766109140045181205841524394609790800308742385727887548621814879514365904507392130 (-1882694586688722783633/500000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 348 36 4 :=
  .split 0 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 348 36 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3264208317454180512615059129961726151865359177038355418944647332695526565733079939871121371125578546243261939857830758051429020791326238546488641546367860783100073169799850042178242826833597381613750473161749618943095635653285711416745770153312525 (-29371938161725844577/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3005301533036272027038787864196004476529525797018259545797580262664930548426447175406204862863928205022811559882600222363347382095657109052714046501301614391217178307420583683067722104889103132432788451719911165647884143599214936498038899867762818 (-58832802826928652039/15625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3238182015245395474254954819578065377799297979412157744240517468401727484822760663901876285497792393483314741275855562203816437289142723765311979863830617505265317879573683955914729882415738050071818154152960919911870219768659317806546205718511888 (-116550994510732440717/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107717155573688153936844666182292276801806672579626122093591159891504333415054382332063025352142041391613866310919609434297809602791490496164098060009548956085602526125262822138224578241689310149831118597956224400777055172626672791571633664589954 (-375001295372078008431/100000000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 1144085466678906613961428543974984380024887593455467534273652137087591999919796548326971709645197892166740751887872825656369970858410599061318040406289599954771028042558043950867307982173520970180690635783548477835725541459484468522846234369581186 (-934137660888672410523/250000000000000000000:ℚ) true)

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2389114643084453441327474130856620740581338931309027999064770719951564407745734929715555687302423691517857022786913233899729793031746681633394955375449080235943600332809086312621378032599993157392335082792180497495873175088245145614880258043334784 (-1874994296085788798907/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087434566390887433641694337058409817592982140505051463090652088096710373720001526581983034440217806943693561939746378889795216234966614666393780784380534703021030520574908128556875022521905554651545164182421905845135367981935772833478683511390481 (-1866288566777424777693/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1740158629704051140947777517079265358966160732158759017172851324367137899178127395209358191249425982043813706953570372233513347965145790273686819848347234041602253677079417110249353922720054472052141157985166196548999823114268571057555882043302018 (-934561861579185712881/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631795882304134913548335838211264378065856245159721699630263939433662658211319027486289443169135368975666645954046651965433241996900785613145678367776273969399230022988366875385594898215870495426229446545046857270104974766399478144703565501960322 (-1864420692561235401429/500000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 348 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2317051405494604629528090893771823055837273529280005119537624608733968235020635759656832183375484136853389102496187622349890428511410942248791692519596050654196899383266722984253150882490175246838589289679291122412291031970379276765414307087544592 (-117229733520224537871/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312801275607722792311303207612085697013820261609571525594663517329316122947847194177137403303983432796648578489482973337580879121678325853132314871008811220842965580550226165108891231824003417367838147730075527521084279853950687733268464888500354 (-1879015994287652015211/500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 348 36 4 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 348 36 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1495925045468077227218672702993396124584240919452599868661625160640610672207018029634194493283003537929625087164294370127537185487038585837020473251522310104026047796391244939818465873998283543096305463916199251987818425474334961277959305298870547 (-935365107054243860037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2401630428034174952237339797334115341321547996107225108539874419691675482559618206622391095706450781345194142655424529691484092712086596181488916458500007010295956597402979826453590915434610629167372031988547589118174468740326414547937807180923153 (-18656963203563748413/5000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1480112839023895530548892304162217376834365281048611507662049022755680495364104316105705553367487462828516836461247317352967294673960086995776430884573527889426846048659017606845651083390475396783140252702577851573627969433265470855614757513683074 (-235318643186108038791/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2329621029451485483923937619295237959146164056257811142361401576923329378367177331286250028820790240513899314987980701528567862827772870494558052297504750184887263002662244386822382392870664232161303538300295083359552443060293280398844698898448514 (-1882605309064605626457/500000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 348 36 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1562951119092513252120850617391379314708445216441974268268067100779372156788159258671930161143599051850408586234302355835084462758796664264609504666530949813396725783110107698774264834822777043297926572893432517934557378065009036947440419225088128 (-936268927145919290199/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2292188489475837233060250906068829855868473485280365678739671830186501257210061844773078515221423762756916285483854675445736177013760670397102352785367114080603158456917659832205939899065262458389993260122018151931559129466171443424593338270957845 (-466583068773501911379/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2453850592361302908251702186348597043546613758038183923909204345188080304395982723431408754721181495979803538317709711333864315206863447141564455259441513139813502564399235123762384032555916537263472129280871423260168528634927957390414553281265794 (-234718489284433815483/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776669785529118403542075935286665527140506219923170153932948059987786880262256173187282006383892638023116769750498596091184041633668515705767295953998898083056017432896032855457693170318542864081586085867613068068228794096643756413107887852650626 (-935625529091781834117/250000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 348 36 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 808374304080852829598074046485295057311964647781112525058564524868757296278728798821810659655151618340478934610212924617113651256023994821744435406835742160511368145885443414067677378981443126558925201913135025751966496856605813706128307969925249 (-1873151806856368959153/500000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 348 36 4 :=
  .split 2 false packedTree17 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 348 36 4 :=
  .split 0 false packedTree10 packedTree27

private theorem packedTree28OK : packedTree28.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 348 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1370639331584726845202026536903889959542495112358626753266937137248706041003690994672901316657516668661164704967957910329763877121141466480637125134991692096367878464019120684319293189579664072098401199978128682942131851883586247655460163661586562 (-370910906635191480993/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2044902413257762095626158347963875350682067116859171354574367680881038634633518308462348838707403666349951874444612657215060929899499832851648265386364874579908982857957843622854075205631637509096904917347713451419737104095157020813113334648696962 (-235381530843063399627/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1987258470362770817974032410294356055059932194786769591443728570007342134063688413176249449116943696977345855514971239225590709733007011988330370481266739759883468050301522595836165006869001625336101932704600858098130775193805708358192314892021889 (-46690358944714214271/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3255087932338158104337695070772567379285789638682867859776400305260821470656506356434783429990943029057368889424381721633364707941484631182633856163152978602984591643550117905293677231069626150800120246323387365815208136100707037531536177718264075 (-117159482473218891/31250000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 1579879540733986772303909930486403857191310715517703240052535802481250808739128339147069866109412338696340865603519453156754890774635022097199124082578885303087036190392337281986216604461787413847153071446222392635038016102661391878847500916314241 (-46503422125515987291/12500000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 2267038379991691195299949973040526379403315374243967202791690774386915959849497798637806552505641699249268315198446693149952927322101344583882875541157480347844821746026696580981498119455605917112461957581939772254602669065934528830546831694790941 (-1881457293635211462387/500000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 348 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2408581833080451884537332607971311877918383672901052237286635318530268278133000765024208899538393262502448966546539900504322182594632044832725100927490153376799563267094372708761847189952353697217195614129740504734722078380395182987376996076982402 (-376288203681937517997/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2262865505303277508599887460957729257903556738912574440101204680140049691380732132254657033970717970364560357916570573941617823293336877113143018881481386258543582360756648605860538073270431962661796637599685535039182658585689542593376260142780546 (-939129954466598771187/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2185843036166700432824587862386559825402803681878665803656074733472677397863754465655102564783024114936745722898351304221208330899663733714836636831610445538197269221354301277080192423432920023385546662284922004155040652377274134186330099927761026 (-1874403407130999283641/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2472476232051395562704925249460839342065508559885471444065166501691993192451336812546717571711757269786778283743671384684152606366936377388812740680502588586313415282276236129039922649704797314726104757144258113864972015255995523512944650108838017 (-1859665664394256015149/500000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 3016264243655623049874551672836422426353246836555011989404191007045808196755064955373440553793768965485852468545095666820770847536797045897288690668447014831545915943394120626102248250633439866975982873821353227774191946404327995602563577475182721 (-217127135345755287/62500000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree32 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 348 36 4 :=
  .split 2 false packedTree31 packedTree36

private theorem packedTree37OK : packedTree37.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 348 36 4 :=
  .split 0 true packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 1094527298738655163806511400597934827109447028177266163322755389744728153786008206349703522327987965945473474925465040403451627318196928818992383347366865356099714204690722143086664188632695586456232221671951115919092249285454363113447396972568706 (-376162113221715167241/100000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 348 36 4 :=
  .split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2052972221443566607352361152365142909462368542643274782239607435979669468425407983007244384543316161172841301415531487688908057358591397205804327082473182987716011441189443224629224485812727950516876609167214956215294969533475543457570957038956674 (-187453152723754112481/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3164280150816473671712049167227555835922993177686413604247627621379103373010867064090960170386015718310888636498433555519883494239692040220799193924977616114448398540858653064132869081676218468890925262481062833406201667837320983730779822001815682 (-1881875498177545903551/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1534746173402440781748635702086963717580916824018898159032825445134467248195275146898851208825366024820071081864730771235455729963715488621140212596165111917041537370011518586815517826901734386814032573333496436019530566023379455704970347461017872 (-1876947036984555245889/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1479971508374235582315126826540376621094145663478501991320601732710404739201918131210265121788429989428253408772263240071013782133189923882577013513883738479531117974905620252374137027235024198462462927997376591615625771005452681998900602631520386 (-75114625173369478539/20000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2664062977177330790522475489757183299150081917606695319525814791002354626163068293395002581901356409305787046275110735947427254673017663835559199492709600492183731464844167853836325740845626105349217805121340345097501782750882469228626006044307586 (-75132520837996928469/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2109640758852298311636844975805828711587034919225575839423059534773697306726919896777372975864364071107648644996707279938701539597587658189828082458718678144540648130337996747377564896181810566359172291740080440067155120957639703540180127694291074 (-116569031946119829021/31250000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 348 36 4 :=
  .split 0 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 348 36 4 :=
  .leaf (decodeClippedLeaf 16 1265066612588794051757804515899483578172784808387267956448489603015793391665405315810743025937501468241395340349565875253491824056895571831394963310395657087496692501309371639572081270790379694196887794304894013521351767960325721718746280065282178 (-1882211112656799296241/500000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1869843514015631312942912431758993343669249471569035095881143839075263484292900110951594296555858818456025627744417828953538092846272654505569368124793774943228420485853084352892197156749786657211189513714486468521960370128009978239285444333797506 (-14638515724877052939/3906250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509250004388001471609610917135657384012702519747061864761954820814145830144189603639315327986739892295386529227575651454010262484224499435229125148769235668468916990685949770388197514919325192813503876336840444515366968068746717283961016744226945 (-930768379811080013769/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2025046550951734192825485971708767923630448707423945600676559414418642991428274014176247969536361647579080474767779714716005948206571595939352378474912965194125349846106969138008093932897180414551745132671783335526211360388193207437793308828303490 (-116876857801891154091/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1863615770863840693904496134127904785602591987577219655150076203642457351172965057563386645201331739918438163870925453925059868400856998568691997980183659111220713376232859175164918809387453427713306085136151980339484080594297106310643711068999810 (-374228371353715817607/100000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 348 36 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1464105931767658890993786086468218543863713872236299922869051110518212192500527522211570285724922528274731305268428637192960136100641771224191147470073498969457724183855239615669828755286421706528891306900924983386757650315615577621888728361500802 (-940246570469712121173/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2354804322726207845814936373775238612832419659948598476470446874605523821225341311054358785883749274473294234215969665423388948710187637950387169359826619032585014454357707688459756306097120867936225182326212062890023829684275973900151275034546305 (-1877322397725397395081/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1346257398200794222961744219565708758501703302145163226847327533043512875710059583889448887586904308192907326301379953289966249840305183114394097524101107106848758055254166340133716750262395986218728560643710244893150701235757735230294719085682818 (-234387337885739898261/62500000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 348 36 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 348 36 4 :=
  .split 0 false packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 348 36 4 :=
  .split 2 false packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 348 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 891995867469882325544285434423879892870131797980116644930792510175921358160939122431020791154674692714966103404744783134281723042531713239257022239514984383089410092329850428589998263675983889098158671901746267592105381932025610339420298220429442 (-930483869280092239803/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1106410716288370796138614032314675904534056146257367810771917788007265494159834602902831041496135349145228706610241453714384432607569547966511644752225536250699690067265611961403334563814177691851978709477449531671945382236289217031307276413739138 (-58730964708486135663/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1274151000845650902898808795951828224005896415669331624560664711948276602770909705711974637003573881170702010746092297019804923198755995127670767342856655056370312528994619829191927002869118482991104923123154417104932451021459380662818444275859586 (-1855826902242143416743/500000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 348 36 4 :=
  .split 1 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 348 36 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2074150486455677239444570608205011803976146029951663535367698143839617489896282000808907952126936091674131854447655863711562698522878388440753598125104735521345034252982517587707018799155845157446208494312929010815338159133896505230410306276983069 (-233684303439281719929/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350269812442535065643273081571409430779927100480543533717971849891489248521950363632269030198995689999012866527478119097056934010668066179975238824414480925883951582692934377481666816807394771888422848254560957845442522520991360999322220164608130 (-1851855689852632238781/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1277779781184500705492282510091444443217886455113362254452851252772220643529491018070656874245629196577589688747459253860873567953397107393755350419822100461363982564991228525717627121937863107586326702706118192547459416270873946798811021731524738 (-934505004887250874431/250000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 348 36 4 :=
  .split 0 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 348 36 4 :=
  .split 1 false packedTree38 packedTree53

private theorem packedTree54OK : packedTree54.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree53OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree54 from rfl]
  exact packedTree54OK

private theorem numeric310Collision241S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision241S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision241S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_241 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 241).1 (representativePattern 241).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 241 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision241S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 241).1 (representativePattern 241).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_241

#print axioms solution
