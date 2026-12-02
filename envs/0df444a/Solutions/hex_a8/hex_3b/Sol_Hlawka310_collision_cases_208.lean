-- Prove2me | solution 1 for Hlawka310.collision_cases_208
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:24:54.039334+00:00
-- url     : https://prove2.me/submissions/029d7e7f-cefc-4e95-8da1-cd3818ae9218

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

private def supportWords : Array ℕ := #[626994004904501386416736464607835705402057373584692171708589133255243734667924684073106499958947702560332393681666093925978953610895802390488322753036667158221081500289957029053625363059641628052709419632334480467614754465738117458590236258660490772795933259533001527684557562625085426430579647571902625322671363037160428773354878285403315216767843771298430478427583174991213338813811719472712150679056111036950485,
  1057525401130077660102521339216183424438550676580762671112969868227407303811794804246103204358238388427474581684932060001224534945000933798689746805303498377239627240895235397639031279770250616328566936713732787962243627338076255092830644862375790050119443345477521924172461483505634415163454733457389908230376416916229125111696491078284682415577495259524267487506883399739377013049215429870654910686097380655189163,
  656563885470975964278004939283529774779566939354594195274197717256979908599115852737186389511004693432005539872007331122917958440173652857134308683128941529927595584686288442754968262030342405889272560801188441455697690760208013083288341427450003246192298765811400628352943629765476477343646136018953840940612174594533924791112909850762762338032887272151531268945106437353539052372310004971076775812156400427650348,
  1020377489397976079811340536586849637761269652818613552254490168251102948892518574220954256701435877135910566950009011212715557118585661819101438361846576661602381439198714887256957978196393438623177129098144443302865222289787872398473600990982358819113215561161364770173732339746247479944629157775284561010997903195277510414751356508015705128934871285542418573865884391133983411144437109529387834446747283552481650,
  681809536125868825095730654493779505322287509008084859776630381316056770395695155644330631369970285989641143952426702205306068461606766570038188506789494408745271623315433253503833201524697902107455904675145493007723203218142930408644732634860262764169043776581434439079193570211227097259512032523345670679902731253701842779898971034362135361919997460283133451682556725072288063371543963270038853656347047473572416,
  962961943341214691141698088485506740629356351476714503449995978024984921695064597170930065399552145783411280574991969478710156053954559702442066801214216813609667267211257457561051597176748276684497631286393407702236524335339678148278742415251140551890516941574038538718911505033745348107596645665497905097324948875816130327728886989067746655219830399915797007167664458920209291274307172038752995474602245684176046,
  771339184142635977821555306953280138047168676893144264775291496028732848705374476237515925331720750124750442152523800031165300799586652608956506069174179444533210386319206618422313025073785312503374034662337634594679279531631902779724852605457834372847061990346967253709053793404583035206935629354097882796459942624861193894381247418056222458504803646662038483777023112347057890476916963905037279105201331362408571,
  664807652732117683845383754008492497647597445821090304776033009935535018224821749739371792584963673140931391650595075614773571982110154288337918764375162719367420391976917900223129928217735065492991842332569998837039140070333994601476849819977947731401485263416574370054947300885577609472079153772520403842064503610721036416390007678443831348476436301611452417874118988865292082754511969437008901830060761387966702,
  764555089915622803544299742617693340894272076438254946629621963798822633591391837050570844602112306598495769550255710322389112660824211637739795983982247256847259331053949692738419389387802648635500396738916499227898564471440338528045259123412541670079435083476235131270334579933352527806685809752165305171629914515484178878473413966339495136592984911376858072162000623191530637108731264416525146622402306764471788,
  572955644496022444098397305079395713945525398688861790001656493335312157950768161722482040908365447271067133460881065386135419762380300218749177788200877046628291304067176014202882699837378525910343053084442606913030391822504959255738488179510379198669797071032342295440481889512909439439821296070021164289600876673559119325188347589032598932605407570360764811830280484058868767081372368100420778481897565101220345,
  912642365528689137519799535989868628576182835503167092656940634136932538407088920975394363219561480049723316257438017600248810084503720351532726923955292730450020416533757888303335114500885140339191593451405221999396497564188317035718362491108327581365516155831209125417270944374983183700827660115451028050618315350698699403188323726057927757026764440758798630959445251069030143126343871350591762731422525987377726,
  962711468430406894948188565295378442505555061376179201169639735825429226648097963763508552571338918952676075032645274654051644523921622093858984886103233869257739664992553957659183921221026234317218405400936719818851188609006889967160049430006080998836876160395462117687742002084784592204566749004786439167703646628972050826070760394405565025141980364058510335612713188126176185808012748979229637948268547135310886,
  649357480958155962369868288305647832416261262146190900726295891205918215968616786002490401368866189527610768385766054430616436999514908234153854213116074669610220184714601887839298606565357138186133945003369407593454814638543847557485897699054281726496335059550655151195630978193769796286896497066665182915270905621875676571611608712478155316524488638047141938615813287763294226958072057539196487510792968594942854,
  813452498099397840183217798964476395701592393897112718085503655057323953256588033432698406269870320713702606021385841703920047227375076087912446108765958306582321732986669395168207101854667677485690512960811954451935836831225506482490930713369913373703407862143862918990354975597320861706036853148131177950828224625516777204144638387528961853944597299723385507711773626368562678526113581834937512624097359506757413,
  924970401195102861192560433164616553452516347866809984219317283292774694443902648099172805340988099010004364013711178340723171782948582836570304028247796747932957459001386277090096005725078083489833806199294191479120507385758935785256968579685908390578525451785265268879704021809351905561291636180663393420465743497438730027130446063918049747302522833552030123947683885112053566256282031966517556444145250413692453,
  983875414988892650303269539831230930229482615539189720970370552909568088195903258478184229323007628779788596117271994752092682789684262284141822814302552322254402080405911319302212755362128146202974737419737054532687742104048701302091841797905968009621697766964606941106968648750200074018300420444261293583427785311763297918514727352939026975773592014263297711465978692886830082636066185100777559845490731765779521,
  836580643422817454194385985208768749647177539906443439814525150023891046068671490986661073409206355254509445118659637927706173526462846699551225893399129409509565204716175099736474254440812998213012423888872017491187149712480088381172157381961673030669093533917783082635740641447841296588196177647213480454063142476358396862863572222594760261969045177565802532766018412282675459335759235040839549982316625054625517,
  810115211174009330325930507134541282520583813294576270624357723631191111021695244320366964718657454038429623666406749323538190476404050243871397369561512350134172760289650631753156854689904609128352521463344703581759184907889096167363477445012288178808928400721998307345340457706372227682791413215586523231875121285359770290657470479287882643943609842671798177645994602914325635987125216089764010282169994798471603,
  787855089111234325389905754682964516955805978409584799963098634194643129078435547776245286754237094984369274291989947356061670559715176964604595851528850828375239608693302079612375892324920225172337472709537433768543878620165958971789743038401347811754195532486089391431625663756488341679619472198870165072725518460786685397540045331030030984836569973072041477820264956981785437571720710698619609946863103854172112,
  901104358012446809952749152091701495515857932669229643596566306964364692806422918440592712369179369244000141899605206227145193969875026539571435318348122300526647034555418349893885093101509983999581705090669286060141651700396458987341678831845069770032600131193172847939697450539178704746467473014997907669021468216257282575759294132727419764756970738170179641394015307533692064152523254804720986348158325329376983,
  948414071366779952837721560910933579935625518805175795248809518391922451071659031509713491810239659599655947550902798198665669952400485060803598775145967476504686804032339430058024433243052783071711138785272669288738424093360272814126282838718003278856754798044489514690479047258546579648168318772430005027225515665166672596311439070069428795464930257874975141770090112704669416698363875595348487042307183905245348,
  936533596248648402995015937088272284603578799033656407764701222397179654955308079224844946104401329878569045938120900086658662856085484138276220872347528221008748551619074533440983696950438226137677440252806828294396537212942617344792081926841833936135218735609178845750628789369205248740839766235570660494772230152591510453548498003282770125559134765108217476496525644882275764332074932408202093388303906135122944,
  989058142455172516682592162424730903621658577815349771344823791627279180085222140496455944638850270502229997766816333729361257120575304712435238982176639169786516751151566612630595785733782560153537009611497890962914613675441500873473236471728061968020660311203861150712124600222192256611114700925743233085854087764383964911450513123418592657464603486101626529130841247930942065993886275657438980705559408867348734,
  1679356211221523641400235832153848806291488212439817713994698155557669084662205453277578830240960745035639158351896996224881092922]

private def model : ClippedChartReplay 64 373 44 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(666193749561/1000000000000:ℚ),(577166326259/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(742850912067/1250000000000:ℚ),(697224887997/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(822149302917/1250000000000:ℚ),(633786175317/1250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(12130545853503/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.split 0 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1514222389635076777656708250742267936047659079058067019856802091213843519644923873599509485857820182556362064485045735865713786018166163931111831179200090846697651074240355417532483764997850845635152576645422452913080453838006833673506122608881920 (-941255122049779561551/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 955735183011399261103349627584594922841090529418317484486587263298428543443352473051052612965075515033368443766254002480366368491414574565829045089348477962523254311958798430119483007591594922621980103613875053390414701901446929066565262100037891 (-234583380819421338993/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1214135458801721646503264419982769448024088425341027554505991726171039402944318404946739557196566536884552516748152937114064890248933867393175772956089844406433501677309167094221477659323135211959275154703381841978961860863474532337317429005680898 (-37627589556309277413/10000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 295844537603671409021494306792393918311589012423937567113908760966339956139145663212176734953101480292666824425293429944474266744497405144647530610066799993085638623249875921650574283518007732129566544716468429587983421847836214274776166221906178 (-940743731970925015833/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 654261982396221032623943822134071048854583257632920575517605125421143357189825756401040449160912677151432414580241655488511718053715535857201019534756942225245965182707672125578597360836190258725459704500081320035576510903976361416938368278626564 (-467032508139587669991/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 534221547459997604684859063426262676112311892290426336802323674655033257867804504829942033608554265646397657583917050463497913824004860033154783079990603877889355311872903901422711055224964997821626064514518564921804228913963532261095642150895879 (-1876703534338250268069/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 251883412418812461875391439473326482527982305514380457282699879757451338415601330960443824008468113423207144589514399208278540264557938877040940341566116605631644501211042297195344571903543348728325865511521430160398869347363057374953463888118024 (-1882340915756614013823/500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 893857311420842383017181072109825528984758598868491769835016820628947063823395536782488577874342743625650871981752537331844792957864271877364299532275902665303436919135814423981434168631478181291785282165995019318787538795644171975371771667710210 (-37467920847667928493/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 231729599264747503416925413548380887090189585286896810091137025984367531890132153180624017145833297461393611944173136496962096204177473909155746570839502131066856780385702273953063241805536698310335500431348057068920874473274544445791298763260162 (-448248059820286212069/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 660066541053906589503064154805304835596521140062232859059408835875821514776714625877286411136600332475308070023737464585588610867968882198717304290370336211498791295263362805522711662546956761558479060848442672783008317574122379932497769733304450 (-234687456842470375209/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1696429817100156236643007631335807410585315693616045536483811552370214298279701245909326020512521443088160613771692617240007988432446447562361308023608158873472208709192502137182898807524772516249493747814014691291457479526003236409942510042775813 (-1875027977756146061847/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2187077087681547594445404302243116402250566384323459867667931801002121387470042891365709360052212154811183744436381559605847648731489629011149754026429430813323637125983387383166764408540012784972064005057245020226838835775323182706198969778208896 (-919172166972823949979/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1541152468268830121260104546963529688033951856243746829314656780665033948137124511984956167317467376830168867918723753950393367528604466135521616650677647845334657139028740881045816876278191776343666610228469181716367625492835756534462150464143629 (-1882671426299445402369/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3154397345972073206816235859238256223126651217188620610314120143638103469188895627220277685641999676095604074456429171788682325212825071732443399894952628791735312394487879860533421542419519139613898714269321604636539190827439972298769689572094080 (-363313133879910051159/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1709089563439607332081644771973285250908527323508934999392261275856791391356340059395465160773718906362372913567458255380630545394747305685443491312221616481548418186404015846839811381968737042147015535408541984422400871478850329932670772491223301 (-175776317016929506593/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 760845009766461178771069393290333230156922962694569164781171102071886302213275675685583352123800029023172070203942659534352539995326275496601950681561109779129664095101230898175385459588311454484581757445712037413383115548757903402109733980504335 (-1864180210772790865137/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1782507580071242262380983801197558504740635389034972144631280942741918439109355895896279350540765484840930322569449483842924294242432824801028473012149679914663890176397672665162144066351195380831215275679190713652715526581641672291760520927543568 (-939414185625262064229/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3184688051786136256504363991997208916431651230085542436052050056514680588035534997157844502380043982192802034737357707481947642749668073490533881524812049715125788652746449281667505506312369406411469152506693911588708557433214017799115181368389761 (-917004799442841759/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3132921364534307071216871686654958969730941209643172222891235784590752710269125792292863303244567548937837626821259475439740433435136641539763974021358416355997632839962647876715564723041627928936294833815078317378024282579178493087270199382409489 (-376569218396471177277/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231610582834066844027718418660092499972642710448303213668596938824929414210201136060929479803949034236023379371106949163015608056072175579939848693443282459170965131104685645290372921812687288882756322269649625352037206961299343258325188593221890 (-465257878768279113237/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2165578002615649493723945927167403956842784583415991722846106524404511386563859553341420502552563013762690485916466489450974653999181036215988012878660721452518091552654720017676883701317065572376512428165408770359721967038837318522023780394651778 (-1875732396706961075901/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3230844412347570232545624852913336245436929800854192569110280684797439819100157670174878860215586628531478461214849849075695940916062339423219304317467876524122548313296494451458042023146793908360588304552582578150361593173606484200251886913282178 (-74423610991029799149/20000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2525188683381575741392337526167479007980385557615439723878106909150369729923474574180378561294992209622053930429200029212865022862610619239876681258258516528318148581110021063903441117804377294892153267559823678806024066579722700440158996923977857 (-924062028060679352091/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1792785959662486714068594618561866452763837323289296762716427802695092190378872938604778276075923301010926879884008514197769555772055273093804706365303391253397200006757971310102706703812358602487368568575578129585012654445258322767999500742983953 (-187333975632305128413/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1470021762916192886517627683019468673153883719603966576194919084976612228494529683637783231396883707985759009640426744262307120125764848772165622264564417386723468228669165041526218406446794214500896144968202357300589086176718642535702626161000721 (-188251698864431235369/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3099685037297588051360151398632543881471858484648562585061365443387392797467077580812460566654187373077844623817979260561272657492540982234323513891570850467512432025697914644883297999664877005847027896294479473090558801473982065921542468902224130 (-1875839881928268258003/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1773502765189745239729876813534757398635283642966891661365860561034126649505673832524132075250369972279386637297117437575949976163241044908416375469034036758881455192264473288362845876629928630770329145133035142837971534519481749420467973012406402 (-470323308765088236711/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 676677346414151377224397732351099612161377392397589562747597128272613724819610930907367709883135162155852794088588547225778957773454726814451823635572468885068766692015638993712101616898078575592709478106745532876845058310651175693760457089966210 (-935159375227117696587/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2922655870025198264345196948586889966217696241059802280405910954382635819781233663746624936993776227275140472793823101622266752985874207261415721654512376633197992892214310970595530412304884787781822312503129980908316878031674353744181738705830018 (-1866745503562135977063/500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2828785516358968598440674219387892527724481215248417092905550822122164397257860751652477285172271233793491888397452432290772453634554746143890975916503700683804634238445484369682790596587839226014600809219234232443299444272662663966588313358205194 (-36527870251913444493/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2448576114804100486072215740536813606331010780485765925176300683689922562184182112469756653686244306435720829333621237847898549121758461057097895649023868466424933495995934936723170521191545240266039242213496837352063085074110356216204606910136586 (-1882755996604751473203/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3261969583702203952053782642230861672860126036863017003862000983192336027387852456663814397520436217821276279609927257627947124437671503298198213296485271520970578357608714081970679360999544970537456649315202494227164693112414595254743447777861893 (-375702949881910055889/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3069516752061004386042299509646876974432597267049822102225502105382836329850831300983132365443346326438613022054177032599775139906178308498050170553632009990069462641110177986717974499771565651455991445717983156646838375886356457009512279565046021 (-23334596538878562627/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2769879208934721856467840814359367548005477315043881966170495437958083038939842696398491814674578504430877271350604116223921144770787772092895119324192107752445958984609345588304050334204573293561152632358551452709049208641001919669515278350913667 (-372258171149399764491/100000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2426240845100159327656554461308050726320136945971920201965314370215224443170444613301486635886349861116446908451009264824568271215194810206085697403122155648543305098691735305273716825588574993078059522561012279304460645603275092613885356517298307 (-933148289782877447283/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1866824075589448596029861372676659107642412303190241126350179811341973819843604381713325809985949459931429662082347222562459283768698301964058467753903102585793595924687570135655366160177431592311147414392700602188208609271256937458776575141814400 (-1882871512012738726107/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2175572001810103465370237795517412546512240572847249448302999485555586718302649381756771633206001042471018392674493944288750404292179510471529746674239574836515687098611891523662602902673918293763880967677636741371416519590386280735688699297038614 (-185253070146685180893/50000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2012489976507474718347003729221007512243420813202862633412622690435216402192398928851926454300222559315789296686724736500176849074425854861652610504643599040640340054403756143929293375592988526109058442236120525488589384399986610655409279703433347 (-1882242357205439399967/500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1107194312171960030430045518334694874190147167030600439592679238711377248524827621076141246707102446819009021027011388025029830868905383297110945324989019414501635129519924461108624045362505051328887800658708262955875296026810208382746026856841491 (-470305975155014556219/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3209969281522840902509346097027668718631300450594956729211090894672631866464138207074164414193847436509522254300214086572166049550656882211742072441570230495631061385351884538982207182772359583582261884739403926928301388612952497005028089973538944 (-184856865030619635309/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2507267222481298985194511757211163676513379560214914534818577858167724128804789772964353558531183011394960058339860318037424980739402234702243554196358886943696423434465221561172421026521744281607644955799663186702931365320089450052771169753845891 (-29399262555450147123/7812500000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2269499372209121348651219025340013844673190896120376607471391253406633762735920793261130833470708454295216769196314502554770050189417892184237295960247396984635552158782701106758722006294604935489643764100667501940798752041941094406874333297967232 (-22876967430081275913/6250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266040432560407993158892943485737721500262890796393774357897683028720059286768706780190336025186682472952333806864283776028804595905737675221464469278773629387739693860131030380713564487669481172997160836934605691176637477031399896753194280059162 (-117553694058875929191/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142161357159218692589311457083083013179613797541171395341623441266308465690793961542114823503605866481017609953656093088472364873590017469316823739506408080141722559483874066511320750957358225845695172966016726299851043246831970043525189211222299 (-185829404524187549457/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2460447915422421508904807815496414526637052046320514136624650142673681848301371285871202432674266949602148297560845399581668842596119124226325924212292547450158488203759575076702188679282725000072613917559099181564849464052980743577576932829462810 (-233929773699583310751/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251764916926759607416537673563761594171038408338931249874748794768127903370489561335977340152814803253093151324590319315433826042032349580847454326138041334192459350138705227519616263618470251286694425014055559465454739420593558118654650447986970 (-4681595146934227227/1250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3244513737747248330721941486764209515694800198134259501305711715844955843643099749685754207889398796265206985620040486648592230593709738366540703876320993040058058223182691658537988341999967842957093190794217014754843957765746421589372731289141531 (-46711556916542917437/12500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1588002927457636342731133914948778120095716739009364942033885761466687157638847351749857158925211493974334787688011139313709888638376852906308464891900853504413780706120452769664737819056514399321130396519004171850169308462457024362221673996255514 (-1880896923402078957117/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2405862715773062777265834702362453188969839219029474706019468596322960147134510316818098185951545803494278592265981674131919450514389691701057572541100643428901225951557995782810202459609727671012874174552646561084485165094223181905144340384919835 (-1860922430567590753899/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 930760239140772666799772848672611048963413909542438297080781932505686583741571826719539751451594321319499760882510138013296316243733181562079187375265297199617768914665071778342379692825613444905090742240136926153783918560056910010836760615878942 (-1882643873638958196999/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2885810974868378908993398673688901430847671086112991186983234987405467257241762166584803509103163660832743373333025927248569180101467341951790070800300628947643033197703338075336802033186303035617355575244891855637145768713839014294913934202843264 (-931205534185613094741/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1813705500505215356890978751853159645341641567481477401489995771019888240176038096257499996095019251480927306262805827358715862818071891202574502479463098199594041808846958967005485444011305706820038215806007345019201623756458380440551273139175710 (-1881148914166840931457/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1779905621861192949487333666123013267167624784995283213991887081483953106716570341563041772936172323301512805888804036067779154688934247742351413128713456499831281568344943113490871089511594859899825004926817489437257165000449118530859352645357855 (-116749694548971392187/31250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3032545242770754473941582045130321518287381227790843681814134658303534271880856668275554158954932762115033271690012557847398944727590769539890648630243149195117856627960134296892272539080805156712231018299381689274140051866528556927761794912821378 (-922740294498912783/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2062125373599262828213054625165559115045837926623703373474410159856429613832690705495557951401944510305467431121370227636729179775974049082770798490801171875488361076109977385728671963438682750757057146672792565255111616814334662325776174077083937 (-466443258708278636727/125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2598297653172407016058154527262643082235062022029515036524316960041296606592517579438809449357627808151645803687026484054073707639753020833045023722452919100928197340880298710768734688499648415247217747626867554727420044474560420830690427667382544 (-464981444896970010333/125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2860905263741356493175589759993554461681146358699578080512375014420275842695875303628841431308682518014656918515049720156311075801894327025542852433383492012637115869607440882883363996354772163704306570795233836963365973026857130775500317693460611 (-46847247854078697693/12500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2681228139378103266747459447422795995910181295591432182550518110716050074045358041608086376532382861771815654704455865748885189811687483001229255771319059059717020287607669046159653302016455509446234496294530773603988500684843562216683265180868739 (-1850019579228468311829/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1937779302765389853543790634157686565642622248796104026948674389052806156724050410324725555617223630889323006695679498635105709695121320634051523507125731830563956060321147035749251440260480168478953927560444301715033812570826764523518833949835541 (-234009552394181827551/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221617781798454619321769682843326072232704065325338568139954645987237815795010437449784116372860764188241859313900049169755618214553630804096876296082122105913006286164800227893724224237982206263241192201469417522723422457250539716709454938488963 (-92763839844261069651/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2295086288732482468193179822978911722881464400390025496373007907863532624750560165107746218192373359827762778613974287078162882894952731591965811860924996681578676830301862018520240900941440596650021223999587536835683565913660841559494445523009667 (-1876735268502362874177/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2390590488263288223627579630280998784270288280387679241993275297191595000363956049786401696047198913047413994289985406964522592273402919062324945267524875451543893932385683932588488506890289320999162555221663694333643071190182135968420294452932739 (-1820950394380701033/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2923890963417300705664654448624455409271775840693559849735280947527693888114714346916330408242600073359167655037674890549983122286392235093596194579752600163731806151469999933495652634680853403818489775770726483766635265516712454991569206753341571 (-1861996717012288062441/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2441105021382960838027023274654256917704283774719177551361486549202704145632889614585312895419685701703598202545393323772737762672927799309211683228923383163515769641077818269722132894141027064282586475885794507656508823064816699830339974777962782 (-235203309740676022233/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2665753657446174024677626461476254124129968058083403477468610062975874490429101050160341426665578430768401618222894688721908578009859500466257064869846116078121865999871965905608656281305024909515178810735978933362945854130750608556510791860920448 (-93428198458930480557/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2673963493935069388419919365566544918599519895323438031327387953275226908971086119358127730518071467176344062064571201380519127646525126994730412078896862643241283242707229252168435523398463331296867845324227621362958765945396579805298548941947169 (-470156275041379686327/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1071322243855193796499400029289202706565701921117462763229832945744757654497078591069588416088229872426415295648224650256483544145560103538360334131955785501543341193213278578782927890456670934560132024942432491422517976133757023500687100172206352 (-1874173059963753730419/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 186960602456254241631633551191954757977016077698454940201482008222508559619586491600520691895405436098212492817254284430445407792141524059430512548875653198471973839991715244829628286056516837885871786710989284950582607405506710408869667971957022 (-93830538790188705837/25000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1819590596274722532025208157708199515664694324428501373605843922355899743227399141248470268285886755016448533527595809653744566868839832811245517971594510605582204817050182533974515531929594720088405781970980226427230895399557781017622147573383454 (-1879755171607350812643/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946609603206650651814790007863042248095057690095236496781658202712725790430578345448900215286040047771939340903428864162436136840247600652427067536566047474478733577987188485016079287611365659559113624696308738378528222894549240241388942100693278 (-117662514832220171397/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3029170654435227459460612792978999720428525294913319036418883887363402827020118617994880498156734015099848684333974656601168198552318428905791467529385838578864891184651895845368593767578053919778108525213619251769452117327673911983235777444086046 (-469609063839383905623/125000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1797729042111760961260890659730563098177828805229689840051308094468482522359929291861807525008143092536749956837355008827871713263450105000845616172984864119127843484721063583636235575699127919360776373396925079805100656443610648766901132325716255 (-117207539489330016189/31250000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1344005640983128657739494130631273446312100409084625265351383987265990234712066295614813961442158579022665140377569032748019019025602653730279356579658280293273291882556238862559502766625744233939909796436719267945523381171570431452325011578126623 (-1880863852802053952769/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1025807914105307206635590717741493476309843352747743824318865032552930622136847574131683571072705266745860938288820861711152228012582569884260476413529538776832920026055839199825597721155967975753854641002484079331034943580173993114244901486100774 (-470414694343108851669/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870702359483972710775253272984711407382959808007131780946493792954501156628496932522016401781081079165727974211336571865167847997423281892977231007582325457215585956389490702364317346272991028754422447473831354840154820792514442733993494258581800 (-187563788137667669127/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1139042832857904671927309298207865335326754387114074177401551761730021253221694222530673406326420801562138886029212411569609874023139895744872861167335983595360218421629700020463666341540205318623080877676569018968556620746105453505834816105275679 (-936516781440118170579/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2617547247103670056743636481582219833443957842683609283823230451706685636367608714521599326957321456595648239506256023464263154252664146419953192504723347905311590521714700044441768340801955745746069356882854875496865239075375607573349733645582627 (-469882557213132775149/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1673706448118677157322180939130833687107747434544508992814441302521906138006683364695703749972012462731587181038838137816421478614736017158451195899598438504531456395623873693615767373915163908022951903044319746582988704358273727704691409408532610 (-466304870643184213653/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 951049053540172848958254327999874600731923458937731405267363664002403412823666002847307361732523533068203829575958599592828930793371607317976723676294562970147165474818787487667724445760671301858432638383304688573141269013645668936864744722272386 (-938309781277064183253/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1124820140401091427020878077168354419031131921407907970256055951819131176144598827210572610718814098521651516968402013948175855016096317091887794245058156137134210679039958900453644521691010590041896736685378710278645091278850115864290457873711403 (-75263598798163556007/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886750551126443449851572982388585745775021734360057369624443108800322897065067790728818699563228128193909785329069751164093500843317529771095232320076738544590552495565473566808284273931597844397967456500395918525060233919516506511330875390460203 (-188085171325687247949/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2029667120296681366792615614991686901038757845819483847914954207846726020316752414668758594969994163190723637294911666973986448030705359120338557292475321737343448635050577263834860049908160516382982757045849532902953471097786615142115390267490593 (-234165929705522733897/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 344833189389333773551903196433100538722894067342098111297543623673770293791391178612875600819638043497130589083944698905996689250066446937923634132145404274419411197856484437407882417888608422785227508343822569394439770644140103304794840389026081 (-233762416971009851997/62500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1159999021733082213585850079620436257037894363196334270188619378214660489465517427906132843916486871865582325564223596672998697242292815952940754562498354161649061705699098729102126402830311986308010605648293913047295877598810033295886399038238992 (-940523426919041634957/250000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤373) (j : Fin n) :
    Fin 373 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough373 : ∀ j : Fin 53,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h373 : j.val<373
  · let offset : Fin 53 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough373 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 373 44 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1514222389635076777656708250742267936047659079058067019856802091213843519644923873599509485857820182556362064485045735865713786018166163931111831179200090846697651074240355417532483764997850845635152576645422452913080453838006833673506122608881920 (-941255122049779561551/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 955735183011399261103349627584594922841090529418317484486587263298428543443352473051052612965075515033368443766254002480366368491414574565829045089348477962523254311958798430119483007591594922621980103613875053390414701901446929066565262100037891 (-234583380819421338993/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1214135458801721646503264419982769448024088425341027554505991726171039402944318404946739557196566536884552516748152937114064890248933867393175772956089844406433501677309167094221477659323135211959275154703381841978961860863474532337317429005680898 (-37627589556309277413/10000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 295844537603671409021494306792393918311589012423937567113908760966339956139145663212176734953101480292666824425293429944474266744497405144647530610066799993085638623249875921650574283518007732129566544716468429587983421847836214274776166221906178 (-940743731970925015833/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 654261982396221032623943822134071048854583257632920575517605125421143357189825756401040449160912677151432414580241655488511718053715535857201019534756942225245965182707672125578597360836190258725459704500081320035576510903976361416938368278626564 (-467032508139587669991/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 534221547459997604684859063426262676112311892290426336802323674655033257867804504829942033608554265646397657583917050463497913824004860033154783079990603877889355311872903901422711055224964997821626064514518564921804228913963532261095642150895879 (-1876703534338250268069/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 251883412418812461875391439473326482527982305514380457282699879757451338415601330960443824008468113423207144589514399208278540264557938877040940341566116605631644501211042297195344571903543348728325865511521430160398869347363057374953463888118024 (-1882340915756614013823/500000000000000000000:ℚ) true))))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 373 44 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 893857311420842383017181072109825528984758598868491769835016820628947063823395536782488577874342743625650871981752537331844792957864271877364299532275902665303436919135814423981434168631478181291785282165995019318787538795644171975371771667710210 (-37467920847667928493/10000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 231729599264747503416925413548380887090189585286896810091137025984367531890132153180624017145833297461393611944173136496962096204177473909155746570839502131066856780385702273953063241805536698310335500431348057068920874473274544445791298763260162 (-448248059820286212069/125000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 660066541053906589503064154805304835596521140062232859059408835875821514776714625877286411136600332475308070023737464585588610867968882198717304290370336211498791295263362805522711662546956761558479060848442672783008317574122379932497769733304450 (-234687456842470375209/62500000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 373 44 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1696429817100156236643007631335807410585315693616045536483811552370214298279701245909326020512521443088160613771692617240007988432446447562361308023608158873472208709192502137182898807524772516249493747814014691291457479526003236409942510042775813 (-1875027977756146061847/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2187077087681547594445404302243116402250566384323459867667931801002121387470042891365709360052212154811183744436381559605847648731489629011149754026429430813323637125983387383166764408540012784972064005057245020226838835775323182706198969778208896 (-919172166972823949979/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1541152468268830121260104546963529688033951856243746829314656780665033948137124511984956167317467376830168867918723753950393367528604466135521616650677647845334657139028740881045816876278191776343666610228469181716367625492835756534462150464143629 (-1882671426299445402369/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3154397345972073206816235859238256223126651217188620610314120143638103469188895627220277685641999676095604074456429171788682325212825071732443399894952628791735312394487879860533421542419519139613898714269321604636539190827439972298769689572094080 (-363313133879910051159/100000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 1709089563439607332081644771973285250908527323508934999392261275856791391356340059395465160773718906362372913567458255380630545394747305685443491312221616481548418186404015846839811381968737042147015535408541984422400871478850329932670772491223301 (-175776317016929506593/50000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 760845009766461178771069393290333230156922962694569164781171102071886302213275675685583352123800029023172070203942659534352539995326275496601950681561109779129664095101230898175385459588311454484581757445712037413383115548757903402109733980504335 (-1864180210772790865137/500000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 1782507580071242262380983801197558504740635389034972144631280942741918439109355895896279350540765484840930322569449483842924294242432824801028473012149679914663890176397672665162144066351195380831215275679190713652715526581641672291760520927543568 (-939414185625262064229/250000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 373 44 4 :=
  .split 0 false packedTree8 packedTree15

private theorem packedTree16OK : packedTree16.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3184688051786136256504363991997208916431651230085542436052050056514680588035534997157844502380043982192802034737357707481947642749668073490533881524812049715125788652746449281667505506312369406411469152506693911588708557433214017799115181368389761 (-917004799442841759/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3132921364534307071216871686654958969730941209643172222891235784590752710269125792292863303244567548937837626821259475439740433435136641539763974021358416355997632839962647876715564723041627928936294833815078317378024282579178493087270199382409489 (-376569218396471177277/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231610582834066844027718418660092499972642710448303213668596938824929414210201136060929479803949034236023379371106949163015608056072175579939848693443282459170965131104685645290372921812687288882756322269649625352037206961299343258325188593221890 (-465257878768279113237/125000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2165578002615649493723945927167403956842784583415991722846106524404511386563859553341420502552563013762690485916466489450974653999181036215988012878660721452518091552654720017676883701317065572376512428165408770359721967038837318522023780394651778 (-1875732396706961075901/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3230844412347570232545624852913336245436929800854192569110280684797439819100157670174878860215586628531478461214849849075695940916062339423219304317467876524122548313296494451458042023146793908360588304552582578150361593173606484200251886913282178 (-74423610991029799149/20000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2525188683381575741392337526167479007980385557615439723878106909150369729923474574180378561294992209622053930429200029212865022862610619239876681258258516528318148581110021063903441117804377294892153267559823678806024066579722700440158996923977857 (-924062028060679352091/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1792785959662486714068594618561866452763837323289296762716427802695092190378872938604778276075923301010926879884008514197769555772055273093804706365303391253397200006757971310102706703812358602487368568575578129585012654445258322767999500742983953 (-187333975632305128413/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1470021762916192886517627683019468673153883719603966576194919084976612228494529683637783231396883707985759009640426744262307120125764848772165622264564417386723468228669165041526218406446794214500896144968202357300589086176718642535702626161000721 (-188251698864431235369/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3099685037297588051360151398632543881471858484648562585061365443387392797467077580812460566654187373077844623817979260561272657492540982234323513891570850467512432025697914644883297999664877005847027896294479473090558801473982065921542468902224130 (-1875839881928268258003/500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 373 44 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1773502765189745239729876813534757398635283642966891661365860561034126649505673832524132075250369972279386637297117437575949976163241044908416375469034036758881455192264473288362845876629928630770329145133035142837971534519481749420467973012406402 (-470323308765088236711/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 676677346414151377224397732351099612161377392397589562747597128272613724819610930907367709883135162155852794088588547225778957773454726814451823635572468885068766692015638993712101616898078575592709478106745532876845058310651175693760457089966210 (-935159375227117696587/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2922655870025198264345196948586889966217696241059802280405910954382635819781233663746624936993776227275140472793823101622266752985874207261415721654512376633197992892214310970595530412304884787781822312503129980908316878031674353744181738705830018 (-1866745503562135977063/500000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 373 44 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2828785516358968598440674219387892527724481215248417092905550822122164397257860751652477285172271233793491888397452432290772453634554746143890975916503700683804634238445484369682790596587839226014600809219234232443299444272662663966588313358205194 (-36527870251913444493/10000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2448576114804100486072215740536813606331010780485765925176300683689922562184182112469756653686244306435720829333621237847898549121758461057097895649023868466424933495995934936723170521191545240266039242213496837352063085074110356216204606910136586 (-1882755996604751473203/500000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 373 44 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3261969583702203952053782642230861672860126036863017003862000983192336027387852456663814397520436217821276279609927257627947124437671503298198213296485271520970578357608714081970679360999544970537456649315202494227164693112414595254743447777861893 (-375702949881910055889/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3069516752061004386042299509646876974432597267049822102225502105382836329850831300983132365443346326438613022054177032599775139906178308498050170553632009990069462641110177986717974499771565651455991445717983156646838375886356457009512279565046021 (-23334596538878562627/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2769879208934721856467840814359367548005477315043881966170495437958083038939842696398491814674578504430877271350604116223921144770787772092895119324192107752445958984609345588304050334204573293561152632358551452709049208641001919669515278350913667 (-372258171149399764491/100000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 373 44 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2426240845100159327656554461308050726320136945971920201965314370215224443170444613301486635886349861116446908451009264824568271215194810206085697403122155648543305098691735305273716825588574993078059522561012279304460645603275092613885356517298307 (-933148289782877447283/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1866824075589448596029861372676659107642412303190241126350179811341973819843604381713325809985949459931429662082347222562459283768698301964058467753903102585793595924687570135655366160177431592311147414392700602188208609271256937458776575141814400 (-1882871512012738726107/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2175572001810103465370237795517412546512240572847249448302999485555586718302649381756771633206001042471018392674493944288750404292179510471529746674239574836515687098611891523662602902673918293763880967677636741371416519590386280735688699297038614 (-185253070146685180893/50000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 373 44 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2012489976507474718347003729221007512243420813202862633412622690435216402192398928851926454300222559315789296686724736500176849074425854861652610504643599040640340054403756143929293375592988526109058442236120525488589384399986610655409279703433347 (-1882242357205439399967/500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1107194312171960030430045518334694874190147167030600439592679238711377248524827621076141246707102446819009021027011388025029830868905383297110945324989019414501635129519924461108624045362505051328887800658708262955875296026810208382746026856841491 (-470305975155014556219/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3209969281522840902509346097027668718631300450594956729211090894672631866464138207074164414193847436509522254300214086572166049550656882211742072441570230495631061385351884538982207182772359583582261884739403926928301388612952497005028089973538944 (-184856865030619635309/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2507267222481298985194511757211163676513379560214914534818577858167724128804789772964353558531183011394960058339860318037424980739402234702243554196358886943696423434465221561172421026521744281607644955799663186702931365320089450052771169753845891 (-29399262555450147123/7812500000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 373 44 4 :=
  .split 2 false packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2269499372209121348651219025340013844673190896120376607471391253406633762735920793261130833470708454295216769196314502554770050189417892184237295960247396984635552158782701106758722006294604935489643764100667501940798752041941094406874333297967232 (-22876967430081275913/6250000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 373 44 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3266040432560407993158892943485737721500262890796393774357897683028720059286768706780190336025186682472952333806864283776028804595905737675221464469278773629387739693860131030380713564487669481172997160836934605691176637477031399896753194280059162 (-117553694058875929191/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142161357159218692589311457083083013179613797541171395341623441266308465690793961542114823503605866481017609953656093088472364873590017469316823739506408080141722559483874066511320750957358225845695172966016726299851043246831970043525189211222299 (-185829404524187549457/50000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 373 44 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2460447915422421508904807815496414526637052046320514136624650142673681848301371285871202432674266949602148297560845399581668842596119124226325924212292547450158488203759575076702188679282725000072613917559099181564849464052980743577576932829462810 (-233929773699583310751/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251764916926759607416537673563761594171038408338931249874748794768127903370489561335977340152814803253093151324590319315433826042032349580847454326138041334192459350138705227519616263618470251286694425014055559465454739420593558118654650447986970 (-4681595146934227227/1250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3244513737747248330721941486764209515694800198134259501305711715844955843643099749685754207889398796265206985620040486648592230593709738366540703876320993040058058223182691658537988341999967842957093190794217014754843957765746421589372731289141531 (-46711556916542917437/12500000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 373 44 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1588002927457636342731133914948778120095716739009364942033885761466687157638847351749857158925211493974334787688011139313709888638376852906308464891900853504413780706120452769664737819056514399321130396519004171850169308462457024362221673996255514 (-1880896923402078957117/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2405862715773062777265834702362453188969839219029474706019468596322960147134510316818098185951545803494278592265981674131919450514389691701057572541100643428901225951557995782810202459609727671012874174552646561084485165094223181905144340384919835 (-1860922430567590753899/500000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 930760239140772666799772848672611048963413909542438297080781932505686583741571826719539751451594321319499760882510138013296316243733181562079187375265297199617768914665071778342379692825613444905090742240136926153783918560056910010836760615878942 (-1882643873638958196999/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2885810974868378908993398673688901430847671086112991186983234987405467257241762166584803509103163660832743373333025927248569180101467341951790070800300628947643033197703338075336802033186303035617355575244891855637145768713839014294913934202843264 (-931205534185613094741/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1813705500505215356890978751853159645341641567481477401489995771019888240176038096257499996095019251480927306262805827358715862818071891202574502479463098199594041808846958967005485444011305706820038215806007345019201623756458380440551273139175710 (-1881148914166840931457/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1779905621861192949487333666123013267167624784995283213991887081483953106716570341563041772936172323301512805888804036067779154688934247742351413128713456499831281568344943113490871089511594859899825004926817489437257165000449118530859352645357855 (-116749694548971392187/31250000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3032545242770754473941582045130321518287381227790843681814134658303534271880856668275554158954932762115033271690012557847398944727590769539890648630243149195117856627960134296892272539080805156712231018299381689274140051866528556927761794912821378 (-922740294498912783/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2062125373599262828213054625165559115045837926623703373474410159856429613832690705495557951401944510305467431121370227636729179775974049082770798490801171875488361076109977385728671963438682750757057146672792565255111616814334662325776174077083937 (-466443258708278636727/125000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree38 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 373 44 4 :=
  .split 2 false packedTree37 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2598297653172407016058154527262643082235062022029515036524316960041296606592517579438809449357627808151645803687026484054073707639753020833045023722452919100928197340880298710768734688499648415247217747626867554727420044474560420830690427667382544 (-464981444896970010333/125000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree34 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2860905263741356493175589759993554461681146358699578080512375014420275842695875303628841431308682518014656918515049720156311075801894327025542852433383492012637115869607440882883363996354772163704306570795233836963365973026857130775500317693460611 (-46847247854078697693/12500000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 373 44 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2681228139378103266747459447422795995910181295591432182550518110716050074045358041608086376532382861771815654704455865748885189811687483001229255771319059059717020287607669046159653302016455509446234496294530773603988500684843562216683265180868739 (-1850019579228468311829/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1937779302765389853543790634157686565642622248796104026948674389052806156724050410324725555617223630889323006695679498635105709695121320634051523507125731830563956060321147035749251440260480168478953927560444301715033812570826764523518833949835541 (-234009552394181827551/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221617781798454619321769682843326072232704065325338568139954645987237815795010437449784116372860764188241859313900049169755618214553630804096876296082122105913006286164800227893724224237982206263241192201469417522723422457250539716709454938488963 (-92763839844261069651/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2295086288732482468193179822978911722881464400390025496373007907863532624750560165107746218192373359827762778613974287078162882894952731591965811860924996681578676830301862018520240900941440596650021223999587536835683565913660841559494445523009667 (-1876735268502362874177/500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 373 44 4 :=
  .split 2 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2390590488263288223627579630280998784270288280387679241993275297191595000363956049786401696047198913047413994289985406964522592273402919062324945267524875451543893932385683932588488506890289320999162555221663694333643071190182135968420294452932739 (-1820950394380701033/500000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2923890963417300705664654448624455409271775840693559849735280947527693888114714346916330408242600073359167655037674890549983122286392235093596194579752600163731806151469999933495652634680853403818489775770726483766635265516712454991569206753341571 (-1861996717012288062441/500000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 373 44 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2441105021382960838027023274654256917704283774719177551361486549202704145632889614585312895419685701703598202545393323772737762672927799309211683228923383163515769641077818269722132894141027064282586475885794507656508823064816699830339974777962782 (-235203309740676022233/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2665753657446174024677626461476254124129968058083403477468610062975874490429101050160341426665578430768401618222894688721908578009859500466257064869846116078121865999871965905608656281305024909515178810735978933362945854130750608556510791860920448 (-93428198458930480557/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2673963493935069388419919365566544918599519895323438031327387953275226908971086119358127730518071467176344062064571201380519127646525126994730412078896862643241283242707229252168435523398463331296867845324227621362958765945396579805298548941947169 (-470156275041379686327/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1071322243855193796499400029289202706565701921117462763229832945744757654497078591069588416088229872426415295648224650256483544145560103538360334131955785501543341193213278578782927890456670934560132024942432491422517976133757023500687100172206352 (-1874173059963753730419/500000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 373 44 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 186960602456254241631633551191954757977016077698454940201482008222508559619586491600520691895405436098212492817254284430445407792141524059430512548875653198471973839991715244829628286056516837885871786710989284950582607405506710408869667971957022 (-93830538790188705837/25000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1819590596274722532025208157708199515664694324428501373605843922355899743227399141248470268285886755016448533527595809653744566868839832811245517971594510605582204817050182533974515531929594720088405781970980226427230895399557781017622147573383454 (-1879755171607350812643/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946609603206650651814790007863042248095057690095236496781658202712725790430578345448900215286040047771939340903428864162436136840247600652427067536566047474478733577987188485016079287611365659559113624696308738378528222894549240241388942100693278 (-117662514832220171397/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3029170654435227459460612792978999720428525294913319036418883887363402827020118617994880498156734015099848684333974656601168198552318428905791467529385838578864891184651895845368593767578053919778108525213619251769452117327673911983235777444086046 (-469609063839383905623/125000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 1797729042111760961260890659730563098177828805229689840051308094468482522359929291861807525008143092536749956837355008827871713263450105000845616172984864119127843484721063583636235575699127919360776373396925079805100656443610648766901132325716255 (-117207539489330016189/31250000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 373 44 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1344005640983128657739494130631273446312100409084625265351383987265990234712066295614813961442158579022665140377569032748019019025602653730279356579658280293273291882556238862559502766625744233939909796436719267945523381171570431452325011578126623 (-1880863852802053952769/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1025807914105307206635590717741493476309843352747743824318865032552930622136847574131683571072705266745860938288820861711152228012582569884260476413529538776832920026055839199825597721155967975753854641002484079331034943580173993114244901486100774 (-470414694343108851669/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870702359483972710775253272984711407382959808007131780946493792954501156628496932522016401781081079165727974211336571865167847997423281892977231007582325457215585956389490702364317346272991028754422447473831354840154820792514442733993494258581800 (-187563788137667669127/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1139042832857904671927309298207865335326754387114074177401551761730021253221694222530673406326420801562138886029212411569609874023139895744872861167335983595360218421629700020463666341540205318623080877676569018968556620746105453505834816105275679 (-936516781440118170579/250000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 373 44 4 :=
  .split 1 false packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 373 44 4 :=
  .split 0 false packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 2617547247103670056743636481582219833443957842683609283823230451706685636367608714521599326957321456595648239506256023464263154252664146419953192504723347905311590521714700044441768340801955745746069356882854875496865239075375607573349733645582627 (-469882557213132775149/125000000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 1673706448118677157322180939130833687107747434544508992814441302521906138006683364695703749972012462731587181038838137816421478614736017158451195899598438504531456395623873693615767373915163908022951903044319746582988704358273727704691409408532610 (-466304870643184213653/125000000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 373 44 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 951049053540172848958254327999874600731923458937731405267363664002403412823666002847307361732523533068203829575958599592828930793371607317976723676294562970147165474818787487667724445760671301858432638383304688573141269013645668936864744722272386 (-938309781277064183253/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1124820140401091427020878077168354419031131921407907970256055951819131176144598827210572610718814098521651516968402013948175855016096317091887794245058156137134210679039958900453644521691010590041896736685378710278645091278850115864290457873711403 (-75263598798163556007/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886750551126443449851572982388585745775021734360057369624443108800322897065067790728818699563228128193909785329069751164093500843317529771095232320076738544590552495565473566808284273931597844397967456500395918525060233919516506511330875390460203 (-188085171325687247949/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2029667120296681366792615614991686901038757845819483847914954207846726020316752414668758594969994163190723637294911666973986448030705359120338557292475321737343448635050577263834860049908160516382982757045849532902953471097786615142115390267490593 (-234165929705522733897/62500000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 373 44 4 :=
  .split 1 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 344833189389333773551903196433100538722894067342098111297543623673770293791391178612875600819638043497130589083944698905996689250066446937923634132145404274419411197856484437407882417888608422785227508343822569394439770644140103304794840389026081 (-233762416971009851997/62500000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree61 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 373 44 4 :=
  .split 2 false packedTree54 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 373 44 4 :=
  .leaf (decodeClippedLeaf 16 1159999021733082213585850079620436257037894363196334270188619378214660489465517427906132843916486871865582325564223596672998697242292815952940754562498354161649061705699098729102126402830311986308010605648293913047295877598810033295886399038238992 (-940523426919041634957/250000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 373 44 4 :=
  .split 2 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 373 44 4 :=
  .split 0 true packedTree53 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 373 44 4 :=
  .split 1 true packedTree46 packedTree71

private theorem packedTree72OK : packedTree72.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 373 44 4 :=
  .split 0 false packedTree27 packedTree72

private theorem packedTree73OK : packedTree73.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 373 44 4 :=
  .split 1 false packedTree16 packedTree73

private theorem packedTree74OK : packedTree74.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree73OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree74 from rfl]
  exact packedTree74OK

private theorem numeric310Collision208S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision208S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision208S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_208 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 208).1 (representativePattern 208).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 208 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![false,false,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision208S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]]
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
      (representativePattern 208).1 (representativePattern 208).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_208

#print axioms solution
