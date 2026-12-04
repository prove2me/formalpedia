-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:57:24.515868+00:00
-- url     : https://prove2.me/submissions/d4f9069f-20ed-40bc-ae59-f2f3800bdb88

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









































private theorem receiver310Coefficient23 (K : ℝ) (hk : (74512619/65100000 : ℝ)≤K) :
    (0:ℝ)≤(107241/500000 : ℝ) ∧ (107241/500000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (107241/500000 : ℝ)≤(2*(74512619/65100000 : ℝ)-2)/(2*(74512619/65100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell23Anchor0 (p : ℝ) (hp : (⟨(63/20:ℚ), (101/32:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (107241/500000 : ℝ) (3/4 : ℝ) (1704649/2000000 : ℝ) (738651/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (107241/500000 : ℝ)
  have h2 : (⟨(107241/500000:ℚ), (107241/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (107241/500000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(43/20:ℚ), (69/32:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(32/69:ℚ), (20/43:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(101/69:ℚ), (63/43:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(336109560931/625000000000:ℚ), (5387430942353/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5377752974896,5387430942353)) (right:=powerIntervalFromScaled (3/4:ℚ) (5377752974896,5387430942353)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1153431213561/10000000000000:ℚ), (577753481689/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11153431213561/10000000000000:ℚ), (5577753481689/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(2346524194239/2000000000000:ℚ), (2934386880123/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11153431213561/10000000000000:ℚ) (11732620971195,11734347768193)) (right:=powerIntervalFromScaled (5577753481689/5000000000000:ℚ) (11735817308327,11737547520492)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(340786692707/400000000000:ℚ), (8523244741777/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1008328682793/2500000000000:ℚ), (808114641353/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4033314731172,4040573206765)) (right:=powerIntervalFromScaled (3/4:ℚ) (4033314731172,4040573206765)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(865073410171/10000000000000:ℚ), (433315111267/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(368506883001/5000000000000:ℚ), (92331268591/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8523244741777/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(92331268591/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell23Anchor1 (p : ℝ) (hp : (⟨(63/20:ℚ), (101/32:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (107241/500000 : ℝ) (1 : ℝ) (3762193/5000000 : ℝ) (806923/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (107241/500000 : ℝ)
  have h2 : (⟨(107241/500000:ℚ), (107241/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (107241/500000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(43/20:ℚ), (69/32:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(32/69:ℚ), (20/43:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(101/69:ℚ), (63/43:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2144819999999/10000000000000:ℚ), (2144820000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12144819999999/10000000000000:ℚ), (12144820000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(3322530561873/2500000000000:ℚ), (13293604342009/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12144819999999/10000000000000:ℚ) (13290122247492,13293604342006)) (right:=powerIntervalFromScaled (12144820000001/10000000000000:ℚ) (13290122247495,13293604342009)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(1880603586267/2500000000000:ℚ), (7524385264317/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2144819999999/10000000000000:ℚ), (2144820000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(806711236779/5000000000000:ℚ), (806922600131/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7524385264317/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(806922600131/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell23Anchor2 (p : ℝ) (hp : (⟨(63/20:ℚ), (101/32:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (107241/500000 : ℝ) (4/3 : ℝ) (3061461/5000000 : ℝ) (3256023/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (107241/500000 : ℝ)
  have h2 : (⟨(107241/500000:ℚ), (107241/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (107241/500000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(43/20:ℚ), (69/32:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(32/69:ℚ), (20/43:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(101/69:ℚ), (63/43:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(4640430711319/2500000000000:ℚ), (1859512708501/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18561722845276,18595127085010)) (right:=powerIntervalFromScaled (4/3:ℚ) (18561722845276,18595127085010)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(39811554393/100000000000:ℚ), (498540005931/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(139811554393/100000000000:ℚ), (1748540005931/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(16332072410669/10000000000000:ℚ), (8175861005271/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (139811554393/100000000000:ℚ) (16332072410669,16339452966267)) (right:=powerIntervalFromScaled (1748540005931/1250000000000:ℚ) (16344324624200,16351722010542)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(6115563849209/10000000000000:ℚ), (1224584333029/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24748963793701/10000000000000:ℚ), (6198375695003/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24748963793701,24793502780012)) (right:=powerIntervalFromScaled (4/3:ℚ) (24748963793701,24793502780012)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(13270518131/25000000000:ℚ), (5317760063263/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(3246268037689/10000000000000:ℚ), (162801141507/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(1224584333029/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(162801141507/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP101D32N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229540140587, 10229540140590), (10460723932239, 10460723932242), (10693537972675, 10693537972678),
  (10927969168018, 10927969168021), (11164004721251, 11164004721254), (11401632121263, 11401632121266), (11640839132456, 11640839132459),
  (11881613784874, 11881613784877), (12123944364804, 12123944364807), (12367819405856, 12367819405859), (12613227680446, 12613227680449),
  (12860158191706, 12860158191709), (13108600165752, 13108600165755), (13358543044319, 13358543044322), (13609976477729, 13609976477732),
  (13862890318173, 13862890318176), (14117274613292, 14117274613295), (14373119600038, 14373119600041), (14630415698803, 14630415698806),
  (14889153507798, 14889153507801), (15149323797664, 15149323797667), (15410917506318, 15410917506321), (15673925734004, 15673925734007),
  (15938339738547, 15938339738550), (16204150930797, 16204150930800), (16471350870262, 16471350870265), (16739931260904, 16739931260907),
  (17009883947100, 17009883947103), (17281200909768, 17281200909771), (17553874262624, 17553874262627), (17827896248601, 17827896248604),
  (18103259236379, 18103259236382), (18379955717066, 18379955717069), (18657978300977, 18657978300980), (18937319714554, 18937319714557),
  (19217972797373, 19217972797376), (19499930499274, 19499930499277), (19783185877583, 19783185877586), (20067732094434, 20067732094437),
  (20353562414183, 20353562414186), (20640670200908, 20640670200911), (20929048915994, 20929048915997), (21218692115803, 21218692115806),
  (21509593449414, 21509593449417), (21801746656442, 21801746656445), (22095145564928, 22095145564931), (22389784089296, 22389784089299),
  (22685656228370, 22685656228373), (22982756063467, 22982756063470), (23281077756534, 23281077756537), (23580615548354, 23580615548357),
  (23881363756805, 23881363756808), (24183316775167, 24183316775170), (24486469070488, 24486469070491), (24790815181993, 24790815181996),
  (25096349719542, 25096349719545), (25403067362137, 25403067362140), (25710962856467, 25710962856470), (26020031015501, 26020031015504),
  (26330266717115, 26330266717118), (26641664902766, 26641664902769), (26954220576195, 26954220576198), (27267928802175, 27267928802178),
  (27582784705288, 27582784705291)
]

private def supportGrid310SharedP101D32N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101D32N64[i.val]!⟩

private theorem supportGridValid310SharedP101D32N64 : supportGrid310SharedP101D32N64.Valid (101/69:ℚ) (101/69:ℚ) := by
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

private def supportWords : Array ℕ := #[384113165287243343200232268249476142940797893402840015362580066370545767797085474904536704300092589951413772848842725825738366722272783308572997763025570887735926396467251357268359246636505097950237401318907834535617435769070262769001812859852185325307702020049567882340730368342876915951648716217671641505948405465690703416060232076562194362386038010306947385606961179604402749314703991203150964725749829143986845,
  956156170661539835260546597096481638973129160175644388284193022374730849505175066985883256058910658347880890559165629095797122410056181158863673851437441751984231010554845905617665013335029638645501366162482850559365502431416287032807344267835556687454527202465178819196331337514338946422205926385235460855428223310659787499346258327025587570377417273296622907790319908058272521588322060662085066727089719014123076,
  951509998025539770121551966196690378550261906081515353644885851393370683985115160654715082003480618543732124111114486963470245597768820368888225000635621229689910714039781933069003552448670124353062398434449776069482551402310456963756150510356051571564238936946619037694030134098194922676595798116304764302192122171205339669026458260529403590248932017950900514903363617500512834822189582003004324568707888532433183,
  959680089400626930578827420255817780426584637544925740677360668433153225527135840091723463552880810918849018127519905463299065675081119104558553814047994108401363917117854401515807752877135362339771042431736140016273287658428642203283053866322060738438497724652719137981660147759527487866171965667818960907955185011991000661480583874691218512764900983073228058570400603603206523474891138945606674987251874140440925,
  387666414506923326462952441951814667821589700631890863065972636358937563123223058231095590996543187241031997459707896008743302576708063059559525278270957085413581268678959700948333534947026207438619143010366425256765484247947448306285142007803397861342933803485234122763401380383071268396441303606479356625504342807308537616068735602102792591810272482088327123628294778090963720174215181932651044546412070115481276,
  971485397644783842080042198356486598800576934262305453276136543145141043858245083429456243970222256672470413184404341097021536870998217519746942476216198991778053377022731313553516896347476284928216734869402464690987967046469253271676234179819636621991637658441163939898034738958963361461962301511251084619663616182207133987586463891743558892289018236991612703248795828528048565792632128015164091074689487011792821,
  447139566062557088196397015590977101753580006458436502622525134912431972949897527412920480973172327623340082992900741499110048572746189051984887823101475807969804897437153866607219611776296793645308047319881830266260894161146996018114276956508258211114380821965069475068007864359121481637972681238389813613163386659158052084601422210126758011261333104593160197774277520309501178672323174108304481806718474084839784,
  404638117976165796545673186309319173339712103484666141221382371136027449464426055465074012624191744779246899501946501672766699678448364035727953545225857566083201727843891393505586294571603274917080043354122185052223588206197628664725219267024449239594975420139081315209999507464068427320046652052181681982753760432977967427086130684756841002801377483687453964963996140394543943733496190927115643786958181932093443,
  1040988620760540484616358688504039691320296853468378255864808974507062795002704494792867696920571470670292821548633303852763955722221602520999084727322660391705501981853619757278094630625908562891814402281624118670254831080001993575681461673779483922994853952730481386332938179109770172499494070355095655390526499079372481470982532414051056868225650445518482889115186396944567471522283774851491130200660806612723522,
  1041311100373073852667134492524231996509276039288335490754635918650153003823942919176001723444855225984235354412840067523557084041945634301613274567585952722894102557869991150881870665596068370193063107014340608552994009582818425949072410585734676564233785972838066317320290726869638176066506068153298555897695480068277263705436945746931640548057636231871263355294715875056426950800553545458094954289016959268768281,
  724104234740597256571193751950752775723992077559672865710366759274636409112724197633819339359883066398158735636775127819963270349870941953700197503546548374911840777927982346672715292690749327826861355590951117117563718218965301358982087825423885483176542828168070267879343946108560512252721431921590913838212145937195194569368322005947036276503636185132166622817839645184019281096979083717649191182395062855913800,
  516608766595271387121462444045060799588717414277890938944556962570245225605866129795274046728191039610307175065607923033493036010019628554088046992320970524212849718565237777705637855573367447348111600064483063994180334396654605621123639755719931251303467345227236235072744021961703585619382046679813346291937161537652649739576068854882675474757807393314895592904080506407650663354381772593966730403740312908082337,
  1049941165054105084476323133484080274326273436230836051602037417561823713864216805374304696943481960631567359465377299062795078796575896784949671786860711640293532745096377910263734261716266962424398333382391742204386132070250336012644185280252516660946043325296628318533603413976039766480992401819893726680735427220634109434565997825959002804547789106955950137979669083612310264338018938884436234528642235526405001,
  671113534789493449350992788590033829177899618668369284929682158026171470450822813383215934738681129686746147838824338364163083514564350509441133075799739379821487992181967814795348932808724815356041616983832224952356680550433319428237930955797694630593606079510889752615742995379886327931193982494643900808211301714751780904155675830835066430439493650248256787932548311280714403780757616519300006457886069052622041,
  541014511098040446434455312880030376386768600622858915350156030213423651251081412425551232953502242991229030005399242431384503872862899427176871397090657508114679641210819982078580024355347343835420354538612172413795163634789678197557542931222297880903081363886270669686780885391406628671027950984889733820251676505823890838331053021425954306025998800549138979055658322429922574771369717414335775747004009984244343,
  618541453317526302444199291669015218167548460157110020691886176789865046830348712605822013152558175570734891369436807391562227796330128169493773841817466250813674507429704768939262398366664235535851060455307885016628788076685615657387596545324551009457477261600206754122033710557302836584245491363496729333112527637690403998272260097685798971402470501535093803468285267596887420214442198526577803583706208986376515,
  600057150603418501208098307722527582514515174238859537207429023865735163042876118423441169064552127667550720029184168760132163528572318076953460560625511725166504237567710817617188743333209252393497331524220138166482733498376406918215424332763932578725677853261643238226960086534131582441474122262943591204052946645457818703355702714955652700911600766665424489663666192113230083282198548692439984366092700580512589,
  1113980666213893768968806126839821624702740201442635462206462137285478077034594531408322071240692593067026947230267144420010816309323596354499123598480913144536312419255723414652629510453267837264649298195136880226903489230899624515304115399784049124581828136333807582107476680276778112160821790344063703830368072745838340630624085377409007902636846791958487248478706821839389162376845873534669676073261381544984103,
  1062141711565985406763346405689897683339939958786153181763915176102648295127910964292582150557432138174733352656131529893686417774175505524355500983332480853307104258619441661318267526225168479233343089535831072961127227899109189309947113377828017863053738755318270103049389710353342207742671553516510484891740302324667286426924157642793701775034776898155747787896086997519985066238049187295406409581083492582703728,
  687805752983807266219087886172860102214824334418378044220574863104903860185096148751099010156792422581387786798388219102774907101322636503960133758034490838123386932579283888521894401250670656658549996950639390191037509920162927232026941244140079533837971426663596763985349336358880463915088612512174138227985305264393764770236159342450611111561347208744765364970763921224468170029478895569525799449282242513173202,
  577251174110673538337706749597407512594717856397360181493502204211258961582777843457601275400483871820013495402958045334536396719164748438493215924832481807751111880781404815433273782806786203876127259809875444574766380768127551867400420915471523108827671542167089677387751209441021346138907214323650005165341554398454236585777744728829924964649514441253247457918111807913096515038980945174980092783292848964798907,
  939468814546430120476799765969166446060796783222910077389953420730674772775986052833658226110664493038630294568782502611365977372120592901720732226158923647817148319460763889454427235238561337109362993399121359590915533063748757053364024540737860845377868577944844534575905704411726567023924601526722014029406563826553306973389116423992275043822146764377891601513901443075433448456710328036449286313010895532563709,
  991963336351094034395318863898454757671905252227649203861476749770610867962807036753177398222593201877999331927381028797476723417888228194073806566348552160069775629216130941668141132735309628952224912550020231414422264643966101766624771293827226245022968914082135819486927745601060098065615554799255194422869042651217458664347570941728313150492825596338254047168316933361447282613231778502069584184689874023891957,
  1189780892923033197971149828872005152230641122267752315586393135967529185020877914678201567572483927160142963286276568841228857020815780029903140038226763552856947459700583162152765784515956491584720514317383708671518859130095966928129782852908588248209241744034983081318358654885410471957684630468731372571689823313398059972538412459240591429668451630159385902754699538854201508585662421332646424008846452758151585,
  1222420336305760295603228117980083169815439445210633528479268685022108733016153727741567049919767320271878954761311893958329050076440878495630776759936591144059271910395927005528429247545529524472425992790031210890933680251007124881165992059807667908123784085839301001731862584749422500505515769418909182736179622488071148335507603542580375746664690106079572333412294051178667487281426200021885888226677759533404389,
  587486411979522275232200058621259122451501685424998116334548385281810767362059934540758889609846131260430058116908768062559020987115904876103054970990346808384709991691248896947976825707280428399914608232058075492374446734228786185420279446938650307753093014805363401553684913743796074195850393070959907436348786190360203796262498196357221178904615136633101950755659967253553843122524366938579279115661949262934849,
  1030969925678588114235742043853556868224279801584724045923887391760177526981810011674841492649771702165022185886156879021041755684598831886419722501798601390707657436930072267513242943475811257442447052713220351803265633316488101160242865480571791567348774688767306417455332195459252728381287856844841538906877621295075889920946413665390567178994308593728929619013875231277158366706914481135129507255532802649602215,
  1038149055743638391149891336949435622027355663767389725120688850734979800686484928626250990810553119802547639865043612830765728796768191849754912237255664090363097455753369755451297013752955627157637898438854108962595162509366576620407521632933447480789606845701360048159494319833783326208384252346368532475595810272602753585699733028054258516896036317287497963053236539856036121751159842891843474695591356918784448,
  614717571460329632325381982990410850886690889680403853129063355049394191483432928957971036688576477090601134687339202830036010797365980678487456926741629094265371494391525212394495729756715697503798252636956967035539136836141319934856830542964026675469350601763761117458872721983246324231227727228369281928030797972335040851738617891599449776284382898253452322919700987963329723644734941775853637438917502418887784,
  1079861399423720284939074089154678756283659699566486083214881497227877349916681178256620179766458736385930965917448961650576690256740184887120035434584503562652783889709041592905894294191766264286402862316351966830756004754035607343433570108697069017329394306970084814768495934583700474526580050523294254144980971678762943971070765720683064326993866026267804438777985791281267124011004809923252923136002031601215901,
  481369733132279925326435749282346842565271492529719679536792323072687018179125594693646478575000679372474058601163304443934787326238100132998217020128357734917117910438728595466076321389842308009470697031889724671207304079094810550891034200441737510126971387970516022376718056328327511851014285439555036513674063904580717326933654739342113905977854147028601919814105065093698648709798428823558457040489114546503833,
  838521082554699843663058484525204238003322439028894503766265586512051776849094330550356388249059493175908818169988725259277915879045792827247768073115430123040436080762185205285258701460984909707371078489913726706196154709546321690270556376375293209815898852695341334091230317734667619765286400670450296753040179489477937021402842851578441613382870202800969238404635242954169575065166530004195604696656394945412683,
  613796290992069508713215331725267498969862615109768137254578532539652956995199447012625807340225750470851593538960950296161845702798765475615823066407831736454915719874591057861859538841263902793857594178813521223402112171018522726101097764600075314792598523528758511920639830443853127373493411005439773221370377096504345768753813940691866279611547914641554707767162454691358040983032131103053067921786747280756224,
  734458999763330388337929268108853199551805422188110636170551187542666961379081158660184276662727219330820532586532810876073288743023172896018376184331797148046036816484431511884001839328265091450516810710156531929515415901133945995679240882460889147025382760945953085217418321737508197469200034271451804114206488830526667585101383793026192462533250125037030105211091025781824627674641407701480741139600852903367804,
  1006008939717147168260049149197541581095706521006366748952582008501117778779061045592638680502198419319073920282372870253026568692895764464362081336447028390959853124044522381055724597813206115079609078591378993381589911306968541363047809953324632790212605983437722359495991950024747612395394729084143554009612498515153482246792636352128104108533002017401454901874043199564898703968455859911552013080379843309071508,
  756502111652472872607858511598305850666612491377983412319273348449119792913615914739103597058305936055339664827233193558655066274649636917754225177273606689854139481426402959043455616060290371441848269093508624771908535343068540075370361199176185893175962292964477484652374107957719204354879896527241145931701412903658860818506663588223368344469373303492290756851033951522567450905696159720345451199117924549383370,
  75946569798399716733485357685765023137465386275615288916700426451696153993366106354729290262084221644792156685632400735305348946323131205593855000297111585]

private def model : ClippedChartReplay 64 582 42 7 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101D32N64 (by decide) (101/69:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(48702294747/50000000000:ℚ),(37764899217/312500000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-738651/10000000:ℚ),(-1704649/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-806923/5000000:ℚ),(-3762193/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3256023/10000000:ℚ),(-3061461/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 582 42 7 :=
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
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357262386337940797507726607160710992939448847925114312866585511235580655247869033273543024224322220173545687102160699520593709569521878796621049194465897543332638006371811145500696863671074107826283735748581967603728714990121378011601127954792704 (-6555408382343858045247/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356082460346497191664021599499434719241326461285667112328400887913012836265744430680493444396582705563436341246083425991509380725003256974830148536172892033578628310191837308729030645547185549807273339168516557678882580021135350924219364741038336 (-13106208879938763612417/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357887252221709232465765660491864128695467011430850822956784270483338271798299922977477835424924004527619116469494315788774663783776565785840341428289885911067117528761445817680670999765132292551575028097115918784623188310860067678398276539072768 (-104906054723642564496813/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346732393389579650951950584351305434019199044531264014450163830255648265878021575434287400935806507411675711351122455911276105373254075929915959932818826183518001413196749535670904191457569362608598829370180555739216316982770751463899707658813696 (-104557558520401535543073/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3345556348390912449233818129110476596905716495408805262228637465802047881283691730899831097719524144832051722844573034558315098810162085472047394553864212151120476175500793997028239162598930915676729462510723468082503745675970911883605307679916288 (-104520816508932809372109/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357801349442023461104731446236762166622854254346355015572460476216485294220238260802171794652115217771565689096290449146292423486497077488257137437229015689781561899576858963147036889043602320420415313990010482418402110459992257452393834125541638 (-104903371423454181247077/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356911794641587087662552829253734384471273738357431288564943157412189371735390355876140441742861317566712527828390964067600714772143579263610143766291828462724376517248948756501007690939623881308935761581816077741669031910240052077715065816826118 (-104875579637533229772249/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344764756099390214724241958990152065515486747504887011759497494969225637466604045902107841139655492552214689599075360448863559937947935826137069207853398829896737290729232694985156416069069302106346092179190938114672908299406443584919103703961862 (-13062010988500995851451/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3343964959024483852180000125542056799626064714213982949931579658546716446025032722118377537685626188689910910662675513726840410571841773369995571795361759318472578596768683585550263484498311466789037558963860531709173574365288583259199663921266950 (-104471099266275835420203/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3351160189395394609223754344562489479546480055292331867569549846948364537201407797581505255312413721253118114291763043696127197808911054461981379108847215044709821386439127078982324462885605803957003763380707518961239216920357967280055946630742277 (-6543493225651903391571/1695312500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3349764568765206555892395942662493901472264124501194166254258407291935279000061057296625395346791858833103684571629161306439483879485429004983945791324679871666525947779448572449684085961477318497479327953319697646262395989775532895785342535549189 (-10465228803938248190889/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337596119645416879166859742208455778647260045484489042542327135528885667815077536662491006742881460279520984216427072092045516993481437548767734681095615637513676151741142361782954252533860426145314311581132179376501251305094820824193012961984773 (-6517007902592519375583/1695312500000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357244492096083797437131425539344098283393727237620986768867508152087461612597940203962625032173173797795233902116027972699442293435848461295594586999322430257299197274995391533863383654195347800620183157005378455184928141060398811471913961644160 (-104885975775239895655491/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356554274461486322019099529953543076015757227465857941928663277954965061738454483010615457018637088862584737991152041102685300263518039519366057887357236717444243367543933008539985235420056365072349698858645989722187793221743807676713535134843144 (-104864410599408699580371/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3332633449903745736835275785277045318527360573014286701135494291740016120665443619261464351362492680313856424879968021451331173553664076346996551353516303350651820398521216131866075356944933269718912164267058564438006653169382631531793169939976457 (-5205854141008605180423/1356250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3347115048858460840790418422157641009416295636557984373561957426388744638726943917764476980996820873570411595656768913227074424836474322117082279303369571624702506502405569063662475214748267909653217604678134778838883399566133215697121264030531849 (-26142378728100181858371/6781250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344932211821221855395790502592741919346457394086914771858851637464154111461470304857196249416605247835401079009995468174819324198970998988043011665662409868275109382938021186743376557633362856626909570280917705579214241619841992231829745047568514 (-104501318531585909611449/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345369670033722872349077531197323171442279117508655688406134135758406722812187808590034752283818159818969576587635767290429699226786330712948146544729885067713422814153682448938799160027234498265063765275805392754072640423279117159383024771158146 (-104514985664433108531069/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3331405284995389458561963578622173556801670454647447428124888921901288591012377844316136829113180359341391076057341379174946382846271124563732456534148007286317904889555753014814425314332358846444319555738025186177930967712770163238189915359015041 (-20815743254615738812557/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309700246843081279544668265042854794725467879915884945004521503608073675430564151298989991155358134416022924538857401565871749387831130318576350623116613054952174179035435123795524790242070389013457676253150722247636405773534987997668715698405643 (-103400611048075410771081/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357756392438464083699933357492067710142550725156336964632951826929804131486144715378085391742841594757857668345922606483812741210319838097108690650542526054149363947163525184404326429957390608195621188877148822022283670590345247237694814427627788 (-20980393610681160749379/5425000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3355527452332685572953020133896164011675652718768728839568122649276857005605521875613349979712104077063100594071158157487779746963668430207858009424572569648063618766155889910085810092404502229168199195775755707732545140154803304396385147775435020 (-1638005220868366024719/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339498431231709764079257693463113273407331363934447597995579497599425410835571937425254154306871462361578378747233547065382358862451017312667534580670840218204207557727890864660933652320583866131231409749719031904047676967094624559030932640973068 (-20866312255094707611321/5425000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3331170289580493399606342401102020201174654093486198476338157804531592750308084488382827231866623760472757506494679056237119664304049436461409881285289800530851412542429878743666267821089853903093893605839181210857269768932082811411798797886767377 (-104071374043264327293183/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3347431388840051733702112576421034559490171891833724562213812062275570491060726288299235578329808492840479333864113785944590031087740144692226818765936241638280590278778531234781260171601632729632082810879087603415283327393861789632557732148117779 (-104579394854842914353181/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3102884746535840556993361603733647746407295118630167796722830583753217727821057274593604917390581549210400146660149374453218607216324349336635776571567052772721968052321299771521682444509275353926683347980159549039532253082877445366738621929279764 (-208144835557801755605621/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2481097167258236270952956014927997471799394566316290305859118531813595181634646114833019048985701723080319597595605582340580762246248221928411527250367177543331835528004459807161778164072347412660159796076969955045480288954061698181670995489296659 (-209381567438539160123521/54250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3356942087222779759599806291047860858557296407813314061876204346356702734589026166980076476553797331429363759089206206318317710370294054460133662146980831089592974930757120731368195075187970283187520925024956150168232748036690028641496703116329230 (-52438264707632120523627/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356924896248070257177085750414933923295199902150104520992175236675048916534898569001377449244246544355672747635978315991668985305557667408802227122714401889226931147784495987850100261411962560459736073701564225989890719743189695965909736595763474 (-104875988839524708098737/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344031274511773026088341828795543845861814615219363963859877569607055029970965011170370681260267404504498291153888302438839161196363107440029897965987956314852180169098613957437380069485467497736997583821105059865840050277109282469495210776224015 (-32647865898813792111/8476562500000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313528911333329013164880921681205619397463206598587180437087141721872884083300142249083069219575856425936133265007000532517788382022462270572106943195587943203705283444010719462134893260959097166132207228256698458570672502913912336268900167643417 (-103796288725487355994677/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1732663078214347211583486410655502900148435730935161695123897896041940992609040014477444463198167301143918884418567495055834497753687157112919970977789690809674580391976390192754588947483067666867516533522670562468865155588943105064650020387868802 (-417024808685334245733341/108500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3335603216831789891468383830146554110720830682084851231334811191835945135275883294867070728620426788718833704326209595900411881016216893006807820371028073647663056819933148517408479608635440890254967716334714259084126902355342905695760065126285596 (-13026232905549686793/3390625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741222375032165166040281592238463504619744239492084763084514734073958371430186202510914001439484430020100935623335748038024212271403037532542165314707683413691966757670998054853458570219513614882397183860700249355279828521701601308025422273224989 (-419471127025648454167267/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285456544523973807119054822094306997689943516332355243923579220192374885477683816378339010161161661596004785909885264702715705302293661907494753524353853070096508788247040692441254861105714059963027742952818915032813301232869006359966045788897552 (-41960251980432906562881/10850000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3332330550138746111683737680829916115127265464845484317403324670735436073780275907333485285418977602752217708943980030870211430509900620791516723116045057959350468622663243238333372434803141479097350989689117073120034095971541222285564367060652163 (-10410762222537979355089/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2837662571042054104266012899745407971534041258737950370848950989243020145780369481404693076069355766698109179643203344019763973686623999056645171683440634699810063464623363012862095234185082366869602577575542426786501848319165051057917963667275905 (-13510814989171029951053/3500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2194536720452880651904060955506031351690698267472429520013857824498976530236631857633910479904916668233513333143431971781447989025260725541972966558847768780939841732668748784803146943306134355829604073340022571756910220149682369091765000008065305 (-209417387346077259319111/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1146236344131343838425728663729273289273004082232889372867192272035090080647518442278727508648505493362151507331056662645440391752840627790338575673003668126102578871885046269456368509077496242367059248278711459979109869094883903588038207121182850 (-41804736899503599040321/10850000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3150930317077083766541192970374536910667256495492414344868986337921550382690201712154133947061638945410784155668287392135584789023443603136014588985417114467363505392108546638679010181199333182158809317833179916421229285615294409388796754767077660 (-103947168145656731266381/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2348172643762600904679928474383054463487564141683536054501110615546282110810585748231043845317148509940378682294699298423925433753961865401369057018167439823469537899687749401541799090719215742312771200559688248696781449571856168192046990332793116 (-104608590973777853170711/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2285486587985234137122784621992631663355401756197321830514718365580607231203291518698255522285150283865050643616316566433644220595137805077973568676199232580423190895152823357935343354003315598078784407093929128609998704745014677112197258444095773 (-6691018656754822721259/1750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1174789771716327761370841960720444291178641552866445670390948220473329660091241603237618573689687897414843516960336946952854441384845275293526650224911411687474534246301078932121982382668037096664651544179294799985233332023576565497373717817708829 (-415028116009688325727241/108500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2543688933144012662770632161468959070433030126433180466846780588094298031142613869794507611784049017714513577391833800608567275468934050090003108186618491095394243091880623242380523932414718203800788410547668306715627366825604983480328334532657436 (-6542585986172499500599/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1971181991752823024905072722909076404689957516955394585720225581516637073828342237294386336574339021720198998234262758105269813789053893671355972866995775754225812053170449523698023883105656119963248292863088992353167862198409373883527572497326209 (-104733450425455241633637/27125000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2936188136471962619957813609617515318288102626000118369479193438275567788902281780757067041005005921410419809876598642698626431144554642485335320449151784243002500072726556572236342918626159494366909880992035611526614566329819917319779492148101388 (-83514094195631680235007/21700000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3341558274658978941298600666597014408083102781059687828673342669849834678726055311052280112903128286917005635120161905572012087494911325080427059740876100866445084048071333997621321981537507313016524101248847614745158356833138179026447290308464908 (-208791824269610888355251/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290255405114205818687808254922043882186362402161694253820183499984434591530614803987868538173786035600482322682392903795803680859350982486777822736828794154538061718621239761001012207169935767768648092173885768943834026076217121890657824475275537 (-207675980991584041351589/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3149719733847407682695311525381570651603715102217110876282881216826897018839698027171988349222735400769742369713193148341989406545937837533920247796623917837578278035039868497637190655800633426033429383174622565894641984536456898214593815872708737 (-207860602762020823891711/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3034453310728881688220004958904876150871441953856020843257235390016612943521582382451941212347949551784911719680228878259835588736376273792168125633533348607723305785488270530725859753348564203274180937602496261724224531581691576575221069705400595 (-209370737934348060539271/54250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195017952207648028310820626070358688401597905240353083406211850680829640147029426889602608079162533689947385603281269313052244183772067241274009719735940114997933782060621620939000153397772359517399703138721225038907661923180534131053579000611090 (-416628536267583937265743/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3308288529209301386321324155581920626741072611714429648845467890057779592082945571905506676892396710154163010404846868270778479915769377988710229845962855355316641885500588069527316394188958244457506800738346515582040276802717250031045948159123735 (-103356506905935377169673/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3140416837883217087988095589975487023786246265996012883722102301005493648488764749731408215306552867510346289343176187363963884001109929236126727833635472268930906073850201375893502922458184178042309351834608813395935717662791549503841175683690767 (-104611970583100914583253/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354859713199867861555390294566049968624291409184337072629936017118036465255992619024878365138383955610724811480883988286549921896512888369090670604262907693013932675060286405770452660235823732856627492357534942800579298489777379730874123654029584 (-52405735556106144189227/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2870361263568190041610511879359181282155304761518688275320793181356407464961082482018737906605281014903356793309137680728443465635490009610734531486791455759635074837266018022903059085417728457446518522750778240011596297649996220373679915881406595 (-208703028416601215395163/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631011400824879489106583720086794926277747413801555120101672996815742311092406967548836300401527623923086473866015571325013796882510868524422488224424055941183067792135253032616858889092216310326809748749758937142743747074283421754383549523329295 (-52367941534668336225883/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2589415623525427621535999924595364762833405914013851248171929304958009099428756972374733210065189131709328476282470325731507334870906135877511056995944780801012640203259777605222384698652823978979512329716723461292592027568413840176454256346640514 (-104738976947223490621249/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2946364203716753258100058614576530222343975375902276478213341116017207036873564003849615104544715315218888395569694738322107364915508092809046033990448879601583535240452264090735647622335570789264785499419419469415281676059415947458754642273202306 (-52438526316632609560723/13562500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2847959626283097147263490314323712595573060840320282044799570253872367780343110923365343260607028276467719982446710988115585364105923044042516452993932786546547325508489733126518676737723617067463233550912240759970981867866038854359681408612417808 (-418846620445497457693047/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393891155407562958896183766250264118048116332258882102816717661470514428940968265220400513501051218258796484550865809900953082114638220070645901686113614519372840807470427267388117147879257704007039066984428179156369885706248556755058524436074768 (-209685753101727592464897/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2372374697038433909466104953413626411857172850839806099532711691533832446872706714951651961074956271829413138068265583265172932223168597148732423840297504032894420375590719223850745855071082931372283435840737874705336989293652141945974412007239808 (-52163953493100738994209/13562500000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2841564739972651281181598141296711399878583463000478461645081954270518774259765119578468687486563010445722963804583638791494530814847168204044617846091605868195128646202420668344826818874993206120695056769605318959966284837336809089389989154078988 (-416507902875236897843851/108500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326582122618181727355430773954636715194582018358102049563718205768595036176055791819570548425346694414318525159981815761935292887867753842244338982795225552097126829808279978465298333138732759516424715960771527343287084332237691983358894486475020 (-207856058979854903091219/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3327291302418822554856704199811949415719369840209516876474856457102918025647162302297504677053040362259518802487319248866729841643220345373109654279676105159314419576909873566871566179527774914330774141703941536855475445006422188377157126668517505 (-83160151460195145842549/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2975905018376430852785793043920376129426709005115625357423927388432234341274877862714759327086749312724574887435890767722609126581893948855964937322855599980737026480515021403126412283739605684276945537826782905732417778430721445695350390432497939 (-104894406565375088660637/27125000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2592775182781550027704293432878975308857696767848591822337211578852968642910895793437086781124959482015868720983162731768583228896434427188230195114329954990747568874163604846052502962336057136913570955833342047841670580585091125051485805145985154 (-209386226886828020526711/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3115844527477839132062619972916098889539903914804144265634254500801667653770108137256550814348463885102092848520033312177199862346588201954669965852135348335216341820474726574075875429804585271139352676725243991554506183859345818073014507071160448 (-103777900205386191933151/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2574931367783712301798301121049681545680985586994785945228544256856974386736062083950133260214602892798820047161858624789655399803195976214682078283842700541818581263603692746282155457918600359956991423104231767237713628995507914787829322968592512 (-104720524581871282454379/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2402051997618535127707899475272844162549865208416021174292760527347458177997462127278251293155783915041487596363221146372268177085358028548119670095076437636445993898015489937632432120410042276737751870647127590730688062093900989773003731446808705 (-104789957860258133533487/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2196397409042831053244427672382236004185498967716996097872993752374320387450118052444670565197220648528636297070851573300761738274245172547920804676404844833553241273625967618042771943079821558525358291871554517365598237410247942397875109690716290 (-51577889069449523035841/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2698461049647391077388516937132742860277239446288392774101602404972991325039010744370881972998980465026636438272245652867624115871372540801225412268715341260954051461177585158244865892690271288934551554859565820461752357061632590835909715311014160 (-209015402576332877807057/54250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3349303355751288456057652153216798417019197451556560846313905128807773516970833691110023315524944169390261701198800140340439765378075798668671786219706754515796912730468965923632322425322806471997417867303492178986214166356418084445316480241975564 (-26159469996073126572507/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695406473910779233821694883667795752143713184516378226437192139013777948527062140734440522821236157642621789818596283602906230962268912522342212154967659797914656993270628273656742404197589003001309107453848703583231617756702636791975467200942210 (-103780362673252445464399/27125000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312494743969879772391221505241956564074464879549174157627500152300252749393917371663391552385088954394889338831359934580787711707105305538699741297898172623230561368047036657964037702676842723349688656561503649965745459373350468038706276048928898 (-12935989663855286714079/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2851763988986368492279780655081169402864204064615517910263645058611006442116701410780298117058967496039021948883036957720335028005586767333172615906553865975256496870611033530114174097864942998595186004935007148362207206373313587076324809069424930 (-104817241548825080349427/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3315617718948291661093001638203006400121389176843172048355648108099280368364155455402019850917203598901284967819477050650766660724187906991974829032844549023383981470396913643811535927427715330031956446882102612988615131508173509964929188666769538 (-103585483659698179378773/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2965372056077893245961558278834846686498368381641702601098249647866305222574062431962743822773927828503610020104408363822543566732917053291011209826059162622044077686126916269124092617205117001363120270729893250937532219999782327804646997477503106 (-419513520951306127241261/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2096595674210035549411489575241956017780150749886945184593242700667783104884702328607420017996372622242979444314025834755584228020547019440715025208471188594620161418890906906915492172531044423640482221538132512901948764172008450863724613201911938 (-411939094716198213725839/108500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2166763372415749507135020969808753874753869178566165731474887118403625470044440487570135936327870690367951299856829873016999174225873179026525058387631824663841732828276758118747863120882321775363343012621036789625152298424902550489205463150026882 (-104493785653358075662957/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2212409734060793720232753844867195953890224438812056028013179927604970528828039716741250492836498330159639463006514438856562597948314942872691813879442889169784635796520368168245864003239228671182141641891783423934328781500340901066474104797765928 (-10477373419504594092633/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1532589357249649884031212246582714064191939146417790769276327814285131725230497960788379020213425556186118292855337611929930130948125672194668902169597558658018298690147048956728148627356388754687275049636201523965918681882433811352645906314424449 (-52416646132357859263133/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104823769597826642365369991290833947770656584443423632946808798417157531933225947124732395390675843311511994709300127249780581514309482648646724550306076085091789554447694839618019607703143555218399534420246998913383989219502831217240151666696322 (-209610981862699113062223/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2021724837886905217457006394859936723557695723165096718816511891380933797098077596133301222781833713017299669381290632870467291319930424678344631896034663417010581004225453210355038420142513838057774383384926373802759990792749141573202114399219842 (-2618669664973552992223/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1143874590722466662818613427803207091959426562621463392661707808133161592728292746182801508179314502819810686484097555977288814211691946873370023187519986263876206643939193796213958091920289968643707518508408206401585365384230835123117969834709122 (-20572815306221179041623/5425000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2724792543751137227787445007352177480127044935611957816280158112170496657617699108088917102713972109135963129159855612618912939378424285999439627617477035817859253583798955452667040504791700485295534927038837974858598466860282894609560267181404450 (-25775168955838749699937/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2072520443443083777599880391003019237761220793774055086138646100754087851655497330459131196636034578383356873672900168626515852130234802830641859560632233300310104334376105367580871950237656036686024298451857401786846863239683632765417356369588354 (-4148729162656176133851/1085000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2567480851438361584618998712447568166010372972499131732419931440025632494032481361646340424385307345280814133072393150952369959057656399752159202872868323534765764622731857333919537118320860225566509958633224541537754840750699885458721647209787522 (-103086921902181655671901/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2258253427257960977407394062826646198304978553427571359608056610875071196139925435139862808880926484640611964044138479375949577709870452649380549958239554202925790111633869624703055490972161314374549664639254881748588088454234845363045408108654882 (-206858198154128408212371/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3158886690876735447417629391716247876436861016445036021496152519919157607076713214811196926669340269763677045311063633588691512034282169300578090218940216067496876579748542747489736003148738734432056593035348670086082270900067326717111033691553922 (-197377887502896749965511/54250000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤582) (j : Fin n) :
    Fin 582 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem supportThrough582 : ∀ j : Fin 6,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP101D32N64 (101/69:ℚ) := by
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
  by_cases h576 : j.val<576
  · let offset : Fin 64 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h582 : j.val<582
  · let offset : Fin 6 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough582 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357262386337940797507726607160710992939448847925114312866585511235580655247869033273543024224322220173545687102160699520593709569521878796621049194465897543332638006371811145500696863671074107826283735748581967603728714990121378011601127954792704 (-6555408382343858045247/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356082460346497191664021599499434719241326461285667112328400887913012836265744430680493444396582705563436341246083425991509380725003256974830148536172892033578628310191837308729030645547185549807273339168516557678882580021135350924219364741038336 (-13106208879938763612417/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357887252221709232465765660491864128695467011430850822956784270483338271798299922977477835424924004527619116469494315788774663783776565785840341428289885911067117528761445817680670999765132292551575028097115918784623188310860067678398276539072768 (-104906054723642564496813/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346732393389579650951950584351305434019199044531264014450163830255648265878021575434287400935806507411675711351122455911276105373254075929915959932818826183518001413196749535670904191457569362608598829370180555739216316982770751463899707658813696 (-104557558520401535543073/27125000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3345556348390912449233818129110476596905716495408805262228637465802047881283691730899831097719524144832051722844573034558315098810162085472047394553864212151120476175500793997028239162598930915676729462510723468082503745675970911883605307679916288 (-104520816508932809372109/27125000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 582 42 7 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357801349442023461104731446236762166622854254346355015572460476216485294220238260802171794652115217771565689096290449146292423486497077488257137437229015689781561899576858963147036889043602320420415313990010482418402110459992257452393834125541638 (-104903371423454181247077/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356911794641587087662552829253734384471273738357431288564943157412189371735390355876140441742861317566712527828390964067600714772143579263610143766291828462724376517248948756501007690939623881308935761581816077741669031910240052077715065816826118 (-104875579637533229772249/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344764756099390214724241958990152065515486747504887011759497494969225637466604045902107841139655492552214689599075360448863559937947935826137069207853398829896737290729232694985156416069069302106346092179190938114672908299406443584919103703961862 (-13062010988500995851451/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3343964959024483852180000125542056799626064714213982949931579658546716446025032722118377537685626188689910910662675513726840410571841773369995571795361759318472578596768683585550263484498311466789037558963860531709173574365288583259199663921266950 (-104471099266275835420203/27125000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 582 42 7 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3351160189395394609223754344562489479546480055292331867569549846948364537201407797581505255312413721253118114291763043696127197808911054461981379108847215044709821386439127078982324462885605803957003763380707518961239216920357967280055946630742277 (-6543493225651903391571/1695312500000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 582 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3349764568765206555892395942662493901472264124501194166254258407291935279000061057296625395346791858833103684571629161306439483879485429004983945791324679871666525947779448572449684085961477318497479327953319697646262395989775532895785342535549189 (-10465228803938248190889/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337596119645416879166859742208455778647260045484489042542327135528885667815077536662491006742881460279520984216427072092045516993481437548767734681095615637513676151741142361782954252533860426145314311581132179376501251305094820824193012961984773 (-6517007902592519375583/1695312500000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 582 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357244492096083797437131425539344098283393727237620986768867508152087461612597940203962625032173173797795233902116027972699442293435848461295594586999322430257299197274995391533863383654195347800620183157005378455184928141060398811471913961644160 (-104885975775239895655491/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356554274461486322019099529953543076015757227465857941928663277954965061738454483010615457018637088862584737991152041102685300263518039519366057887357236717444243367543933008539985235420056365072349698858645989722187793221743807676713535134843144 (-104864410599408699580371/27125000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 582 42 7 :=
  .split 0 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3332633449903745736835275785277045318527360573014286701135494291740016120665443619261464351362492680313856424879968021451331173553664076346996551353516303350651820398521216131866075356944933269718912164267058564438006653169382631531793169939976457 (-5205854141008605180423/1356250000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 582 42 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3347115048858460840790418422157641009416295636557984373561957426388744638726943917764476980996820873570411595656768913227074424836474322117082279303369571624702506502405569063662475214748267909653217604678134778838883399566133215697121264030531849 (-26142378728100181858371/6781250000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 582 42 7 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 582 42 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344932211821221855395790502592741919346457394086914771858851637464154111461470304857196249416605247835401079009995468174819324198970998988043011665662409868275109382938021186743376557633362856626909570280917705579214241619841992231829745047568514 (-104501318531585909611449/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345369670033722872349077531197323171442279117508655688406134135758406722812187808590034752283818159818969576587635767290429699226786330712948146544729885067713422814153682448938799160027234498265063765275805392754072640423279117159383024771158146 (-104514985664433108531069/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3331405284995389458561963578622173556801670454647447428124888921901288591012377844316136829113180359341391076057341379174946382846271124563732456534148007286317904889555753014814425314332358846444319555738025186177930967712770163238189915359015041 (-20815743254615738812557/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309700246843081279544668265042854794725467879915884945004521503608073675430564151298989991155358134416022924538857401565871749387831130318576350623116613054952174179035435123795524790242070389013457676253150722247636405773534987997668715698405643 (-103400611048075410771081/27125000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 582 42 7 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3357756392438464083699933357492067710142550725156336964632951826929804131486144715378085391742841594757857668345922606483812741210319838097108690650542526054149363947163525184404326429957390608195621188877148822022283670590345247237694814427627788 (-20980393610681160749379/5425000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3355527452332685572953020133896164011675652718768728839568122649276857005605521875613349979712104077063100594071158157487779746963668430207858009424572569648063618766155889910085810092404502229168199195775755707732545140154803304396385147775435020 (-1638005220868366024719/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339498431231709764079257693463113273407331363934447597995579497599425410835571937425254154306871462361578378747233547065382358862451017312667534580670840218204207557727890864660933652320583866131231409749719031904047676967094624559030932640973068 (-20866312255094707611321/5425000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 582 42 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3331170289580493399606342401102020201174654093486198476338157804531592750308084488382827231866623760472757506494679056237119664304049436461409881285289800530851412542429878743666267821089853903093893605839181210857269768932082811411798797886767377 (-104071374043264327293183/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3347431388840051733702112576421034559490171891833724562213812062275570491060726288299235578329808492840479333864113785944590031087740144692226818765936241638280590278778531234781260171601632729632082810879087603415283327393861789632557732148117779 (-104579394854842914353181/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3102884746535840556993361603733647746407295118630167796722830583753217727821057274593604917390581549210400146660149374453218607216324349336635776571567052772721968052321299771521682444509275353926683347980159549039532253082877445366738621929279764 (-208144835557801755605621/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2481097167258236270952956014927997471799394566316290305859118531813595181634646114833019048985701723080319597595605582340580762246248221928411527250367177543331835528004459807161778164072347412660159796076969955045480288954061698181670995489296659 (-209381567438539160123521/54250000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 582 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3356942087222779759599806291047860858557296407813314061876204346356702734589026166980076476553797331429363759089206206318317710370294054460133662146980831089592974930757120731368195075187970283187520925024956150168232748036690028641496703116329230 (-52438264707632120523627/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356924896248070257177085750414933923295199902150104520992175236675048916534898569001377449244246544355672747635978315991668985305557667408802227122714401889226931147784495987850100261411962560459736073701564225989890719743189695965909736595763474 (-104875988839524708098737/27125000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 582 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3344031274511773026088341828795543845861814615219363963859877569607055029970965011170370681260267404504498291153888302438839161196363107440029897965987956314852180169098613957437380069485467497736997583821105059865840050277109282469495210776224015 (-32647865898813792111/8476562500000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313528911333329013164880921681205619397463206598587180437087141721872884083300142249083069219575856425936133265007000532517788382022462270572106943195587943203705283444010719462134893260959097166132207228256698458570672502913912336268900167643417 (-103796288725487355994677/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1732663078214347211583486410655502900148435730935161695123897896041940992609040014477444463198167301143918884418567495055834497753687157112919970977789690809674580391976390192754588947483067666867516533522670562468865155588943105064650020387868802 (-417024808685334245733341/108500000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3335603216831789891468383830146554110720830682084851231334811191835945135275883294867070728620426788718833704326209595900411881016216893006807820371028073647663056819933148517408479608635440890254967716334714259084126902355342905695760065126285596 (-13026232905549686793/3390625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741222375032165166040281592238463504619744239492084763084514734073958371430186202510914001439484430020100935623335748038024212271403037532542165314707683413691966757670998054853458570219513614882397183860700249355279828521701601308025422273224989 (-419471127025648454167267/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285456544523973807119054822094306997689943516332355243923579220192374885477683816378339010161161661596004785909885264702715705302293661907494753524353853070096508788247040692441254861105714059963027742952818915032813301232869006359966045788897552 (-41960251980432906562881/10850000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 582 42 7 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 582 42 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3332330550138746111683737680829916115127265464845484317403324670735436073780275907333485285418977602752217708943980030870211430509900620791516723116045057959350468622663243238333372434803141479097350989689117073120034095971541222285564367060652163 (-10410762222537979355089/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2837662571042054104266012899745407971534041258737950370848950989243020145780369481404693076069355766698109179643203344019763973686623999056645171683440634699810063464623363012862095234185082366869602577575542426786501848319165051057917963667275905 (-13510814989171029951053/3500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2194536720452880651904060955506031351690698267472429520013857824498976530236631857633910479904916668233513333143431971781447989025260725541972966558847768780939841732668748784803146943306134355829604073340022571756910220149682369091765000008065305 (-209417387346077259319111/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1146236344131343838425728663729273289273004082232889372867192272035090080647518442278727508648505493362151507331056662645440391752840627790338575673003668126102578871885046269456368509077496242367059248278711459979109869094883903588038207121182850 (-41804736899503599040321/10850000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 582 42 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3150930317077083766541192970374536910667256495492414344868986337921550382690201712154133947061638945410784155668287392135584789023443603136014588985417114467363505392108546638679010181199333182158809317833179916421229285615294409388796754767077660 (-103947168145656731266381/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2348172643762600904679928474383054463487564141683536054501110615546282110810585748231043845317148509940378682294699298423925433753961865401369057018167439823469537899687749401541799090719215742312771200559688248696781449571856168192046990332793116 (-104608590973777853170711/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2285486587985234137122784621992631663355401756197321830514718365580607231203291518698255522285150283865050643616316566433644220595137805077973568676199232580423190895152823357935343354003315598078784407093929128609998704745014677112197258444095773 (-6691018656754822721259/1750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1174789771716327761370841960720444291178641552866445670390948220473329660091241603237618573689687897414843516960336946952854441384845275293526650224911411687474534246301078932121982382668037096664651544179294799985233332023576565497373717817708829 (-415028116009688325727241/108500000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 582 42 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2543688933144012662770632161468959070433030126433180466846780588094298031142613869794507611784049017714513577391833800608567275468934050090003108186618491095394243091880623242380523932414718203800788410547668306715627366825604983480328334532657436 (-6542585986172499500599/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1971181991752823024905072722909076404689957516955394585720225581516637073828342237294386336574339021720198998234262758105269813789053893671355972866995775754225812053170449523698023883105656119963248292863088992353167862198409373883527572497326209 (-104733450425455241633637/27125000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 582 42 7 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 582 42 7 :=
  .split 0 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree23 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 582 42 7 :=
  .split 0 false packedTree22 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 2936188136471962619957813609617515318288102626000118369479193438275567788902281780757067041005005921410419809876598642698626431144554642485335320449151784243002500072726556572236342918626159494366909880992035611526614566329819917319779492148101388 (-83514094195631680235007/21700000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 582 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3341558274658978941298600666597014408083102781059687828673342669849834678726055311052280112903128286917005635120161905572012087494911325080427059740876100866445084048071333997621321981537507313016524101248847614745158356833138179026447290308464908 (-208791824269610888355251/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290255405114205818687808254922043882186362402161694253820183499984434591530614803987868538173786035600482322682392903795803680859350982486777822736828794154538061718621239761001012207169935767768648092173885768943834026076217121890657824475275537 (-207675980991584041351589/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3149719733847407682695311525381570651603715102217110876282881216826897018839698027171988349222735400769742369713193148341989406545937837533920247796623917837578278035039868497637190655800633426033429383174622565894641984536456898214593815872708737 (-207860602762020823891711/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3034453310728881688220004958904876150871441953856020843257235390016612943521582382451941212347949551784911719680228878259835588736376273792168125633533348607723305785488270530725859753348564203274180937602496261724224531581691576575221069705400595 (-209370737934348060539271/54250000000000000000000:ℚ) true))))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3195017952207648028310820626070358688401597905240353083406211850680829640147029426889602608079162533689947385603281269313052244183772067241274009719735940114997933782060621620939000153397772359517399703138721225038907661923180534131053579000611090 (-416628536267583937265743/108500000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 582 42 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3308288529209301386321324155581920626741072611714429648845467890057779592082945571905506676892396710154163010404846868270778479915769377988710229845962855355316641885500588069527316394188958244457506800738346515582040276802717250031045948159123735 (-103356506905935377169673/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3140416837883217087988095589975487023786246265996012883722102301005493648488764749731408215306552867510346289343176187363963884001109929236126727833635472268930906073850201375893502922458184178042309351834608813395935717662791549503841175683690767 (-104611970583100914583253/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354859713199867861555390294566049968624291409184337072629936017118036465255992619024878365138383955610724811480883988286549921896512888369090670604262907693013932675060286405770452660235823732856627492357534942800579298489777379730874123654029584 (-52405735556106144189227/13562500000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2870361263568190041610511879359181282155304761518688275320793181356407464961082482018737906605281014903356793309137680728443465635490009610734531486791455759635074837266018022903059085417728457446518522750778240011596297649996220373679915881406595 (-208703028416601215395163/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631011400824879489106583720086794926277747413801555120101672996815742311092406967548836300401527623923086473866015571325013796882510868524422488224424055941183067792135253032616858889092216310326809748749758937142743747074283421754383549523329295 (-52367941534668336225883/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2589415623525427621535999924595364762833405914013851248171929304958009099428756972374733210065189131709328476282470325731507334870906135877511056995944780801012640203259777605222384698652823978979512329716723461292592027568413840176454256346640514 (-104738976947223490621249/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2946364203716753258100058614576530222343975375902276478213341116017207036873564003849615104544715315218888395569694738322107364915508092809046033990448879601583535240452264090735647622335570789264785499419419469415281676059415947458754642273202306 (-52438526316632609560723/13562500000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2847959626283097147263490314323712595573060840320282044799570253872367780343110923365343260607028276467719982446710988115585364105923044042516452993932786546547325508489733126518676737723617067463233550912240759970981867866038854359681408612417808 (-418846620445497457693047/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393891155407562958896183766250264118048116332258882102816717661470514428940968265220400513501051218258796484550865809900953082114638220070645901686113614519372840807470427267388117147879257704007039066984428179156369885706248556755058524436074768 (-209685753101727592464897/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2372374697038433909466104953413626411857172850839806099532711691533832446872706714951651961074956271829413138068265583265172932223168597148732423840297504032894420375590719223850745855071082931372283435840737874705336989293652141945974412007239808 (-52163953493100738994209/13562500000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 582 42 7 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 582 42 7 :=
  .split 0 false packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 582 42 7 :=
  .split 2 true packedTree34 packedTree45

private theorem packedTree46OK : packedTree46.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 582 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2841564739972651281181598141296711399878583463000478461645081954270518774259765119578468687486563010445722963804583638791494530814847168204044617846091605868195128646202420668344826818874993206120695056769605318959966284837336809089389989154078988 (-416507902875236897843851/108500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326582122618181727355430773954636715194582018358102049563718205768595036176055791819570548425346694414318525159981815761935292887867753842244338982795225552097126829808279978465298333138732759516424715960771527343287084332237691983358894486475020 (-207856058979854903091219/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3327291302418822554856704199811949415719369840209516876474856457102918025647162302297504677053040362259518802487319248866729841643220345373109654279676105159314419576909873566871566179527774914330774141703941536855475445006422188377157126668517505 (-83160151460195145842549/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2975905018376430852785793043920376129426709005115625357423927388432234341274877862714759327086749312724574887435890767722609126581893948855964937322855599980737026480515021403126412283739605684276945537826782905732417778430721445695350390432497939 (-104894406565375088660637/27125000000000000000000:ℚ) true))))

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 2592775182781550027704293432878975308857696767848591822337211578852968642910895793437086781124959482015868720983162731768583228896434427188230195114329954990747568874163604846052502962336057136913570955833342047841670580585091125051485805145985154 (-209386226886828020526711/54250000000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 3115844527477839132062619972916098889539903914804144265634254500801667653770108137256550814348463885102092848520033312177199862346588201954669965852135348335216341820474726574075875429804585271139352676725243991554506183859345818073014507071160448 (-103777900205386191933151/27125000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 582 42 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2574931367783712301798301121049681545680985586994785945228544256856974386736062083950133260214602892798820047161858624789655399803195976214682078283842700541818581263603692746282155457918600359956991423104231767237713628995507914787829322968592512 (-104720524581871282454379/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2402051997618535127707899475272844162549865208416021174292760527347458177997462127278251293155783915041487596363221146372268177085358028548119670095076437636445993898015489937632432120410042276737751870647127590730688062093900989773003731446808705 (-104789957860258133533487/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2196397409042831053244427672382236004185498967716996097872993752374320387450118052444670565197220648528636297070851573300761738274245172547920804676404844833553241273625967618042771943079821558525358291871554517365598237410247942397875109690716290 (-51577889069449523035841/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2698461049647391077388516937132742860277239446288392774101602404972991325039010744370881972998980465026636438272245652867624115871372540801225412268715341260954051461177585158244865892690271288934551554859565820461752357061632590835909715311014160 (-209015402576332877807057/54250000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 582 42 7 :=
  .split 0 false packedTree47 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 582 42 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3349303355751288456057652153216798417019197451556560846313905128807773516970833691110023315524944169390261701198800140340439765378075798668671786219706754515796912730468965923632322425322806471997417867303492178986214166356418084445316480241975564 (-26159469996073126572507/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695406473910779233821694883667795752143713184516378226437192139013777948527062140734440522821236157642621789818596283602906230962268912522342212154967659797914656993270628273656742404197589003001309107453848703583231617756702636791975467200942210 (-103780362673252445464399/27125000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 582 42 7 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 582 42 7 :=
  .split 1 true packedTree46 packedTree55

private theorem packedTree56OK : packedTree56.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 582 42 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3312494743969879772391221505241956564074464879549174157627500152300252749393917371663391552385088954394889338831359934580787711707105305538699741297898172623230561368047036657964037702676842723349688656561503649965745459373350468038706276048928898 (-12935989663855286714079/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2851763988986368492279780655081169402864204064615517910263645058611006442116701410780298117058967496039021948883036957720335028005586767333172615906553865975256496870611033530114174097864942998595186004935007148362207206373313587076324809069424930 (-104817241548825080349427/27125000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 582 42 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3315617718948291661093001638203006400121389176843172048355648108099280368364155455402019850917203598901284967819477050650766660724187906991974829032844549023383981470396913643811535927427715330031956446882102612988615131508173509964929188666769538 (-103585483659698179378773/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2965372056077893245961558278834846686498368381641702601098249647866305222574062431962743822773927828503610020104408363822543566732917053291011209826059162622044077686126916269124092617205117001363120270729893250937532219999782327804646997477503106 (-419513520951306127241261/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2096595674210035549411489575241956017780150749886945184593242700667783104884702328607420017996372622242979444314025834755584228020547019440715025208471188594620161418890906906915492172531044423640482221538132512901948764172008450863724613201911938 (-411939094716198213725839/108500000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 2166763372415749507135020969808753874753869178566165731474887118403625470044440487570135936327870690367951299856829873016999174225873179026525058387631824663841732828276758118747863120882321775363343012621036789625152298424902550489205463150026882 (-104493785653358075662957/27125000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 582 42 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2212409734060793720232753844867195953890224438812056028013179927604970528828039716741250492836498330159639463006514438856562597948314942872691813879442889169784635796520368168245864003239228671182141641891783423934328781500340901066474104797765928 (-10477373419504594092633/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1532589357249649884031212246582714064191939146417790769276327814285131725230497960788379020213425556186118292855337611929930130948125672194668902169597558658018298690147048956728148627356388754687275049636201523965918681882433811352645906314424449 (-52416646132357859263133/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2104823769597826642365369991290833947770656584443423632946808798417157531933225947124732395390675843311511994709300127249780581514309482648646724550306076085091789554447694839618019607703143555218399534420246998913383989219502831217240151666696322 (-209610981862699113062223/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2021724837886905217457006394859936723557695723165096718816511891380933797098077596133301222781833713017299669381290632870467291319930424678344631896034663417010581004225453210355038420142513838057774383384926373802759990792749141573202114399219842 (-2618669664973552992223/678125000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 582 42 7 :=
  .leaf (decodeClippedLeaf 16 1143874590722466662818613427803207091959426562621463392661707808133161592728292746182801508179314502819810686484097555977288814211691946873370023187519986263876206643939193796213958091920289968643707518508408206401585365384230835123117969834709122 (-20572815306221179041623/5425000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 582 42 7 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 582 42 7 :=
  .split 0 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 582 42 7 :=
  .split 2 false packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 582 42 7 :=
  .split 1 false packedTree57 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 582 42 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2724792543751137227787445007352177480127044935611957816280158112170496657617699108088917102713972109135963129159855612618912939378424285999439627617477035817859253583798955452667040504791700485295534927038837974858598466860282894609560267181404450 (-25775168955838749699937/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2072520443443083777599880391003019237761220793774055086138646100754087851655497330459131196636034578383356873672900168626515852130234802830641859560632233300310104334376105367580871950237656036686024298451857401786846863239683632765417356369588354 (-4148729162656176133851/1085000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 582 42 7 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 582 42 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2567480851438361584618998712447568166010372972499131732419931440025632494032481361646340424385307345280814133072393150952369959057656399752159202872868323534765764622731857333919537118320860225566509958633224541537754840750699885458721647209787522 (-103086921902181655671901/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2258253427257960977407394062826646198304978553427571359608056610875071196139925435139862808880926484640611964044138479375949577709870452649380549958239554202925790111633869624703055490972161314374549664639254881748588088454234845363045408108654882 (-206858198154128408212371/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3158886690876735447417629391716247876436861016445036021496152519919157607076713214811196926669340269763677045311063633588691512034282169300578090218940216067496876579748542747489736003148738734432056593035348670086082270900067326717111033691553922 (-197377887502896749965511/54250000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 582 42 7 :=
  .split 1 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 582 42 7 :=
  .split 0 true packedTree56 packedTree69

private theorem packedTree70OK : packedTree70.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  exact packedTree70OK

private theorem numeric310Clipped331B2S8Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (101/32:ℚ) (101/69:ℚ) supportGrid310SharedP101D32N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP101D32N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S8Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ))
    (hk : (74512619/65100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(63/20:ℚ), (101/32:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient23 (74512619/65100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (107241/500000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S8Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-738651/10000000:ℚ),(-1704649/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-738651/10000000:ℚ),(-1704649/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1704649/2000000:ℚ) (738651/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell23Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-806923/5000000:ℚ),(-3762193/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-806923/5000000:ℚ),(-3762193/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (3762193/5000000:ℚ) (806923/5000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell23Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3256023/10000000:ℚ),(-3061461/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-3256023/10000000:ℚ),(-3061461/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (3061461/5000000:ℚ) (3256023/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell23Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩

private theorem physical310Clipped331B2S8Grouped4Support16Ordered (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ))
    (hk : (74512619/65100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((256391473/108500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S8Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(101/32 : ℝ))
    (hk : (74512619/65100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S8Grouped4Support16Ordered

#print axioms solution
