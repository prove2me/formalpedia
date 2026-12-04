-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:31:17.038402+00:00
-- url     : https://prove2.me/submissions/645c8c8f-9a4a-4d8f-935d-7b89d3eea4d1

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

private theorem receiver310Coefficient24 (K : ℝ) (hk : (359019739/313100000 : ℝ)≤K) :
    (0:ℝ)≤(8671/40000 : ℝ) ∧ (8671/40000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (8671/40000 : ℝ)≤(2*(359019739/313100000 : ℝ)-2)/(2*(359019739/313100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell24Anchor0 (p : ℝ) (hp : (⟨(101/32:ℚ), (253/80:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (8671/40000 : ℝ) (3/4 : ℝ) (8513063/10000000 : ℝ) (186079/2500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (8671/40000 : ℝ)
  have h2 : (⟨(8671/40000:ℚ), (8671/40000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8671/40000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(69/32:ℚ), (173/80:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(80/173:ℚ), (32/69:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(253/173:ℚ), (101/69:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(2684046196459/5000000000000:ℚ), (5377752974899/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5368092392918,5377752974899)) (right:=powerIntervalFromScaled (3/4:ℚ) (5368092392918,5377752974899)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(581834114237/5000000000000:ℚ), (582881200567/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(5581834114237/5000000000000:ℚ), (5582881200567/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(11746653767083/10000000000000:ℚ), (11751613160851/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5581834114237/5000000000000:ℚ) (11746653767083,11748387081952)) (right:=powerIntervalFromScaled (5582881200567/5000000000000:ℚ) (11749876415933,11751613160851)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1701894006061/2000000000000:ℚ), (340522507883/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(125814665459/312500000000:ℚ), (161332589247/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4026069294688,4033314731175)) (right:=powerIntervalFromScaled (3/4:ℚ) (4026069294688,4033314731175)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(174550234271/2000000000000:ℚ), (874321800851/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(148532998731/2000000000000:ℚ), (744315630807/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(340522507883/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(744315630807/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell24Anchor1 (p : ℝ) (hp : (⟨(101/32:ℚ), (253/80:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (8671/40000 : ℝ) (1 : ℝ) (7505613/10000000 : ℝ) (162703/1000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (8671/40000 : ℝ)
  have h2 : (⟨(8671/40000:ℚ), (8671/40000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8671/40000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(69/32:ℚ), (173/80:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(80/173:ℚ), (32/69:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(253/173:ℚ), (101/69:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2167749999999/10000000000000:ℚ), (2167750000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12167749999999/10000000000000:ℚ), (12167750000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13323363438643/10000000000000:ℚ), (832929234757/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12167749999999/10000000000000:ℚ) (13323363438643,13326867756109)) (right:=powerIntervalFromScaled (12167750000001/10000000000000:ℚ) (13323363438646,13326867756112)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(1500727730327/2000000000000:ℚ), (7505612262289/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2167749999999/10000000000000:ℚ), (2167750000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1626601268707/10000000000000:ℚ), (1627029098159/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7505612262289/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1627029098159/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell24Anchor2 (p : ℝ) (hp : (⟨(101/32:ℚ), (253/80:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (8671/40000 : ℝ) (4/3 : ℝ) (6093901/10000000 : ℝ) (328113/1000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (8671/40000 : ℝ)
  have h2 : (⟨(8671/40000:ℚ), (8671/40000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8671/40000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(69/32:ℚ), (173/80:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(80/173:ℚ), (32/69:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(253/173:ℚ), (101/69:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18595127085007/10000000000000:ℚ), (2328573930003/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18595127085007,18628591440024)) (right:=powerIntervalFromScaled (4/3:ℚ) (18595127085007,18628591440024)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1007739668463/2500000000000:ℚ), (1009553227353/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(3507739668463/2500000000000:ℚ), (3509553227353/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(16409850144129/10000000000000:ℚ), (16429727193263/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3507739668463/2500000000000:ℚ) (16409850144129,16417301219945)) (right:=powerIntervalFromScaled (3509553227353/2500000000000:ℚ) (16422259100276,16429727193263)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1521632082257/2500000000000:ℚ), (3046950432871/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24793502780009/10000000000000:ℚ), (776191310001/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24793502780009,24838121920032)) (right:=powerIntervalFromScaled (4/3:ℚ) (24793502780009,24838121920032)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(335913222821/625000000000:ℚ), (1076856775843/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(408909069359/1250000000000:ℚ), (656225843859/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(3046950432871/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(656225843859/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP253D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114458259936, 10114458259939), (10229327559133, 10229327559136), (10344606194813, 10344606194816),
  (10460292484219, 10460292484222), (10576384764231, 10576384764234), (10692881390989, 10692881390992), (10809780739530, 10809780739533),
  (10927081203429, 10927081203432), (11044781194456, 11044781194459), (11162879142236, 11162879142239), (11281373493919, 11281373493922),
  (11400262713863, 11400262713866), (11519545283320, 11519545283323), (11639219700130, 11639219700133), (11759284478427, 11759284478430),
  (11879738148344, 11879738148347), (12000579255740, 12000579255743), (12121806361913, 12121806361916), (12243418043341, 12243418043344),
  (12365412891412, 12365412891415), (12487789512175, 12487789512178), (12610546526083, 12610546526086), (12733682567754, 12733682567757),
  (12857196285730, 12857196285733), (12981086342245, 12981086342248), (13105351412999, 13105351413002), (13229990186931, 13229990186934),
  (13355001366009, 13355001366012), (13480383665011, 13480383665014), (13606135811323, 13606135811326), (13732256544731, 13732256544734),
  (13858744617229, 13858744617232), (13985598792819, 13985598792822), (14112817847325, 14112817847328), (14240400568207, 14240400568210),
  (14368345754380, 14368345754383), (14496652216033, 14496652216036), (14625318774463, 14625318774466), (14754344261894, 14754344261897),
  (14883727521323, 14883727521326), (15013467406346, 15013467406349), (15143562781007, 15143562781010), (15274012519636, 15274012519639),
  (15404815506700, 15404815506703), (15535970636652, 15535970636655), (15667476813782, 15667476813785), (15799332952077, 15799332952080),
  (15931537975079, 15931537975082), (16064090815746, 16064090815749), (16196990416318, 16196990416321), (16330235728182, 16330235728185),
  (16463825711748, 16463825711751), (16597759336314, 16597759336317), (16732035579948, 16732035579951), (16866653429360, 16866653429363),
  (17001611879787, 17001611879790), (17136909934870, 17136909934873), (17272546606545, 17272546606548), (17408520914923, 17408520914926),
  (17544831888184, 17544831888187), (17681478562465, 17681478562468), (17818459981754, 17818459981757), (17955775197787, 17955775197790),
  (18093423269939, 18093423269942), (18231403265132, 18231403265135), (18369714257726, 18369714257729), (18508355329428, 18508355329431),
  (18647325569196, 18647325569199), (18786624073141, 18786624073144), (18926249944437, 18926249944440), (19066202293233, 19066202293236),
  (19206480236560, 19206480236563), (19347082898245, 19347082898248), (19488009408825, 19488009408828), (19629258905463, 19629258905466),
  (19770830531867, 19770830531870), (19912723438202, 19912723438205), (20054936781019, 20054936781022), (20197469723167, 20197469723170),
  (20340321433725, 20340321433728), (20483491087918, 20483491087921), (20626977867046, 20626977867049), (20770780958411, 20770780958414),
  (20914899555243, 20914899555246), (21059332856630, 21059332856633), (21204080067448, 21204080067451), (21349140398292, 21349140398295),
  (21494513065407, 21494513065410), (21640197290626, 21640197290629), (21786192301301, 21786192301304), (21932497330237, 21932497330240),
  (22079111615633, 22079111615636), (22226034401019, 22226034401022), (22373264935192, 22373264935195), (22520802472157, 22520802472160),
  (22668646271068, 22668646271071), (22816795596172, 22816795596175), (22965249716745, 22965249716748), (23114007907044, 23114007907047),
  (23263069446244, 23263069446247), (23412433618386, 23412433618389), (23562099712324, 23562099712327), (23712067021671, 23712067021674),
  (23862334844747, 23862334844750), (24012902484525, 24012902484528), (24163769248585, 24163769248588), (24314934449058, 24314934449061),
  (24466397402584, 24466397402587), (24618157430257, 24618157430260), (24770213857581, 24770213857584), (24922566014420, 24922566014423),
  (25075213234955, 25075213234958), (25228154857637, 25228154857640), (25381390225142, 25381390225145), (25534918684324, 25534918684327),
  (25688739586176, 25688739586179), (25842852285785, 25842852285788), (25997256142286, 25997256142289), (26151950518828, 26151950518831),
  (26306934782524, 26306934782527), (26462208304417, 26462208304420), (26617770459437, 26617770459440), (26773620626362, 26773620626365),
  (26929758187777, 26929758187780), (27086182530041, 27086182530044), (27242893043243, 27242893043246), (27399889121169, 27399889121172),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP253D80N128[i.val]!⟩

private theorem supportGridValid310SharedP253D80N128 : supportGrid310SharedP253D80N128.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def supportWords : Array ℕ := #[958201139187932843591624797970986829022001802593302154344159748553305637839017206635712033307453842037014785946887697865897974653286860270245704997327216511493877953774690183894104214438907669219132391144707940568426239413766812697771685118697152741601686108467173473951769222095265016979340272472145637800892884968319215904369970780915059944754409698896280323950096925756958259542776135225579974738633022590108100,
  949258462134304382564942087021244156749508871076689097692317907634807104175289546019725996172257921053001831773096219723166372521495937425533249536592059609137821161807509837636043769411915627688122719904975499667222309511741710411604287943375890672201242354515872815866875177306949133056031734718884362357444740724839800600517294547567302384675865928380015162952871369054902569251050868883289801969147914018812974,
  958251745342921255656780199926270773709542720773668636299620622500325637005319296954568196647782777668744118175392411289921705556229278090638972786960643447216342240192572162135172527013689362799592014596532923026736951817212193214164267320914550930227676330175766642999294431130342995252133826068219583700457449919187412460762090540840586409080149470099571216211561658319630620795730986044301909368713230477249470,
  863301134996249151255120692071678928347304214022997545576874720850071381428501942091479996053153554189354291853015276865667465502949285308969344751024795161108491243474101592758787960270794629298079893068057535796630127881774504060638674941682518994833347793789890711048509302157694772695684260786940511469574148804613919832444325093431901769089892703422056613674119519553130220472893961893269273410930061352832246,
  835890890503288362605523513333876573343919751636802074361979434176298215087535622550177264391195365855488293692662588204488802346533913949028200739844556095270181872055793845363463594390026440865100131570270089898364874365861531103483594890649723139424519249098883036182009654972947887211636830794975903582762286444760377069690017108840446320970877329841444301022005757458971257142603130886036713561281066653982192,
  448954211237462444313775948658178609354708540515664657199758394801998231682387787061895671513129342719523760402896260909421876618536747691675877388389679738216908321377848494948783032439659401459071417210461969660846161355295570865209223817455266610789571075357248332017736644416039523305052431133769528230449192458951532696150768133800975292119262523901489682295107552219232610588184989122624611506594472654034152,
  970494538309661750962703544446082398584006663727969062738420223347625928414174767819722610796208566135625911984285779532561784594082844975075229057460654928299590528629470656530111654338536601366592160305806024841736269300180230591371708960388776670514727537303912677801705188330077393570314639872152649910209056194459377177365966601284612152463822394132712676452475759631689460485027690127779583343859859122170095,
  977312308496956606706808151401376027813711712934285394335535496119726682379853297303038705847314033117110279925881824758746538178348374177676806783648046216669857150199963038847645392981404282058806235708124907515447428729542907865176300265654231700507425421822573348167875988485766913494094437148580518652770920849707931588340382546263612421362799770338668734802411935712642978072996175058988148147221556572126040,
  466044415731687832803345638558297683937646701863441583439521727119644592373221968956575767370067786834915756973925134507056198276694165688414330463307631276955063376448859440057301679296517551609976045617611414718739098198098196795310223379963105847136526609575350853070272877363073394737291926773061438169128233351958381465306763136849936907364601752982517875674378537806292361956798733586211160886866728387792402,
  1073302076381712665782923398066718040160801743441649667943928508232299676305423609281823134727278860435410923207654939609267063889706476657351699266662208703952073562262080645220114866774994206570299062382523566379065319381751201119882086876226294306498376503188045558132721203203169631430999155137565603426448592388981567066740621585841405552228794239930739307386689673533748734262188747602149169565987765476637565,
  527309265214301656312592550619212682299395015732879647487004762281304671065048753799799292144853533612281320198979280287535512614193199375325729732132453942687914743537049753031198722776639957319656755179749638876751073646812523800455879080253699829130959755266559005029336640306458809989983823273134772729729989052044427152424843851550874320881862726458530284161352595899445288156452401087992465829645761012597054,
  994897738888495696464269001975700638514795714097486160515441485746557596401692806978608291275348780855365149865427622470053514901964746736054910869238663405562437821385614886682968237980330977541232764366634792132585806018077589135109031884606224744669307097009232333577372498425478106887392278418232930681599673719577147975596865760154244014460393735718377454189955042748563856218477503657048072497910454123901261,
  576996828234120427061754682300627757660906542870574383332214468771646755753373668840049162318566904070163289713157906640704633612343954933839147537479526502894614121926199627137984823865482316563640979614217002101448058191013652436747226690945835700341565995245623373226316600439741175921929943301434031062707936545660770215911243802317042578699445301875290164446137275565493812079144238271838923917959968016742420,
  718334502650157331343703737988717981580283466638885196952546794425020900098166533232729341685158921574442720755487756324849522061371994168598544747496995160022848576043746645411243956710240976004182168765138040924892699101963932252583477318583480580473463979323766275467663773382983585346511469629259348376783686295751642967878440704191691096884741810750697360586973302663821308162351476154689693600207149165313434,
  578590378324398358413694756192051817228191617826565148814976439282701046295071856297189464755873509061115634980816343382808547431641409576200822643085943130402025385925586713026291393934063758687365199112274125678357900469760337902392976965697988715425247428563900912840082028594841204391405575077361250790074783484311756860650441741108855243172296447429246593089390650446733027249649988279349264152003609993264732,
  1177913879168790723043728784773956498401775749692498338962153141038565152646881240798037234609481540963354502847673528394774157930550620232510628690800848073420022233250040392610607705440853311882221844005138687033737208503251999565617243102999395104708654900753863280747450626323704996919944346774265049483513209051247174935264941050477367641479338864398814779901733965219172495984112495116532606966603500685149031,
  1138963689761238184481040309088978284883719096877696832706572703322659373021843800139157924548672781335574809973255748901788879835441057767341279111397668942113924885041405144657366345877616053735641344949966379003176240400204814790066283470310324458048464278967059762422775827055498090082021379030848941236252999392786781472916734212796455678184851568656754735237379703073815844452054259357663683234804757044621445,
  628162929033033229826475682561486587919969077234161732315881062993001229951875871878471047902266465631984642599482277742737053912370220292119585580480016087747636616107836638447164532128377930449852233006028307529679062001603894470693461882213528952306148039920980738624323848381953816154985825111612452418870949486412684177125503962101804650679177012487812916084952619564213606129259781418152074250719248067654054,
  1062975868129408496917966821339359018665757044599367997549503723162366582873160021733698407968256099321871312916398027705893945041237062045375757615978955192811144444028753882284600256086786177203999611680654703318364337400786971418760365323443067330083073766176291463758170312331936796274113080408639652427052702579910172458036549934454923241599103083407687574264666012844314127012292725137356070236956730545330441,
  692368464577512999460645284893719924395839934719681215603072967114758777058924333344090048612242177944713409241988459382523810277185102649373074566295455640143244739896977595131243672243485099683436471018805392230565363454911660067500503497878720241259957681274154412665139322734120463096273746472124737905937523413242125649625327012263123770775925023161464889746508553249283404304709098908591510625844590718598971,
  661912839108594553739572913316818857659509237341836683598032446229257618843661004343442052712522931354029180088328793535857610642508610468427211664695333097766094550558808273557181625951009009547070779019261433913704312051770289066644097348500028965107511024339588427165514710905687546930214493146592034568501858484433558511026633135335443067763000330296188074383708823315467613207121965018516914047111847922545976,
  1022576889162477170789830746334564727007909730463919021580191555392833100199028192006278826056298443099579712132183669894130555364674478737180174099763741161623021394993376755648516069323100763700843428793422143282798345198114546453082778150461392121434991974226864628361014076813926297509825150425584402659114056057969331120774653863073963433960730846122881332473701410367352326583945448232523095169749069344015539,
  561538523244823982908200343955496930083877657460003881712332883901099658613373392132081194928098166486042747119161149879242876641190379843964363388184097692027181473857860826449891476367826139660332521824696180936666975803705626105275339847982116279311938918217942956899682571522590120244431393948596093539762482421503291024137369731946302722344187024608210518884786334870448906915774053243522886293187039727253576,
  1160563756809576715777748979331774217720699251320601866845780917272227162562332936824153675229210897200938623336014368872839483133308229073287336285118675761902775002805389311938713783253494873517505779852285341992837583777887677698505850140898439178531125688241981161113257556483732190760161147741914614013118905106374035334651465955213803767249558811359554704539056322157794592304352420787336451128358165398871535,
  630402698305032091290974347368149063167200875285650664627012333851635464256563339373915831566755116158349606107883926585692870436646406615893581391525356123129527116425521937081965543910422476367473334625577431046362339502234093367866160532617062529152671669305173182739022615140441991297061168577394714785952006148689408397353095957668088585937108067214078465602662883805709308052012614073014117105256707215352531,
  1206070620790347211423148317270567312384282526879900235457035684320398600862488695286642906334329439113788203223809946246326172604269206279858641476487400658933284264355702534971142534028792026760525748694514096582437364876286450292311404650981544873196284985410744809791052952778094991559225443895804198691257603483887544571576085052857728133447987950763147633378395069883452836228149876066407304668926002575405420,
  1187399123620447889684124123688583062381578895297972799427245999128807026589675690669433701270853594536653384389998386715746739242357994297775513678528773259533324004319452944547998853286646625724890252529441068532967802937024006396212169872861855887033994912837185812847602735704272253481464901036660683495209781700517620963664438781027710665598306421419362922537965612829180807701198468827548623951970830590283317,
  950288035555272397835758055427449053769120404442471027407238375329585299126532310424071879143213493398520440339779996235282465382365006268125846990031031989620252858155402515832250332885231947736131956828338560937795757358613688311124178343573644135532419606649077174122739712319269986564282931295857558333259334618810681103550052207413306902313537537283263185765132764541669790633107195970427311862973261355027276,
  614721190115736065545527762171665153688249717237403261277683985472109534269525679026296717834056235235674237162851032554808519130863617398152810127806408745987449292256618839533274738779583813095066140726729872042008345406273735890703710236311355976129627733779509354541202892519246983786298595177207801604005368959845110481276645238779460172843832255155814285801629437680540057630123515073539326276948713061724313,
  1065922845012875168425908617170082315901264390328075352100233522574955304470781810933396455892868841679967956340076402697015915250899409513460167139813100899796486033868379954398985130075857855807851973953944722640542125124149193308527981891403670209872326750807486391472707615353064717198670372748374014969604456367069078907147959822619786491205977295987796012020775437350152879310425576118164472903838145515982254,
  854889248732224042817211452438931845928174793090087317548251344265952241536814194140054723017030842282402225041106336947468724565423330649493884231699594698636730095750814286733960377836574770936316692174837201642926261109817403276073427996302400539255032106886854622741798208773177488980848771662578468446580746006408888814739913477632838662986268231714140624301971883275855607383071199744606713781111517688334421,
  830834576970648837372878695651394778237750081429571297714304371817670603704244580242415450812889186282135761924568420193693535218723154612586508652640377856872590768605001674879244309738006694467999854410110561074294184963900020946092167370479262157572370970212493415345379592498154101563293703806989051381124227710350487229324128663959388547976561752436025927582820487612809980364958139797453959888269139245804746,
  1044276239842962622073611235155578439793380560558542977801206283442500428394296133140718931569718952844480644102453809745827180417533045489315136947266421824267329947690099454967565126252217962511121984953364392191232593267118421348050340792286744740030489140622482250156373199573021405074846656752074487262671914802397905372773962234153577723701468702241267597592630788296556213520040637604074563312648335729285046,
  749248108238410042841779292386434790133888343617552239990808549081712272722546216876331897920991835615197776376862063374823570346521311050854177075799399368411409051234203196000315241283485325179803455485573700613695124628828581068291358331369744931068796516751824117214581800006509224682374330169021263294985877177269435703124037333845648300750075829662965968697403670758732926264435756005926817566746231430564661,
  1065888531714568664711263732732773753272088910848324283452750247211355723322937775299974522912104751304972688465388850292720246893183527204788657692886352504820838463150275912953572494005577054166904160240660144050868786091989423365036390310615796535321424082610207458571052982993134172245882575190221537201389567957791944583812248926028236165438328054056709408190272502706292901797732501096081051230978400615905913,
  539595794244515937159900235348832556408624547548445438839764239892351021229124972247022584225707339181577406192306586808791655479415858975379792748908273140142950155576044861747746012246413610389383092578057043741988927342626975837596373543129029656711632978004360292490820646479318991911404090457590711148846798621993058936267603288278324733700857438562180396446682822209458637178798862400974363285735710085260631,
  321063558750049103862082939318278547026152483233257838525520708066973409043423]

private def model : ClippedChartReplay 128 579 40 7 where
  core := ⟨⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N128 (by decide) (253/173:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2234660681/625000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4984622573543/5000000000000:ℚ),(35224174277/1250000000000:ℚ),(2232510177/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(886266733/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8797621897/312500000000:ℚ),(-1641009117/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(39755268909/40000000000:ℚ),(8797621897/312500000000:ℚ),(34926626879/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1947363693469/2000000000000:ℚ),(60575005659/500000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(171284261967/2500000000000:ℚ),(36928643603/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9741677101227/10000000000000:ℚ),(150222855677/1250000000000:ℚ),(36928643603/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150222855677/1250000000000:ℚ),(-221394255171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4747912511271/5000000000000:ℚ),(150222855677/1250000000000:ℚ),(17673795143/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(171284261967/2500000000000:ℚ),(319709365891/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114608094263/5000000000000:ℚ),(2113352335409/5000000000000:ℚ),(319709365891/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39693495639/2500000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(42170948939/50000000000:ℚ),(502716383943/1250000000000:ℚ),(108611283127/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1947363693469/2000000000000:ℚ),(60575005659/500000000000:ℚ),(319709365891/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8761048005761/10000000000000:ℚ),(790760259087/2500000000000:ℚ),(319709365891/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(924371136861/1250000000000:ℚ),(632618970557/1250000000000:ℚ),(108611283127/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1112055749881/1250000000000:ℚ),(372813797329/1250000000000:ℚ),(137288350731/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4747912511271/5000000000000:ℚ),(271934236549/1250000000000:ℚ),(1229936267/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114608094263/5000000000000:ℚ),(2113352335409/5000000000000:ℚ),(36928643603/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126762994761/5000000000000:ℚ),(2101197434911/5000000000000:ℚ),(4954748621/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8761048005761/10000000000000:ℚ),(790760259087/2500000000000:ℚ),(36928643603/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(895694069257/1250000000000:ℚ),(661296038161/1250000000000:ℚ),(31529428601/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895694069257/1250000000000:ℚ),(661296038161/1250000000000:ℚ),(137288350731/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(213149858927/250000000000:ℚ),(157072208817/500000000000:ℚ),(17673795143/156250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1806823503711/2500000000000:ℚ),(632618970557/1250000000000:ℚ),(192448823149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7995519010339/10000000000000:ℚ),(2101197434911/5000000000000:ℚ),(17673795143/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8777245650767/10000000000000:ℚ),(157072208817/500000000000:ℚ),(31529428601/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(179814382401/250000000000:ℚ),(657918195413/1250000000000:ℚ),(4954748621/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2171232038697/2500000000000:ℚ),(372813797329/1250000000000:ℚ),(243047272861/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1743575441571/2500000000000:ℚ),(657918195413/1250000000000:ℚ),(243047272861/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(286446740431/400000000000:ℚ),(502716383943/1250000000000:ℚ),(1490243843279/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5331138944913/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(286446740431/400000000000:ℚ),(502716383943/1250000000000:ℚ),(1490243843279/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2066628676939/2500000000000:ℚ),(502716383943/1250000000000:ℚ),(192448823149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3796420704753/5000000000000:ℚ),(502716383943/1250000000000:ℚ),(264642736137/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5754226815041/10000000000000:ℚ),(570665871227/1250000000000:ℚ),(192191674201/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3932319679321/5000000000000:ℚ),(372813797329/1250000000000:ℚ),(326595835467/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3152904159637/5000000000000:ℚ),(632618970557/1250000000000:ℚ),(326595835467/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(1121693171877/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩],![⟨(2016657365587/5000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121693171877/10000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(2016657365587/5000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2016657365587/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8513063/10000000:ℚ),(-186079/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7505613/10000000:ℚ),(-162703/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6093901/10000000:ℚ),(-328113/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 579 40 7 :=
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
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367995910008092480270551958813772904198515412410773474435220803511672226496920057729268163491833800272833798778581889923075197551762766142923228582542231180715784657253103181403182928544387877438776766412783033166623587470516771735334118828462336 (-3036402570965140470562347/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366871984919113208087712464388799877588610107393235973286736054990793597423600622515276780096333281011968155271862407673040974784032263064752679027346410824852297721871553363182759214403625686529275876186550951615772376299188528116194970744574208 (-758847306274366808790867/195687500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368590405169873920133832964121277631815081616591971056475094019960993060535426540057480177488569094197980636510002131280150360900900544166941713113972579781390578412210919595453222469112896650173205893386771190142761985142992858767017902333722752 (-6073877040447108006462657/1565500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3366962263583270674911771500230308871350114510365401510962286101838650087498888074820608682979505794410293267992377717289691805248631426456853183741800426409418173056644982063177498391529210393441212164735503211556630434330895108201096729932255491 (-379433830546993530083457/97843750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366730289612414635944023621187518506486689108917240347442634038906057219971131474671377403198560500363042221137820910870043003950506202053185554243137779974605169624786557924250218091732105005201457675415456715031573291932380871054392733991620867 (-6070522967892351008281677/1565500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356640125147309813111518905201229135832349537561198805205118433432789860517198838094574822297642892486791011882731344266062982997081823846521443041214787107441969143410233908960538266257884739983237220179475667702654739741177487426332112403173634 (-6052329559507690131392403/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360250620540331763456939178558659384138478238965002513596191716235597913357207889239219597108712483849406698334626556223719952183673615848064322935569832200148240934216136538052475594123955742964528451019071352461703895166650234135329629750841474 (-7573549504153535448219/1956875000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3367017665406312735614870650157923835947573287337119909363743400851508956220944385040784740663087645636364639068848448691725420034259990781041851421753966576961293615593321907453198567955530194429006358493617536507153744157754595284666993652596866 (-1517760295970210631065019/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366909023655533345557810988474471125052466826569215757921630186205799046020532932287884564620067883535260098437139952243103818903274876626084556391306411670333971587931745776924765012042606412879943132713917482986007560130223432592149722135163010 (-6070845334429055307839841/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355170895889046190298204961683744584200247453530088569566908743093575789466465691188430474027897144622144221076730512014717678220761254220798719921116858109392327692945604562134625928237621481225845414541089727179510186760160160867128459346014338 (-6049680221159643633277467/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353755062840108991409326206016715840570900147877428000236254509216117025619501034854199624084879355435743726571185562677557127512064740577181443283964283679826519466410866378972463905960352083783581484530409775582420226806884241400529122134511876 (-6047127405121531025882799/1565500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3364129034669512257627881660599188480252255514801209843882772308235054067557550495805241789272416721952060728138901567836944262833498404697363979347731322870633326312455790488298581756073628529430145250576842663543490646178906276469150097278161157 (-6065832836398463403466437/1565500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357893060687406698558298901237488812825281098046222452031842319144754296184993420313803874015401990836708054377300799394794689958211649173114098196410924773928312073348493886531817058870365264465819485865317395598522152858240962181753703485853957 (-6054588656214082373566437/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347486295771397136217132232002118671311912155781531945142083536811057420972595872894657140015998726050445343071604735720307341252492504780832386428006144545045329323763671262422346811223758245688781624263656816716639574925354427947327444386238725 (-754478041656184182678711/195687500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368074311271541265861257926753978895444829819800578500426788578484860010414081845620132205999264901683876367194772533946091343943520118147320767516199910295304145238565216867414192767522908923633028029292916445353625983037877621774589053439107200 (-6072946425643632447418161/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368064778094656737669923267586431221942587635652594616702267150427186446090398030780233259887315076372913916303107268776563012161065336371148965017711947881586554647389480760881138160301010568636888136297069066816213526056593101100795170682228998 (-6072929279492569316041311/1565500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3348540024380311934242966607913256857661659651810926415826064213909639790122410599038431115363242928300837138509008379959000613670914155272383348059871361356180651756205030950027743889711629383275456715819341855972356608127760196795371599289831689 (-1509431056685280976402377/391375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3362032907866832689668186294101000347895844377591005170955514918545243761741244922503137475267374266009307569618007942174163204824833409293172150634325738555231758792522715920614631137720730460087744703413099174560377637521446589028840902209306887 (-3031026575708746662084891/782750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3354891803019326777664199584386442254385345140063365013098816533081364895175513050760818348119168028125912175330868127040590349550282441617911686146298322199730991032550411775981077957496796706648580120282703723848847383667645316351339733337092226 (-6049177116337380432108081/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356724439064182105576987825112207332129521636645417242621796070831942579509547890894021156199005442810919189448204303149217665670906912693343007010450239150752451945548268116685445055653638399626815788165552175070321590560397721602977226075259010 (-3026240817321657288731343/782750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338999997152852057152904205007146364794051617076163790064394748620174914529897443184669647733758472639309085244316383375167886197389789177075969896250363257509298942827476427484611427687529461924131702693219516301733253472762689075896409203069194 (-376282670676268195063473/97843750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3329639797939627771356235463040879248438976150596444229686872764069254588337171335797379266485902635202265974300501023240397873286721852205375505166517584474056281163494519634933562722571885969621564128365441989867123172007288268399765495537651978 (-6003645500636290934259897/1565500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3366975339142822595513684513784634603189779168682032102105366961236611960906010620317348876000057431629840696039051533956841217518218019884331289329902969208157458957782377606722460720049591769044540139225920243735042663595856788660236319185359115 (-3035482375544092833212493/782750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3368701000440506492627126747557877780479640890336617552323234918601135183240677822437134629696881499998005599828656643036653285443681812037801193180976031013227573845244080876595278887159399210966494823814047192440050980946798477001476837063971083 (-6074076322234266370320243/1565500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3337579058905363494635013388106278833132893071858887611498074694936743723593024401738196992550227355704599042228296376936150016883006607102396065679810867317375861992260694634794805963087984472127804016936833191358944246544814401288282213022617869 (-6017960621226039949521363/1565500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3121032529222864197595992472993203990881884854635670816941743620785000198316311162911168261024985223648163107274354090297046923554054705595536853936855543287731317523410480977176212400595108835979199218922473736772508451181053172593427261459976463 (-607094912861085535853679/156550000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2920726625911859586771305543672764457935648276798381892498442428109344520027833644791324333260805745562453703901966277990376413157304650589831656682487598027822191262377663141792914124378382711072836396064370887917323795357261604393451970515833103 (-6024673684316165864331129/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2528300484226426243559598241689611747219790506550640585453861178216431177077073910859900275224059560397980114925282529307027835077428171981344815372731774043432991772162277593617169625169046307087128535843812914650701481924471849572995182912299283 (-1514535632687589702799287/391375000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3362055177993161059151247914791637030467341130232965729959384333557066430591438277865352532081229516391064359439289096426946435796491509454276146120542360398991144264944984765889417584567569134134636251303700285053262197380581249989767603843420428 (-6062093280764582696042583/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2982677168440961441648911421574040245997287780987858292708571907618458821089943293386726389432935513198726516515901966748986190206952102667369556555317923196042723485310173270995610023462096738601376072232200794687560600000439195128630363244937486 (-151703760942364738353879/39137500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356039300581203160384882224125014976781131220797944218051784703733986095528237435376340181816324685477421985227442691379340058007973642574078836116151996413318091019532140753861702593242154671150633398078917561299996154732352336231809664455033108 (-1512811517395474485200469/391375000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3328788740503768599589244437048556183843775354473844474391964519446706582736432506097044705583263460027460327230488804458503686290236836250418929358098926060500376017983171834271880490383449119123741867781412196766060065563209130756181994496917782 (-1500527718044753502536223/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1455239009340880143498890725797224314125921514833046249393239068597125801052282440700785026246199351924152458358834908383013426787673831505061856848918963201878556089165869439717265295686179486180289182462524262616689079088818570476389093163290754 (-6033066837938006541718167/1565500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353965001107018527908620164471569874770038011820823217653654769349137716829479839125433658657276241043361215018738396148066586065128469379250598252961403337777631358523187299958783384653841047362133761848110130061918885337044309336322207498289280 (-6047505982765342708420317/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2981303427233131646081584272861676591189827025688592926299826579795210799418038146833484255642965645451245958645158637431324906160366735760991213294201885988510971392413640176408940354051771473330986712935091990354405082650936669596700365887332634 (-6068156152511415911853399/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3122202010394825072920092216144772675650562660285834396482582241551215845105928445336748937242081600436254581605217704605844904859597669028038124126465603325993127322629282224212324864748574073642276553429101785809802160960750769843533078934700315 (-1213834745742389515874847/313100000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3344731207651774419201220468207213614758914914588446978627116950894868463741930104344583971708532496721799611055653471133179516247498600982313022147952276234260401270903326565705686591317807772842898609090571722624602707475488921555167079207329923 (-3015428262332459725056663/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2397321249753857683359604429799712527817779666816376831012305803545768822922429954443218911624026451463828807476180473787836677020505994672567708622079560154785359157332619752183170538232537279023658970294485192176757588091768676107091276612038935 (-755262895251998972592063/195687500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2205397144772708499402702817617465184414076107251809393257724121638538426624907682613958883111076154618469882772955014041296287098451722810406461803334061829196316341464804559559625869672408114520917026573288246407997129732179064047341045604401436 (-151633048041879210448059/39137500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525270117438445828915451385053992198022676161024523183022162277644811155032756039226758809749446173321813453335183592555455156174341854671653003015158116050324029230386227313567185460401393168689015593323766117791911507237370479923672725832511617 (-151382570326792223251383/39137500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3132737577386500285407926586126194867427386897953001853818575644891361641594088690296197944463975456538116974229144732271793838316366443446910207709683853866426378719751911969655098143892324633814788653027050037001244438265927342816266487237038361 (-6014692585873272656573247/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2191066982677027885152277442455733799447156394411721958397100322742248478063432760963733179275187701406467811040125067208845750788685518981756267167819913448551209579396300518160439263906233326671802267070050684076621631787663899495962729985831193 (-302084896160022027159387/78275000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2210036051157345034413569851505733984252150658446099775892540549365519925651898715967661897864220067492133057313319211894142565293316309305730582118039518235561051913615472447922217671710376486496679333655320458539788017283451161314606981759811866 (-6014485541878495105637217/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1437060803838006109389486983038357462400762531258789429244197849043534621075503348301997511808800455204736718790438358764043486720204925546626706092991072142295416340655478159942422651250552303604673633497309544348817905759708111742122816092893471 (-749751000842241604251921/195687500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2536270636852777127505063163578147506715439421527649122028718281004741861779833038220674814379631116312167677894907390366082681546891322307714123138135803781711395682007587529612039244585904632235740320914235748322939539489002775479556186641027353 (-3035614127416357708055529/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140618660856918284340564715895665960189307733871203796880759122861310240710145670567569759395143010425751490846039032152901983801072197051464614596694347658235027997501232855451843877288190253237616851935030240014652824655794036438667605318832258 (-755993670946529836284939/195687500000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2810504243148630249410023884031022357122900511113489678661107560080270055944155519862828391774264271846742135933699670668661617439335748771473541454540236524646720253831098718967122938166195212553901589006946210180482359484717740113813793221038347 (-754294543893641508236943/195687500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336482457047400459920943178025213667561758759568988308954024743839914756955868610164039721959356785378862281388714920760307059093013208015395004568438780390297899214474247747283734444264489928121857696240804057122306525048554546688281377327730955 (-1203196679717467903204359/313100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3162676779861611392042702766235559264815601290595353877521816185617082766242286984521577970701292922134702453914302379964587703718615049734437865358632808351989542482587339574195827294606860065144490213423635494861692802570130106654826725176299789 (-6001054090402082378153697/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2965923261239723692814495331054120956239863604262613193188171743496280266128494270315695087147923167324594578793789648031873743809370005865131751528276655881581691845922017151031346662236706412326166969856087510575048134994368925752060592760197395 (-6072460307972694820842009/1565500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2749230790600711035205753632882008537163490045970287943991416913981079932139495244126230767144895501088728559125010129429602498589424411803166788686286790632138442278040820074376776982874399960870091493968847882889036181426454000549742294154223884 (-6012123621989834571725403/1565500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3316747791113076860936684704982424573411323986786842227308197019581003036723362278099263933185209269719670216070684915073958136077124081022021886107615039412433765900829905468971348371687648954280594270960827192540047669531466080508681522112479508 (-2990200006712761375048539/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3211983673054854995445392480299572503731069405980025262730936256266813105911569550053322360741544439369640107611769093581078753861830721612077708874026030361723449129250343522238386195333841899630729569162538256933176543967045383785571546069278850 (-3027689149129535338648911/782750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3362413401440408705722941359588056413159927439392391311456176221339521956555065647001266529294760390448077907941147282551766159086687633376539086857017087950727178657676991557928516972513974093428681711601840320209537259318781958680090960597139739 (-30313695445892247324387/7827500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2775054603964959961271411272427210988831757755178589669252588261041015372447893192090000600775093011330454524021850355407603789386466755041934100315043339130822647034009776825247169373349605470376733606551084560306087824950641059007614274281017621 (-189348757829235196800207/48921875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2470564439382080873971227523637266303344347719819212203480453164580961291922304876515593783665605396321743524032562704808830046714191127193543385498402394772117667124203259860252120488875598382887135460022857154384259626910334402304199023793533204 (-6072302148209634217221069/1565500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2568111343459307878721479081527110517103156497208813408730417231539266733121593853924185693929365538894341325301921558330299231266350457913337583223682581692308689973347874722223663016575240827363033055164173060108907693216826973601608733639827586 (-15165160557216323720829/3913750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2910868044713641372711324007431457057559012900807238644768167843218727327239648589755262632378314121937218213037436863484959394880372572455334120835552959286320609955944560610735302925693009008708219677755012846318588290848768574095738990325895298 (-1513780684232769859034337/391375000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2984990214088160803118241428388595902385545290847200650054399024749340918524787550960619757271974161767148255950875541655713699578776902852396753626157981330629075312091083544118681291607842890196921737361297834806905918603280574215706016561258779 (-6025063785099811138740807/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2603121544863692840202891149164207438357361584736288735950130689460715484524807489190790413281911531564070803773513980930123282079188569212838936735912173392962335826055022549519604055211704946747834618938346088616117810762369689411523055658520859 (-6055411919289169196347419/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2662608855139267028882646205917479524807853819386069017653136714236378233216245342465454635444124568665446335528503624789369537740901732899678340115508237848171051657637219732805869502628162609228614036519576045901067131663303143819630482959732866 (-300720194923797637546107/78275000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2870009525806855967626394151032380180981608210207224013898841602836390012508523771508897041907963519870141913787823338649114867828825043202016648909594721515641717567314031719424076916495591609346890365863041378350702507195405949879442863762886923 (-6032385429445491165690147/1565500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3332072060391746799123075722463855396648313463864964703254825358687579059167217293114039043129337041733279583207760753397440536784059064622782993877580250065748131087562435657242144245379136243165217049230345188326274779415141487926578702487425291 (-6008030935986266317058871/1565500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317305351726162954653604474119424149227984788467678694111109175377882997722159228138304790247040363596183440027306973894021243802717172642506802152723782415204491179159413278573206783364247955669652079649425854092424235937752418083051310048149773 (-6016667288415120329719581/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973008287043972277084738404686671822169869655849632128449228107338646355049656866199366680216387268810453236215927763205714850889420495880347912463807140454500500536957905722286068390803225228880681996436791318822010306666252195527504770684002579 (-6073538596299073108432089/1565500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2839020788278781987357367047956084926697285941239079756902263830988151753620233979905412736682311789246004930282832884472170900823638496460539307735354653993196741131096381419269726271619561165369798642724928655667954655391108919213726238349406338 (-3030532849531869088023633/782750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342301940596765149075957316439201655244394708154996147018705575441223165350759512085364037363402710190152878582539891181351280105149500299061125962912289222688189658961825495121484994817891226830035212100605741683254449086013822094133074020700291 (-753309552756203840744079/195687500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2725145766187560372028586755521795923079847360375316717666312930922495284913996727361265012978651302031265784507117633524398597172563399115507331654812007692053733481764979717806185885419967595484328237715791847935674017026216921523935807601430658 (-6037972653063240189315207/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2377208174000468198781492849464073607846762429418146446085952019383938263060703337223178977240912690247477649612764622643249640129513041277185876957506533676102052402495083656193498602352475368856960007535658365367965189179109576098979412029358210 (-37858198197073023865779/9784375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2394727418186398506912672848165485215216633227596233925338745459341530610167751349813594374496815156789359071448001788939801732562924035406625983106900435816897710436801766449618695096150791042119183993490926282975796339763631317172884857223876738 (-5959820762504243046086601/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2711467089939517336178059764664915083508837528178546263330810919350626169751689941727903488658259800277516518184333258572783499767186279562101204338436393947423521834849169160357959793753593304571881181167021837399414864594510836391311116873597211 (-3025062139388282429657133/782750000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3356717771049748831329573396566199995212747272182070145822040630565879521720004304232193065493214590551596455663002372784163035600369666219206745874223506626579847404606128577423014414370374048917934718679395260353771372408939762263254561200001291 (-1210493889642733351670169/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2677090688516364029017466266592226955280438538227467960643931423400448031755089844603871018408934711176033882456034482789386347992966784096633204213834968448512623380842238421271348536187756957915655930020323867910697565375211941446338019774292098 (-60238375483096163914257/15655000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3322593816485515500032991736214496089340840255284451579197080264930266711172323715673036478273904909614336406177789190460431616297532219678558717949087852664005601476345859212313236220267732288221941583425477204855366302463224948402073160555069570 (-239637636004543083532449/62620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2824846517067402032891706338928496610729474952028364677215265560886124825573758384846202621995408810829497566038994235111641175244139262116290584616272388566010420902698116194571925007198684934602201645656352456008285906594267878646114124478423328 (-3031245958417897258576359/782750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2887975240443544491541470111855113852288976839455346470430761561326335762946653425345887650014172344612383720754408444044175730326234671995199757509240330807699213660115989644463722727873503031838920722783307735973902269636397621809840453613764896 (-3036896898255748513450419/782750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1980461002680940340387965564169769833944787844920146299509240611386179494665363076477034949514263434250060201384870206910326328704928068059254532501675660769335671017638435601640007390957915025945420327384718580788365377258682428779523541779034242 (-3024625831596477640467951/782750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2253572819736186835574456804466522002403594976861083031167488731112109454987214008916735769486106169817174460265398860450806895668697243719539479268818476068321717318125782221210955129750956684243630506313538243178792944774887320694378284679446822 (-757576733597253236011911/195687500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1633033331269443498572056134802181750589644693017013208239078410973580541364314826365837575125563890725153852840801970203199378470312324188600818234390385040905873769487126494222794695681594086454490291902884916859632169333220249084679780528296065 (-758246953901154892511877/195687500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2111862562098878649180212618414295665267102306150501910463872080226409207252931895454088588853385442041730846342334909764686762368897973963141787806700941535604674788261047427033716181864587605442675826696606343082974825908066566120689881995911298 (-94751022700023205015431/24460937500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2092406546236441397165428505530464819983243133610487573725264237396063310892435973449512248923979023753538281524066817230755288812922848570453416487362441335292531980242315585532772575831429781624638789177825703769577156965761260517973389756039298 (-6063153897291133869424443/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1279969755080936899530027539494610480255695151813646526674285803098726170325033210518386728403635583661318494158425497208921141441113736127246577565803868106585300509961425429760547735230652230471161973501198724197133783971252897451913012963311746 (-5951751578522098362621921/1565500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2759369350264316172236586257390864085466306049608095715834149756492402473788797401097438522845438521271999754537715496152549658634032279751330941118309392682821574347501477016414303617071137126733312718426627286469441632527075056356720474226872608 (-2990064177593076890227479/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2306625782600277405522477238356340875304594423761589809701807399925543123486295903630892150992346100611581226975123556012010666488703333163632108957698719091021477677943794064085997668023092565742904191523267830499111210143890585513969403621539970 (-239919037800104917813623/62620000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2801101717671916561526779693624809086671825172917723658224307152378266273890824223169965301211763504983410174492001770637922359279943346119154691353083694103391947743249624853566291288630165047571020805186387032087849313917523531544030318799642754 (-5960377649250685273551003/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2339485132599156143160867933724580922592655928473236372861690310295836588778574303601965480028540992036815670134124068835018249771876415724056994804510986694904008604392306712147928565775930999675214803051547881923629989156075795497111482859856160 (-5986212510134613066363573/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3151156143972135038223526881539791058278513512519214415533367109625547469216658897550084139697959079962934339316838328366475046647494686270999853907425297101513017833697340668617390090642085563841455618098127163420428462919394619361934491959189634 (-1420455757827194793471849/391375000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (101/32:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤579) (j : Fin n) :
    Fin 579 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough579 : ∀ j : Fin 3,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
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
  by_cases h579 : j.val<579
  · let offset : Fin 3 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough579 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 579 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367995910008092480270551958813772904198515412410773474435220803511672226496920057729268163491833800272833798778581889923075197551762766142923228582542231180715784657253103181403182928544387877438776766412783033166623587470516771735334118828462336 (-3036402570965140470562347/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366871984919113208087712464388799877588610107393235973286736054990793597423600622515276780096333281011968155271862407673040974784032263064752679027346410824852297721871553363182759214403625686529275876186550951615772376299188528116194970744574208 (-758847306274366808790867/195687500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368590405169873920133832964121277631815081616591971056475094019960993060535426540057480177488569094197980636510002131280150360900900544166941713113972579781390578412210919595453222469112896650173205893386771190142761985142992858767017902333722752 (-6073877040447108006462657/1565500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3366962263583270674911771500230308871350114510365401510962286101838650087498888074820608682979505794410293267992377717289691805248631426456853183741800426409418173056644982063177498391529210393441212164735503211556630434330895108201096729932255491 (-379433830546993530083457/97843750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366730289612414635944023621187518506486689108917240347442634038906057219971131474671377403198560500363042221137820910870043003950506202053185554243137779974605169624786557924250218091732105005201457675415456715031573291932380871054392733991620867 (-6070522967892351008281677/1565500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3356640125147309813111518905201229135832349537561198805205118433432789860517198838094574822297642892486791011882731344266062982997081823846521443041214787107441969143410233908960538266257884739983237220179475667702654739741177487426332112403173634 (-6052329559507690131392403/1565500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 579 40 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3360250620540331763456939178558659384138478238965002513596191716235597913357207889239219597108712483849406698334626556223719952183673615848064322935569832200148240934216136538052475594123955742964528451019071352461703895166650234135329629750841474 (-7573549504153535448219/1956875000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 579 40 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 579 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3367017665406312735614870650157923835947573287337119909363743400851508956220944385040784740663087645636364639068848448691725420034259990781041851421753966576961293615593321907453198567955530194429006358493617536507153744157754595284666993652596866 (-1517760295970210631065019/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366909023655533345557810988474471125052466826569215757921630186205799046020532932287884564620067883535260098437139952243103818903274876626084556391306411670333971587931745776924765012042606412879943132713917482986007560130223432592149722135163010 (-6070845334429055307839841/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355170895889046190298204961683744584200247453530088569566908743093575789466465691188430474027897144622144221076730512014717678220761254220798719921116858109392327692945604562134625928237621481225845414541089727179510186760160160867128459346014338 (-6049680221159643633277467/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353755062840108991409326206016715840570900147877428000236254509216117025619501034854199624084879355435743726571185562677557127512064740577181443283964283679826519466410866378972463905960352083783581484530409775582420226806884241400529122134511876 (-6047127405121531025882799/1565500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3364129034669512257627881660599188480252255514801209843882772308235054067557550495805241789272416721952060728138901567836944262833498404697363979347731322870633326312455790488298581756073628529430145250576842663543490646178906276469150097278161157 (-6065832836398463403466437/1565500000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 579 40 7 :=
  .split 1 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357893060687406698558298901237488812825281098046222452031842319144754296184993420313803874015401990836708054377300799394794689958211649173114098196410924773928312073348493886531817058870365264465819485865317395598522152858240962181753703485853957 (-6054588656214082373566437/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347486295771397136217132232002118671311912155781531945142083536811057420972595872894657140015998726050445343071604735720307341252492504780832386428006144545045329323763671262422346811223758245688781624263656816716639574925354427947327444386238725 (-754478041656184182678711/195687500000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3368074311271541265861257926753978895444829819800578500426788578484860010414081845620132205999264901683876367194772533946091343943520118147320767516199910295304145238565216867414192767522908923633028029292916445353625983037877621774589053439107200 (-6072946425643632447418161/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368064778094656737669923267586431221942587635652594616702267150427186446090398030780233259887315076372913916303107268776563012161065336371148965017711947881586554647389480760881138160301010568636888136297069066816213526056593101100795170682228998 (-6072929279492569316041311/1565500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 579 40 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3348540024380311934242966607913256857661659651810926415826064213909639790122410599038431115363242928300837138509008379959000613670914155272383348059871361356180651756205030950027743889711629383275456715819341855972356608127760196795371599289831689 (-1509431056685280976402377/391375000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 579 40 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3362032907866832689668186294101000347895844377591005170955514918545243761741244922503137475267374266009307569618007942174163204824833409293172150634325738555231758792522715920614631137720730460087744703413099174560377637521446589028840902209306887 (-3031026575708746662084891/782750000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 579 40 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 579 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3354891803019326777664199584386442254385345140063365013098816533081364895175513050760818348119168028125912175330868127040590349550282441617911686146298322199730991032550411775981077957496796706648580120282703723848847383667645316351339733337092226 (-6049177116337380432108081/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356724439064182105576987825112207332129521636645417242621796070831942579509547890894021156199005442810919189448204303149217665670906912693343007010450239150752451945548268116685445055653638399626815788165552175070321590560397721602977226075259010 (-3026240817321657288731343/782750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338999997152852057152904205007146364794051617076163790064394748620174914529897443184669647733758472639309085244316383375167886197389789177075969896250363257509298942827476427484611427687529461924131702693219516301733253472762689075896409203069194 (-376282670676268195063473/97843750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3329639797939627771356235463040879248438976150596444229686872764069254588337171335797379266485902635202265974300501023240397873286721852205375505166517584474056281163494519634933562722571885969621564128365441989867123172007288268399765495537651978 (-6003645500636290934259897/1565500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3366975339142822595513684513784634603189779168682032102105366961236611960906010620317348876000057431629840696039051533956841217518218019884331289329902969208157458957782377606722460720049591769044540139225920243735042663595856788660236319185359115 (-3035482375544092833212493/782750000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3368701000440506492627126747557877780479640890336617552323234918601135183240677822437134629696881499998005599828656643036653285443681812037801193180976031013227573845244080876595278887159399210966494823814047192440050980946798477001476837063971083 (-6074076322234266370320243/1565500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 579 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3337579058905363494635013388106278833132893071858887611498074694936743723593024401738196992550227355704599042228296376936150016883006607102396065679810867317375861992260694634794805963087984472127804016936833191358944246544814401288282213022617869 (-6017960621226039949521363/1565500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3121032529222864197595992472993203990881884854635670816941743620785000198316311162911168261024985223648163107274354090297046923554054705595536853936855543287731317523410480977176212400595108835979199218922473736772508451181053172593427261459976463 (-607094912861085535853679/156550000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2920726625911859586771305543672764457935648276798381892498442428109344520027833644791324333260805745562453703901966277990376413157304650589831656682487598027822191262377663141792914124378382711072836396064370887917323795357261604393451970515833103 (-6024673684316165864331129/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2528300484226426243559598241689611747219790506550640585453861178216431177077073910859900275224059560397980114925282529307027835077428171981344815372731774043432991772162277593617169625169046307087128535843812914650701481924471849572995182912299283 (-1514535632687589702799287/391375000000000000000000:ℚ) true))))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 579 40 7 :=
  .split 1 false packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 579 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3362055177993161059151247914791637030467341130232965729959384333557066430591438277865352532081229516391064359439289096426946435796491509454276146120542360398991144264944984765889417584567569134134636251303700285053262197380581249989767603843420428 (-6062093280764582696042583/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2982677168440961441648911421574040245997287780987858292708571907618458821089943293386726389432935513198726516515901966748986190206952102667369556555317923196042723485310173270995610023462096738601376072232200794687560600000439195128630363244937486 (-151703760942364738353879/39137500000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3356039300581203160384882224125014976781131220797944218051784703733986095528237435376340181816324685477421985227442691379340058007973642574078836116151996413318091019532140753861702593242154671150633398078917561299996154732352336231809664455033108 (-1512811517395474485200469/391375000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3328788740503768599589244437048556183843775354473844474391964519446706582736432506097044705583263460027460327230488804458503686290236836250418929358098926060500376017983171834271880490383449119123741867781412196766060065563209130756181994496917782 (-1500527718044753502536223/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1455239009340880143498890725797224314125921514833046249393239068597125801052282440700785026246199351924152458358834908383013426787673831505061856848918963201878556089165869439717265295686179486180289182462524262616689079088818570476389093163290754 (-6033066837938006541718167/1565500000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 579 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353965001107018527908620164471569874770038011820823217653654769349137716829479839125433658657276241043361215018738396148066586065128469379250598252961403337777631358523187299958783384653841047362133761848110130061918885337044309336322207498289280 (-6047505982765342708420317/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2981303427233131646081584272861676591189827025688592926299826579795210799418038146833484255642965645451245958645158637431324906160366735760991213294201885988510971392413640176408940354051771473330986712935091990354405082650936669596700365887332634 (-6068156152511415911853399/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3122202010394825072920092216144772675650562660285834396482582241551215845105928445336748937242081600436254581605217704605844904859597669028038124126465603325993127322629282224212324864748574073642276553429101785809802160960750769843533078934700315 (-1213834745742389515874847/313100000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3344731207651774419201220468207213614758914914588446978627116950894868463741930104344583971708532496721799611055653471133179516247498600982313022147952276234260401270903326565705686591317807772842898609090571722624602707475488921555167079207329923 (-3015428262332459725056663/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2397321249753857683359604429799712527817779666816376831012305803545768822922429954443218911624026451463828807476180473787836677020505994672567708622079560154785359157332619752183170538232537279023658970294485192176757588091768676107091276612038935 (-755262895251998972592063/195687500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2205397144772708499402702817617465184414076107251809393257724121638538426624907682613958883111076154618469882772955014041296287098451722810406461803334061829196316341464804559559625869672408114520917026573288246407997129732179064047341045604401436 (-151633048041879210448059/39137500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525270117438445828915451385053992198022676161024523183022162277644811155032756039226758809749446173321813453335183592555455156174341854671653003015158116050324029230386227313567185460401393168689015593323766117791911507237370479923672725832511617 (-151382570326792223251383/39137500000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 579 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3132737577386500285407926586126194867427386897953001853818575644891361641594088690296197944463975456538116974229144732271793838316366443446910207709683853866426378719751911969655098143892324633814788653027050037001244438265927342816266487237038361 (-6014692585873272656573247/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2191066982677027885152277442455733799447156394411721958397100322742248478063432760963733179275187701406467811040125067208845750788685518981756267167819913448551209579396300518160439263906233326671802267070050684076621631787663899495962729985831193 (-302084896160022027159387/78275000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2210036051157345034413569851505733984252150658446099775892540549365519925651898715967661897864220067492133057313319211894142565293316309305730582118039518235561051913615472447922217671710376486496679333655320458539788017283451161314606981759811866 (-6014485541878495105637217/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1437060803838006109389486983038357462400762531258789429244197849043534621075503348301997511808800455204736718790438358764043486720204925546626706092991072142295416340655478159942422651250552303604673633497309544348817905759708111742122816092893471 (-749751000842241604251921/195687500000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 579 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2536270636852777127505063163578147506715439421527649122028718281004741861779833038220674814379631116312167677894907390366082681546891322307714123138135803781711395682007587529612039244585904632235740320914235748322939539489002775479556186641027353 (-3035614127416357708055529/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140618660856918284340564715895665960189307733871203796880759122861310240710145670567569759395143010425751490846039032152901983801072197051464614596694347658235027997501232855451843877288190253237616851935030240014652824655794036438667605318832258 (-755993670946529836284939/195687500000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 579 40 7 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 579 40 7 :=
  .split 1 false packedTree27 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 579 40 7 :=
  .split 0 false packedTree26 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2810504243148630249410023884031022357122900511113489678661107560080270055944155519862828391774264271846742135933699670668661617439335748771473541454540236524646720253831098718967122938166195212553901589006946210180482359484717740113813793221038347 (-754294543893641508236943/195687500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3336482457047400459920943178025213667561758759568988308954024743839914756955868610164039721959356785378862281388714920760307059093013208015395004568438780390297899214474247747283734444264489928121857696240804057122306525048554546688281377327730955 (-1203196679717467903204359/313100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3162676779861611392042702766235559264815601290595353877521816185617082766242286984521577970701292922134702453914302379964587703718615049734437865358632808351989542482587339574195827294606860065144490213423635494861692802570130106654826725176299789 (-6001054090402082378153697/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2965923261239723692814495331054120956239863604262613193188171743496280266128494270315695087147923167324594578793789648031873743809370005865131751528276655881581691845922017151031346662236706412326166969856087510575048134994368925752060592760197395 (-6072460307972694820842009/1565500000000000000000000:ℚ) true))))

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 2749230790600711035205753632882008537163490045970287943991416913981079932139495244126230767144895501088728559125010129429602498589424411803166788686286790632138442278040820074376776982874399960870091493968847882889036181426454000549742294154223884 (-6012123621989834571725403/1565500000000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 579 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3316747791113076860936684704982424573411323986786842227308197019581003036723362278099263933185209269719670216070684915073958136077124081022021886107615039412433765900829905468971348371687648954280594270960827192540047669531466080508681522112479508 (-2990200006712761375048539/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3211983673054854995445392480299572503731069405980025262730936256266813105911569550053322360741544439369640107611769093581078753861830721612077708874026030361723449129250343522238386195333841899630729569162538256933176543967045383785571546069278850 (-3027689149129535338648911/782750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3362413401440408705722941359588056413159927439392391311456176221339521956555065647001266529294760390448077907941147282551766159086687633376539086857017087950727178657676991557928516972513974093428681711601840320209537259318781958680090960597139739 (-30313695445892247324387/7827500000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 579 40 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2775054603964959961271411272427210988831757755178589669252588261041015372447893192090000600775093011330454524021850355407603789386466755041934100315043339130822647034009776825247169373349605470376733606551084560306087824950641059007614274281017621 (-189348757829235196800207/48921875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2470564439382080873971227523637266303344347719819212203480453164580961291922304876515593783665605396321743524032562704808830046714191127193543385498402394772117667124203259860252120488875598382887135460022857154384259626910334402304199023793533204 (-6072302148209634217221069/1565500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2568111343459307878721479081527110517103156497208813408730417231539266733121593853924185693929365538894341325301921558330299231266350457913337583223682581692308689973347874722223663016575240827363033055164173060108907693216826973601608733639827586 (-15165160557216323720829/3913750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2910868044713641372711324007431457057559012900807238644768167843218727327239648589755262632378314121937218213037436863484959394880372572455334120835552959286320609955944560610735302925693009008708219677755012846318588290848768574095738990325895298 (-1513780684232769859034337/391375000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 579 40 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2984990214088160803118241428388595902385545290847200650054399024749340918524787550960619757271974161767148255950875541655713699578776902852396753626157981330629075312091083544118681291607842890196921737361297834806905918603280574215706016561258779 (-6025063785099811138740807/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2603121544863692840202891149164207438357361584736288735950130689460715484524807489190790413281911531564070803773513980930123282079188569212838936735912173392962335826055022549519604055211704946747834618938346088616117810762369689411523055658520859 (-6055411919289169196347419/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2662608855139267028882646205917479524807853819386069017653136714236378233216245342465454635444124568665446335528503624789369537740901732899678340115508237848171051657637219732805869502628162609228614036519576045901067131663303143819630482959732866 (-300720194923797637546107/78275000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 579 40 7 :=
  .split 1 false packedTree40 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 579 40 7 :=
  .split 0 false packedTree39 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 579 40 7 :=
  .split 2 true packedTree38 packedTree47

private theorem packedTree48OK : packedTree48.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 579 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2870009525806855967626394151032380180981608210207224013898841602836390012508523771508897041907963519870141913787823338649114867828825043202016648909594721515641717567314031719424076916495591609346890365863041378350702507195405949879442863762886923 (-6032385429445491165690147/1565500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3332072060391746799123075722463855396648313463864964703254825358687579059167217293114039043129337041733279583207760753397440536784059064622782993877580250065748131087562435657242144245379136243165217049230345188326274779415141487926578702487425291 (-6008030935986266317058871/1565500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317305351726162954653604474119424149227984788467678694111109175377882997722159228138304790247040363596183440027306973894021243802717172642506802152723782415204491179159413278573206783364247955669652079649425854092424235937752418083051310048149773 (-6016667288415120329719581/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973008287043972277084738404686671822169869655849632128449228107338646355049656866199366680216387268810453236215927763205714850889420495880347912463807140454500500536957905722286068390803225228880681996436791318822010306666252195527504770684002579 (-6073538596299073108432089/1565500000000000000000000:ℚ) true))))

private theorem packedTree49OK : packedTree49.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 2839020788278781987357367047956084926697285941239079756902263830988151753620233979905412736682311789246004930282832884472170900823638496460539307735354653993196741131096381419269726271619561165369798642724928655667954655391108919213726238349406338 (-3030532849531869088023633/782750000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 3342301940596765149075957316439201655244394708154996147018705575441223165350759512085364037363402710190152878582539891181351280105149500299061125962912289222688189658961825495121484994817891226830035212100605741683254449086013822094133074020700291 (-753309552756203840744079/195687500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 579 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2725145766187560372028586755521795923079847360375316717666312930922495284913996727361265012978651302031265784507117633524398597172563399115507331654812007692053733481764979717806185885419967595484328237715791847935674017026216921523935807601430658 (-6037972653063240189315207/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2377208174000468198781492849464073607846762429418146446085952019383938263060703337223178977240912690247477649612764622643249640129513041277185876957506533676102052402495083656193498602352475368856960007535658365367965189179109576098979412029358210 (-37858198197073023865779/9784375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2394727418186398506912672848165485215216633227596233925338745459341530610167751349813594374496815156789359071448001788939801732562924035406625983106900435816897710436801766449618695096150791042119183993490926282975796339763631317172884857223876738 (-5959820762504243046086601/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2711467089939517336178059764664915083508837528178546263330810919350626169751689941727903488658259800277516518184333258572783499767186279562101204338436393947423521834849169160357959793753593304571881181167021837399414864594510836391311116873597211 (-3025062139388282429657133/782750000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 579 40 7 :=
  .split 1 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 579 40 7 :=
  .split 0 false packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 579 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3356717771049748831329573396566199995212747272182070145822040630565879521720004304232193065493214590551596455663002372784163035600369666219206745874223506626579847404606128577423014414370374048917934718679395260353771372408939762263254561200001291 (-1210493889642733351670169/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2677090688516364029017466266592226955280438538227467960643931423400448031755089844603871018408934711176033882456034482789386347992966784096633204213834968448512623380842238421271348536187756957915655930020323867910697565375211941446338019774292098 (-60238375483096163914257/15655000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 579 40 7 :=
  .split 2 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 579 40 7 :=
  .split 1 true packedTree48 packedTree57

private theorem packedTree58OK : packedTree58.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 579 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3322593816485515500032991736214496089340840255284451579197080264930266711172323715673036478273904909614336406177789190460431616297532219678558717949087852664005601476345859212313236220267732288221941583425477204855366302463224948402073160555069570 (-239637636004543083532449/62620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2824846517067402032891706338928496610729474952028364677215265560886124825573758384846202621995408810829497566038994235111641175244139262116290584616272388566010420902698116194571925007198684934602201645656352456008285906594267878646114124478423328 (-3031245958417897258576359/782750000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 2887975240443544491541470111855113852288976839455346470430761561326335762946653425345887650014172344612383720754408444044175730326234671995199757509240330807699213660115989644463722727873503031838920722783307735973902269636397621809840453613764896 (-3036896898255748513450419/782750000000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 1980461002680940340387965564169769833944787844920146299509240611386179494665363076477034949514263434250060201384870206910326328704928068059254532501675660769335671017638435601640007390957915025945420327384718580788365377258682428779523541779034242 (-3024625831596477640467951/782750000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 579 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2253572819736186835574456804466522002403594976861083031167488731112109454987214008916735769486106169817174460265398860450806895668697243719539479268818476068321717318125782221210955129750956684243630506313538243178792944774887320694378284679446822 (-757576733597253236011911/195687500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1633033331269443498572056134802181750589644693017013208239078410973580541364314826365837575125563890725153852840801970203199378470312324188600818234390385040905873769487126494222794695681594086454490291902884916859632169333220249084679780528296065 (-758246953901154892511877/195687500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2111862562098878649180212618414295665267102306150501910463872080226409207252931895454088588853385442041730846342334909764686762368897973963141787806700941535604674788261047427033716181864587605442675826696606343082974825908066566120689881995911298 (-94751022700023205015431/24460937500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2092406546236441397165428505530464819983243133610487573725264237396063310892435973449512248923979023753538281524066817230755288812922848570453416487362441335292531980242315585532772575831429781624638789177825703769577156965761260517973389756039298 (-6063153897291133869424443/1565500000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 579 40 7 :=
  .leaf (decodeClippedLeaf 16 1279969755080936899530027539494610480255695151813646526674285803098726170325033210518386728403635583661318494158425497208921141441113736127246577565803868106585300509961425429760547735230652230471161973501198724197133783971252897451913012963311746 (-5951751578522098362621921/1565500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 579 40 7 :=
  .split 0 false packedTree61 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 579 40 7 :=
  .split 2 false packedTree60 packedTree65

private theorem packedTree66OK : packedTree66.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 579 40 7 :=
  .split 1 false packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 579 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2759369350264316172236586257390864085466306049608095715834149756492402473788797401097438522845438521271999754537715496152549658634032279751330941118309392682821574347501477016414303617071137126733312718426627286469441632527075056356720474226872608 (-2990064177593076890227479/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2306625782600277405522477238356340875304594423761589809701807399925543123486295903630892150992346100611581226975123556012010666488703333163632108957698719091021477677943794064085997668023092565742904191523267830499111210143890585513969403621539970 (-239919037800104917813623/62620000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 579 40 7 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 579 40 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2801101717671916561526779693624809086671825172917723658224307152378266273890824223169965301211763504983410174492001770637922359279943346119154691353083694103391947743249624853566291288630165047571020805186387032087849313917523531544030318799642754 (-5960377649250685273551003/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2339485132599156143160867933724580922592655928473236372861690310295836588778574303601965480028540992036815670134124068835018249771876415724056994804510986694904008604392306712147928565775930999675214803051547881923629989156075795497111482859856160 (-5986212510134613066363573/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3151156143972135038223526881539791058278513512519214415533367109625547469216658897550084139697959079962934339316838328366475046647494686270999853907425297101513017833697340668617390090642085563841455618098127163420428462919394619361934491959189634 (-1420455757827194793471849/391375000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 579 40 7 :=
  .split 1 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 579 40 7 :=
  .split 0 true packedTree58 packedTree71

private theorem packedTree72OK : packedTree72.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  exact packedTree72OK

private theorem numeric310Clipped331B0S9Grouped4Support16 (p : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101/32 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (101/32:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S9Grouped4Support16 (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ))
    (hk : (359019739/313100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(101/32:ℚ), (253/80:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((3690505539/1565500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient24 (359019739/313100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (8671/40000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S9Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8513063/10000000:ℚ),(-186079/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8513063/10000000:ℚ),(-186079/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8513063/10000000:ℚ) (186079/2500000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell24Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7505613/10000000:ℚ),(-162703/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7505613/10000000:ℚ),(-162703/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7505613/10000000:ℚ) (162703/1000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell24Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6093901/10000000:ℚ),(-328113/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6093901/10000000:ℚ),(-328113/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6093901/10000000:ℚ) (328113/1000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell24Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 1 1 k)-(fun k => (1:ℚ)*coordForm 0 1 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 1 1 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩

private theorem physical310Clipped331B0S9Grouped4Support16Ordered (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ))
    (hk : (359019739/313100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((3690505539/1565500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(778495053709/625000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)=(778495053709/625000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14163387268877/10000000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)+(((1707466409533/10000000000000:ℚ):ℚ):ℝ)=(14163387268877/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101/32 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(778495053709/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(101/32:ℚ)) ⟨778495053709, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14163387268877/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101/32:ℚ)) ⟨14163387268877, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S9Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ))
    (hk : (359019739/313100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((359019739/313100000:ℚ):ℝ) ((3690505539/1565500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S9Grouped4Support16Ordered

#print axioms solution
