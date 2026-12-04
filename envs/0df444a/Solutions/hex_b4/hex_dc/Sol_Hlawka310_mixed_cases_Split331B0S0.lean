-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:04:57.919068+00:00
-- url     : https://prove2.me/submissions/5b7866b0-f5a7-4e7b-b8c3-2e8cb3e0230f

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

























private theorem receiver310Coefficient15 (K : ℝ) (hk : (112769/100000 : ℝ)≤K) :
    (0:ℝ)≤(39033/200000 : ℝ) ∧ (39033/200000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (39033/200000 : ℝ)≤(2*(112769/100000 : ℝ)-2)/(2*(112769/100000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell15Anchor0 (p : ℝ) (hp : (⟨(31/10:ℚ), (497/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (39033/200000 : ℝ) (3/4 : ℝ) (8613817/10000000 : ℝ) (689109/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (39033/200000 : ℝ)
  have h2 : (⟨(39033/200000:ℚ), (39033/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39033/200000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(21/10:ℚ), (337/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/337:ℚ), (10/21:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(497/337:ℚ), (31/21:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(2727833071561/5000000000000:ℚ), (5465484325481/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5455666143122,5465484325481)) (right:=powerIntervalFromScaled (3/4:ℚ) (5455666143122,5465484325481)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(532377541411/5000000000000:ℚ), (1066671248383/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(5532377541411/5000000000000:ℚ), (11066671248383/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5804627938593/5000000000000:ℚ), (11613884138939/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5532377541411/5000000000000:ℚ) (11609255877186,11610915769136)) (right:=powerIntervalFromScaled (11066671248383/10000000000000:ℚ) (11612220981315,11613884138939)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(4305191906673/5000000000000:ℚ), (269181766089/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4091749607341/10000000000000:ℚ), (4099113244111/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4091749607341,4099113244111)) (right:=powerIntervalFromScaled (3/4:ℚ) (4091749607341,4099113244111)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(199641578029/2500000000000:ℚ), (800003436287/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(171899061193/2500000000000:ℚ), (689108281143/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(269181766089/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(689108281143/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell15Anchor1 (p : ℝ) (hp : (⟨(31/10:ℚ), (497/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (39033/200000 : ℝ) (1 : ℝ) (7687961/10000000 : ℝ) (1500421/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (39033/200000 : ℝ)
  have h2 : (⟨(39033/200000:ℚ), (39033/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39033/200000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(21/10:ℚ), (337/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/337:ℚ), (10/21:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(497/337:ℚ), (31/21:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(1951649999999/10000000000000:ℚ), (1951650000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(11951649999999/10000000000000:ℚ), (11951650000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13007351348239/10000000000000:ℚ), (13010628581567/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11951649999999/10000000000000:ℚ) (13007351348239,13010628581564)) (right:=powerIntervalFromScaled (11951650000001/10000000000000:ℚ) (13007351348242,13010628581567)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(1921505932113/2500000000000:ℚ), (7687960240541/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(1951649999999/10000000000000:ℚ), (1951650000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(750021410481/5000000000000:ℚ), (750210380173/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7687960240541/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(750210380173/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell15Anchor2 (p : ℝ) (hp : (⟨(31/10:ℚ), (497/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (39033/200000 : ℝ) (4/3 : ℝ) (1274863/2000000 : ℝ) (304037/1000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (39033/200000 : ℝ)
  have h2 : (⟨(39033/200000:ℚ), (39033/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (39033/200000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(21/10:ℚ), (337/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/337:ℚ), (10/21:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(497/337:ℚ), (31/21:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(4574160039843/2500000000000:ℚ), (916478367413/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18296640159372,18329567348260)) (right:=powerIntervalFromScaled (4/3:ℚ) (18296640159372,18329567348260)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(3570863776703/10000000000000:ℚ), (894322502881/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(13570863776703/10000000000000:ℚ), (3394322502881/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(15687962311643/10000000000000:ℚ), (981606538971/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13570863776703/10000000000000:ℚ) (15687962311643,15694732406932)) (right:=powerIntervalFromScaled (3394322502881/2500000000000:ℚ) (15698919293382,15705704623536)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(318355662471/500000000000:ℚ), (6374314140581/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24395520212497/10000000000000:ℚ), (24439423131013/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24395520212497,24439423131013)) (right:=powerIntervalFromScaled (4/3:ℚ) (24395520212497,24439423131013)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(4761151702271/10000000000000:ℚ), (953944003073/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(3031479208603/10000000000000:ℚ), (380046171757/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6374314140581/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(380046171757/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩

private theorem supportGridValid310SharedP497D160N64 : supportGrid310SharedP497D160N64.Valid (497/337:ℚ) (497/337:ℚ) := by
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

private def supportWords : Array ℕ := #[394022925372456800332944577631013646033491808264835501307961757441007561151001241919375207023778091059017592773349347380089874120626900077004252386433166148190584677310706500280781883130155280915876167631779864555364917109647652535077028267273058409610971860353609830491000208233723333300179194375038513715959117269241658527971194995657404443036936868050786340833307566610986153397242392256969417068993357376222941,
  906094171942354416572079935342638529600661204521529676975572956576790980381096625580522137415942055723359939237223652349006202974382018159464207405555308584576048592712076495532606988026137114116756883062800674068404357726292616725547710072861566192470934393522900455181194844637049244189907962565830275332806028448254537763899486843223699194855574115135745166267466667377521484021484937593791585596220728203472007,
  961222486176158429671956714214208008062994532054312429908572679280366926828736802411977548646747998936541497321597244439687658122317287827560827478407103695727342722240416934333344860551161917112321382555489784162190246083653890311018991879791864338701370716407950774250816543658318192072075185841464635511024021577907254098717650774909710254055565388277952061263885799458623851321712747366841385038750327266479069,
  967254864708949395586250254076852201030188330481019579287066998338033695122433011204235557708958949937129958083072817776249512725086048722362086195835940030104878628105214875352584300555162156855750013059422161396446128120631160349949850959045227998659022593974306264644555221374678550299283694914043216414049804566659381883593791232920497897829781280934181715887185927444071024395866929488195574485113853158000785,
  996405796000555187018033886707555260371858627291599642532184828495334773002981545469642751465722395936128353682500812051244419317634408265810718984128359194017906706343196519944400846944438704641222815677346805448456007573346816874988774688031549546055113362821056527876874438372961477161553875402164483728203112645381033004923724135391714065517559186665513910141656416206291046228708055390579650135977124449220880,
  449448833004489484593551676237482053361005852708768518025514838368290777500157706773740632050127162684724167165524448340555722851871221775837143492115296529771115282389680345299481509112808566567793407229504397799472640824775449611614184515331753046702001199091147650768020014499788653544392584254832105754762257106316657772585831877649086810163737216187250810560454023538060681437072886567474105064877323577217874,
  960752175302517681586245270454858255827424990129143994932637040704875295497377243830601559339965637358168285398145959154999700722027694396502579092352628515304427909942740168985383111763205780492019622579344948135280513939872952811829979632844181558839713278271490929170936391819594616887867797945429926328347504536093557796247029593281247729354418758027794059811482030184530265610695890558761323036219768088508111,
  1050994739389765945099753497113723760392819838767710920783309219133244123882893434473004807127732957966159345836665489162230903012614837460949034520048328254544280844989245843385684384393198021261623920670881930700847595966379652535959239726705320716890506980518337248713549377988551026445708326626106426209479346431858541720860804911050266526253065607912585042806120703225799903262337994588365134975451658452537157,
  1052498848205154461682247250072364004545496182153574156081674841869703018352800057787639072449044563121696786361240759609901433852372261362143575037223013310575293891321071184536789858922378586255565037663401307542048980526251825411339958154010066115988096800566173137617134975598273504284971792775314928317534712794687277494802133933775083160355845566827787569546929712564295776333865564858332637013741833133606836,
  969580032187438550640625805675742376707995383732450241247469986937645357003686587551616095604827169595302673343747768108575020944921672109819074912654941307405089744913111034152648541822026285869217484069550474362779921005399454213429076093751714292877847478277934694192655465400717354088379229271522010110717676710107625587785995789930498732533819528622079320299814023914789056064248871290274638096552445278097327,
  535587439457481923056074750879324034046146502536803599138460426473637719909325983068781692655373338633467976468601220009800023308671205660640169306736664571414726358727606902924356203814480650272142263527844263135152056264410070273098886994929695625535801925102766953833179424673756340617412827162657351672121947483525634394501559447396513085063923001390139735933324426129685340002085861051439537597552936926486639,
  1010140021392506791608771106766195600409685047185734358881021511570851478949494402722116713627576948345025536475645279241623884334245832376699742768115949944511026587669415001000454820956402712810950557343768866836149911570057367697147829879470346792764777560273708331619489641258789620823335464890133275134917154139493143924505595750398384536949754898240617370584299365523010635853833409534707552247945777269164555,
  1050622452600558202768225094461710011574712348392903804361956407553911336884571053767803979207832718197046438419564493563330192584115489448571445888349922660049336091896072189524841486693982043117654260684334140257206455920313031182872766710483169698875480261619882020858851113962946557557821612459509499212178665290452048595024355766151124886043971282520255905915501723504788818789476620011509283061489626885289522,
  1042816708808183479928845145205853432126677644142738786544274587740036859841131574961264574366628656381792963242980388617330592759378385374690120394235979593719898499268873870373600087098923881230680968975553406956264489350462864413583857600584289829275545162351976845005286474482736087547847433795663230520301559333175422224268178618875543857530685594162762194583298159881773564565385993314720106480417317756616253,
  640850768407211836537785788242990451014381216386520796939313746027950158349489212711078706007574337721996207216476626077368364824588762660022838619150852540458418351761700154594623894374742770521154588183346390877054788554469715275119325319886791826864939884866592137304141477700958711635101379867797773825085226273028721716859335304568584979132837494832359193437832472844921449596990483252385012676158579559534206,
  562347939364146018094624602780109775188384570552242104928181272487399217347957413847024193067119763048526209882815691412393098621126435849277776426259014286562640019523621979630536117784180970066473080044659194256105758230255880628778071408361897263596109492720350199503132303444948361962521320032743551912789389755757762191035121140761572888659214439536547353572535380244167540826019415398019280885885204304772496,
  1165674896567744330777542340073774580855075765704665256912859008652138195129358039414797772223818003808950878525302287120821880047113341955270684003246273484290814165918006001662022627831440984480893984272153832740971322523109915201139731793076283209618431013264128946607095606352095220309708987201592386751603790554677814412537715301045653538910182238724874894827433194329692239812739929782127595726022512408100612,
  1178226497447882824199830790833172903068986539390226398236545301719174337720063121372212383797874569133115612619511586078872661289452830433801293773793677492935633291378425351768363867570645970686842496062674326260930020849658208405599827562189145390251409603443948680373144254522744862572931482698692501109777758367429091788089025382588738741839705338321577235098689298515896268918924555538201934336719620629659924,
  1058448490334631323734088128460679511180922432281730303628100370095773287833020116255270321685318059854696172910767184331558737243113104187963584603533381667035061170315154524279198892392085744861553928559108281964850919166532825496378732546485109578788952071278897755829734733920414937824581669196624152453889216028396298034733422785064941315194055987327899718790540221280846070202232499045843164779806085417776054,
  578645119410502736719015416139531876878045960387744413817763552983780177933421951876529520549117460751064794594819503981161126963124784269053167936350251704329369610796270016484139413219387023070301773726246992869091282431861001504404552731946377867818404741085866880469254400609294760350448522582946359659061662501853464801014756347159113875933233884047709469279749289087734034947147245192514039592433753402266710,
  590619630632052977433955709061861606039073796653365392838333190018050402236392741703654763568839618907100719987861689043043179138639884956604808848144703863827245904849318767970274350257301919267821560664790195617903858420742790669562084749784944875083828556170939361693579102915689200574434523005157470587917303504880221721208782873423826847440507047502513216957712944470467519847371008588004720567711075289687722,
  608303327937369069228011363690484175343868557890689063543696083385545540606326095405232576521742918189949858233427328112293431871641783907444485864596232014530929987866987703625644686386844671448815779461269664198543962769781318203027780036725380101673993076133040094565790710842648046697137283618371028898804971210112850402911754939953616732854410620582255714377446468533393519891779220773701007251309825541573418,
  565739287634394616875303495854158660846983923463816517484364992619793210104368081768226054834816173502201862977406066573041006578714904247484089322268164051693816123261749186833958525500712763731728636583543067248191907109074367309499340572086080226349417499266637467676702508810888565604497643713911417297463681820420756344777969913660238550591197672602531581822186201366675989263677621233505963338905293764986412,
  560559521597027294100383554497216293712063156079591816438647461200933716901197145171193733241395781692041923414211244074867471594220943157137322451821380823986148043187272929218900453994544413312603021354793527098492481929369575187457694804755185772434888405463720963287737641829971754242922273787259696085573597059936199155192849037227047440413209699687872332518281504928722341303472721676330060306783916169850231,
  641306093718300307554319317143246667612997147035666911147371025005396106993562210709177102232278291347717820776918942785968320805054197984414489093205463758750823266062825889023504447976052889040112040391787321649520278451212581324207289356514720020348390162843862019656215103293640342911361940190823069585677948671565081296689587871480251423367785575105014032677934490778189461614789451086241739108539481305163777,
  654617248214108284708424932416844980985416398077742603490240412190607185600857543395553507786658141297906385954395496809411353062589227015900641922907038865521286357330974015979494388227922645819266424818761609715474644689266593269774265443483838432262962564525527230208764498250257638320564536454279896916944732131482740982913007409518941551344216762422317248177112333563725427145621695232713041985483078526123564,
  1204197493339987113228870594162807852881349270565561845414123183328015728237924860759553721000964199869729581248823424026612946050948528663537169440047593723370375490745571003793351493018160676083988688006852084964291357070732907031761172624080221389538199535686425775720057530827828507735771967946937366028935384717393388102152412077314974254793977095981693450432652268898145957507345079349163821551530290032571964,
  623601981016124331671861462786937110609179472597675478010541762515591663468435263414327397127897289313757138592669410256834070138227764963867506489433950387849822044180257582605775104462961597285928075691660281496051973601955685176034706491640090086305702966040006321567576336809004873080100041713041885646073781124384868429938827644494275713981726884617825157479056568588659562274733063096028289647615154801816229,
  688103406082815334807505718313496754079742665285104539268382429058829408947231367577257396725593558244611902646307338530261732840628400698808008173103037887427563173850449010385553979982550168119255746120879149784267253208561463103086008959094765086564745108089821317072310668230168162504679329867671490521054479713250934963002449786967291837550377519071982831796175679450783210626919166385416005392779028490507788,
  693795634723812226025972734246108971391598410367136599226018480740738327004491244817564092361387220350178750260920277669683758245176596114179068922325467846679301710592635522764044363845912977577813004307353619127766453581174761730395662224909909305818465002910273895301832178952969724059168826608902476519850397736219686524994948423496974242251866710228909914442603409217841689511028264444188308189277058183559297,
  648075428615179584383437968328385177568920684510123636631441131083373805687898090623991117643293230876406257993374959718203337925971512374854323799773032500648471974032648701870999131223755233293238549605874728110898441182348200821568821071505171681287603770737467739906830873752569730035978358511258103828728104622367050315812133579643149339067492404565774918325308866938990950632874198283829287544476242993755613,
  477475321201931819132531820908092308321137183269576704752621845309168925245379759413094501315378651568905037622598308726263349509423135626123870575718933349762827898591630617264199998151755364855942393743253630065166997408955547480345270831582629472349021526007241763068074948666728181368588644985352740711907376554638183713423877555225019520639198642941878191031779966724937692324757594176371336358940686437092542,
  485807044535241332394841601366789366127442952574582021737558477551792216535170949399048361075415432624607980678713492830720736844620201437077316958877116711395898555823955762641445344155696322006706209596766087863178862435917664363288665813998558894180141943649083644653834514936552486845823478862838928242189431619579413750046018257287332137825598016188050982901393381621569542720199212292428697590595579213196900,
  1005468112561993710967480984809440035518069025057889701153602418447181211382014391534561972836797506405993116475950152973351630177924429996657504935470515841470449484644617283877340524456608485248313472189861035996107784768611370853791719910017969102331645507121814078654615287556289984385383703048981324797483017256495216378827344838095035326045712785042033178214392761591437807083621666331738254412455623449721202,
  1076444229434279264786069180399896366621771685741650069657922267663806009650566781111885581936806866277572024680751679639578398090517998207438431263600424221510304493058598311882756573765267589522580133194829856500829251535074572584354657952736459956364788558093358463324879270423561313221307427203887643270642165801989276159935251949797200604951431671023108656321000021795478290861247932813311261711514039568278904,
  591770203571848956081103989375658047662747866052043349081726193872664338166965708197478725219874514241735767292367971576818382685925596927278497986454465140627745071454561068337896109290314323175611987271528452147601583818100133996982362077650696472629804888600921181148755762449169775772304862382530316950595792274188083126322432285548309446574865775706375092224309740433725821257594007282853103382562145428469027,
  735414784432525083963592339225318805858818664565087376530942506740495553007482202058025421086255687562607693533370739855688217114394749586982684088712274770403314079480378051502163148058361469801344093165146739428952424006970617940837870450375821824136944931625664971445575238528657874709155937154234772177830018781862963501142306403088272263161379284800258408666264834950051254732586829768576762932848145602268754,
  745004005843633668807842100773626646840566929644715347263650343148509233957520745620707584893417462721600542184639422311305404216429628099862871351961871779864904672476863854733726988000615629746231927183198523757484126981168438953319549578514757810633512820921052768341632370102486877348464275429332762712196671763790145383641631915713702377355404503281637294090459396645283721185519912752270707545832764515400123,
  1109016084281289048740551850161395679606450874222498610054089722445460527696617774288504502031224513647982256699035369039797145560556338004580743224642407858306424589511148755351161996834976023307204154148763897778831159886598100563926245892418998399862520810234019842352050303597910615782461330422477520249134106423896542375261940671469580256154542971025910258715408205631580842003895595406247968707953703082883155,
  613629500608716845839215476155488350126619225144852667397252991294417232831418349251385895840546642618583177332123038149604495671313380788701260048186467486671767599748211941381208115736257796300939680361885728450980405727688084359349942380642999697621821231319158990762490585846357023344902109558235348433205791274240521236857039548881985153308571678241313313424693468468189618518486402054440746928463416598550800,
  735399903816116662140158585664125535819440557383536411854144247324975813440302208746595087462711120163336851809486986805653311793453257739113149381560254151595317698070622171654796862476454769586365251765782210758419098066443487116970992947423009157176460080607874015343611704598586442992203905767519668921968570592456229562578851938549648987987927785814060879026230220635904381560807654536993080498156586961074807,
  54799723118838266469497941]

private def model : ClippedChartReplay 64 657 44 7 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8613817/10000000:ℚ),(-689109/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7687961/10000000:ℚ),(-1500421/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1274863/2000000:ℚ),(-304037/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 657 44 7 :=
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
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269659236924540113657360090455099641349720306146728847660604340365713183693066865752498625763552298437319263055623365451672930859419139822315869157761138859663174474089790249674507015742385452649981979250645911319150121995006324619872626259427584 (-470735773657006563/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269262255643401516453064179640163312720816999772848588605683269995612453993831108574353952603813374400311957182168361359682041031235193046412668434071759600307260709175737629554930609804644121112554773788929984252086512398450770266601277020340480 (-1882714482567205149/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269735684668135441988476716853463349230901386677391923314731578345906572239136804678088664261417167378526486123046624596807820882195703914700946414485801005934884593494580887939022446518419468772290645787479276404111253595686693043492576657572096 (-1882987166248940001/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257580259014034996842860417145217870639355693784111053274050073480836557855123140960952377878811304731510489367957994969553638548280583890951461511940523143379829998812021431795886185348593277195147166925858072787546767293710763298428214826664192 (-375197398061375697/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257013477787240324306796812757053893132874952783289989479963595245004200719409496676091756271070879457188987106402938219112630581001011209422186847807048095953514350807899063915669563112649652916684944415094844233639004338923546087180456927723649 (-1875660614082591693/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269858469902653400591877363038151460050018031314948060318373119522739948168640625516728235711968058867685144726099447566866030213239655345105647699181801474523727738265187754750060102439479318320504555168764577306427113043601539032518164895138055 (-1883057841872244309/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269369308531366354443864580209944649096822120307564160628577264832969364993757075596414830940342919407338039432081774289731870029870591274248869421905146861728298227421190116025974332729092026400629374894088502006418217915256429104619002989019399 (-29418377609092443/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252527597124452022987727633745542698127083757184236056534214185199658523668298115747440558189961122162656585380113244863085269897317385463437331367854901713720918162694547763761401022642740697797390664967903000515223633898415627681490941275787392 (-936538646904419169/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257996462930531097832658371791729309717382897105590519232464119380321159581936717842554814833043513079980621441244991919388724019069522732525714594208703907155712610384061830361753889408967937084845959021899461572294260045135640027421117736751367 (-375245333614347896169/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264309249313271659551126164036517677814086434102720279130020952187202012373238380221766382896564082710397987718674238538909910618327880296139651113791497979290409173116906131807370537808433149371291893168128199496823942537863455862674191988719878 (-1879862127718006349709/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3261741568864916498954201473424277535007815048455773327835183276637446357158115398260743008603586581964644534892484855145941817302074244015054557916096539291628167686451383027710475654513270929941247764386181174063007592867646847061914420709851398 (-187838342178682677/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249178717110194668972993791546179153960427463813544410464218678535387468383038030372953018574654614347354885013262447427800362573191166577062215389028541570570415661884003125254510877099646510626962815032636831331521553835002026373699131250999558 (-187114869916145001/50000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269263505896107492065227930251777738648186233937108133076431741522292795135858566787053391689385601648660824792520328172896506477773131669961387604321168648763539372433857926195033621652624578284939149302636461980040129162843221333726614076018816 (-1882715262824242899/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268461078081132019763052763389801413990867540223258178430207041743407095837124773327208089923268753368500391843254259046724646648510801819123766596686341758861181937862790868153220183646615004322014772658925772462601933591041947847312723013214337 (-47056327481695623/12500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3254366223963524117713521107220631971684415559093184394122071073048671159632506716296305539246018740005956847223416132642272359375020775747692766089949522079211495134983150659126109054901294708864236025267660292189186540916212689456180152007934218 (-117133505646550113/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268185215030902918308279039933193925070309657673113260670976879747455908239101184160850103983288827351899080727363775606719317274682032383115688536086750003353525043480932975404490442161633823945509864612843095551716736990544820196480862478303498 (-941047116752927907/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258267351016866955060732244241529628355840183293391768250156254134305971537075325752314816614661098288117228305013214296311968008269055064889463900028597102075197944769961216477340977392363433994993256943989519686828491322912927646735458512109698 (-469095675965310963/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255900648691028073693353511893496876863686920438959494684884973892724400584988743876799741276051439867676398849302391504020761663085714595701674992945244404895260269929665211216420213079753848163387619011534057264253152933403170526520519365369986 (-1875019753385225061/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236074193370526276832645724459325646027650743281496169656046651576728970871435285898099346673366715546262754860115376317067250394626514266750916568446388737920071187252912047214435493998746931949918953036388822067805806498986619623200216198316300 (-465900509650213491/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240055492878651868589731779254952660113357931475398287812132641175004003624706090123891329995789965538070497805758601196387551311318278356021963871344177174023758205822550225750670450162302992424997890845741357728018839451131420027692800297304332 (-932947412259193119/250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3266166109004308904609001970857230649159774254826201929456253758873349738648553565461416426271431103844966309875296945917727317532853691159279832093772070881645163946473173249861901704499729223149029313761976894380663702286748460179981886491099405 (-1880931466591093203/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256883555693524256307955152026863324456319188139766881880919980858858513622447478261849241536851789017053403804276422607418683425938486232097784283926069711039245951780449859880075309116203414347322531049195124965426945356755258849911237517410573 (-468896450868991789299/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269795540516443126519747428733878994311775051118293642606890005970024881574201241815487704402672850956543404974363142111179366718825042386475100504250670922412120226734421875893518456753843632636028448258099244200228517720825704671701748441579789 (-1883021586125525259/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258074733959323462961643689038455173252200919444130196016597192791609495617522188012400695544328415830760532183727565420486705562885246213860850330780063612690690795210801521510449595099942258601025699930384560489873516129780041436694491009286413 (-187627184993704056273/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3253513890228027258187744942817839425717708062358000832573886184648288110160114828706989349683057249373900202649300162862976339929650479505018671399963292211193559905256915055644270760602046159061168861261197454011410885708945987632158861348995348 (-1873645245814048389/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3222531299775759352011586222499867261880782406308012272626400539574725381495953142956946290552294135026111009258946814338275300149940705714260178722129949148448030093091496300552807374338640589555983421451331695101809093948679765700150432621011222 (-470332418361566710881/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2443107353185746748914081875289989669880634115538569231958130751952713735383348838855844950901886197412586077834242816207836186943835944690640690389602888169461101203602586267842643199740719968587992740682691159807271736722060639139207387891532055 (-470139868392037894641/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3169128135919285507053253279097135588006900364928948836067242976208902135240361441899153928760543184942310245278268518887793667558971135469535998849145080096267589640767363618658238201536598816624766897082227743700506806357685112242451681022566678 (-188288596231246023513/50000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267699439760694961920114621806181942132491764072978227039015568041263208445955518832501815995341348575557752750759341528706257970602958195279221745823538566236674382531858193546546282374283785292764654193702137093185159122896348701199366107332889 (-1881814501875687987/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3254065460046897063577929103173632416481956113344002604477481024269052739095372770849621068830089867189626446671534594980010013226197656583304107405516359117097726446204585594004054447863555989653512334565479729525346425071710438410028396908032131 (-936981464419825023/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269847660426131486125100446039948360369251909981234683632458683830678144650810551057174735056464446842239107352849686367037446350489347975438590378986079407402617089832911213138295411534463949592597353820623651617307024154517680279446832208818450 (-235381447964156839263/62500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3265885140755529820132928477513740347316315674525979260737719744844407689633279598163365684217499785449131714305169160917395445166617503981798391040423527023191370930414028676167691785150037587001735184375628936141391904592696229228027030297018641 (-470192430273540627/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3086442152258437153580512220975750741193377952494461659210618550952314153314644107828535636642801758238468411335164206292117826006418378264810242402262566313874403265193749892177798557230687680554898361737144803466480294364954349192888745647263872 (-1878295457263258589031/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1597210283277531721431470421296708343729310956140486245827375587569925435435727700690223489642727345853449920862936385324976569569500346885932558902947183681750795705622189728766129125138322099626791990932959834908584354047758426055674699862487170 (-187935940728775024599/50000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263045895000623643808910771002362403629498227208095217180110391793112705163484244895738928078519760104874098801422825937746654152087463640464160805976308226181503447565540869691215022171515016515662847586344598688535577351899503300282872359715102 (-469783649354908293/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792919777446527973819338165264502872507066140248903752286617623843629093527445864650117008953387495980916981738313181094071392881321526377193405291722732077484529325145078572910181953231778045981061394606603630120763159085620902592444064451723551 (-235361332332918440817/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3014104093495614487549670346664047506310091523480327753222406678332455891713606281078787190699836026363589925451669586004179204052113346878423309121700240383246824710816700051926031231992349285197010277259978324258599298595098841273790319291949342 (-936590310017553763437/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2270686982045320244614029123308128072298429123215397422756688329952910677544609497900737289682405110637059792948496560374209700902068886833649652819343982890910132582230895538401219587567088136069674931247275912342041250792413429395216945188073601 (-1876335282088266440433/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3247857252093640767941460574651863832877430331147021706945324607871476042092058156647640772435640552893379573113388505962832311098505531065927847948599287666519315153792134812280371205021616845203404638570133680363855154535818755565471274817343619 (-374229776226418273233/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2340335408627074205637394311555961798895968840052734174058298285213056592936950687093343758119783224232173821806683925330195834088397281114567660306572888717893914283240972037918554714506109299407217893253393199361708892401516980873487792515576098 (-469475202490101244887/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2046068221812398122565332719907937040075668715878308846946179860864984185459384276550233231982997839317951705807673771513390302163123535798584790614141636325964542196838308825621699483040593165118768876933162872342108776974878626781614304776200475 (-235209838855378173429/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1170368279067906547049442240162387100280806272759108059140220421885466731194267783778380833482770167740928699344988266001361406414413242958629088707616546200550178102072687559889772499794867718087363346055457521759494547700969563246487094959661340 (-469576384947853486839/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2842160303058619608271096431087033635176184388946987968052032462555808245921962034768581212323598345308677453445738854806623296271256977902107272250146865168721283474972641987963104004774366439770369751307498490566809799105906814888088697119592734 (-1871913865139799283509/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758248614250346189449729069845761675407509226390300540789580908754655473225189283859236240748295272172985403713856728096771147529527953888188702045323860099594272146401207438445621530999903201796586160800635999986122597296101293343830317756195102 (-470067335311981720359/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2019028277222089645634302977616397721540830116133774740074891985591011144002581182791903509131695329514614197744793880526035315708993632002511239268803043792268765351075681285705126610505347711923038550689459040292528225614014166439081913605411103 (-1870038540943687349139/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1051093311351032807466779334886000281916355116283122606386164533970055230383077848325250272863825120427274634025811556501240700691591015026465203507772520907534592531173199773679111949076869524623185728342762891586863103736429472209718264617812255 (-934756131263551413819/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2521639372230361927503819994686177789806039752013259178510710927964474577817034950366707198104381111144490788746471812334075622727018691000752522302149624912489322436473455254061645116142857175260865465969837677743616921614944601163429704339800350 (-1882614166495662460617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2684192462497489267842611368485036303430012989272425946313623677523220343121360305639300012962193303136258847440781217299842713312374776331388873473358177692142325214713589509016838040853506677312082507802939245249345908181527719727770961045745794 (-469184208535714251279/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1931892956743176761801781964664841298910881030355811729090955826568855656449969299654804288260387987093324222456309413183149515005575231926695737855011097001181643821669869680640041087423304052556211471643223133114859991223259918962984761401573506 (-117424860667820961003/31250000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2791064324289784874011649701833349726964270421852558219882495661784296575092845056934696803290956295511854703043314631408075146057483387575319249934952606490140069809637501284674785253121548073797517814394817070383190941740281897178836962063057165 (-938946322821548648139/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3246197541626207304876883376393655965181110061886041984348888054366368495078705410388502057673137181704214428634692572697948033516834512194354510938741805950258739025817275874837911802387633821198939992136369740761258538552138123970573543692730637 (-93471596269904671467/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110627613638983089141890151612152611809843662505446539674109399850226036082008013880885714985612092083628643559028367587510594075857389000784731552852260837842013202624122482857510583932996951966576461882150838672188686516798481867400583247470868 (-374094682527522393783/100000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2853524735500619887254719252344122846817232137856413132974934551200540105317752405369176450215602464735854103315317205646993793952646452039718343877572019858223724966836409043131586895419114194897434708417720554372196386819758930753210899050504471 (-941098187847360813351/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3111714656273130902103496085697737523827263601001365607275008006755607287322526044030249382677947699278975797178505661303767660403473580902100124577183270748978421378736628626277786151859635086125905410381634699715747394913703723881854827985666327 (-235289467288378491183/62500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3234799769112042445880439461305493661322064835420687308380343896212750376738477359824457312169222724035627413282737642302640337679144978530664380490037150005935998279199735967449079838312168695356923915537954747348153066395099873186877657966256409 (-234754908013513383303/62500000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235675935789750542842531662909216129678230965928089159405039100554103907660096011541744724329180010025828170377841777922262417175666225261515162215566556236573990001812867752174252038778021707898223331294444749563119061458581105237723446700724497 (-465843173002243549203/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3192448865224998141960965450856896948370311911969673885703629170477215045733563037823560214178961785140955485034422218167942084036071593547115032047657407165237678588583399167202773165901793258720864170528626513298952848790990633766894740407869570 (-75290379514725171699/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269280462448434882315752558437204791198933753467229091825748761920447969219163947923461132318059325963018835423666850821885100976522630652702088770389272532493266956406495497939405087996209447481968464072864473065587492595226764984594607090860162 (-470681244919650992043/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3251031305104486002793464963092338296558491825758128583320938148373824452790825587411862021757973097050681849236898760150177174905488840663887871417234212466213459135821974192725329705479481210685242385950092562544463158295762317569276790703444241 (-376061484067610842107/100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3253070050517339004343302493930346883602792775026688003256369183135928928434331381431875971391848903579334691278079684697987608066187394026057760012875202808534744588210806961071715289963324126703285142352784761860076790036221280585508221111230592 (-1873389653958125239191/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1840815302965480959174448162935035407783287275952810611776696970420939965880509019398695317778562206124172649043009910739694314657270779337461136718991787293738386631595050845191085627304391043064542165522208482820323442161854833298906667424903298 (-37369858197295652271/10000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256864958184520152396882649188766373235482512295177329303307376369278679362219860859890184270803883393274781027206783911110894814749437183073788504214292149226670880967550483914533991782335554194029059991349997038023666008679388935452494034891026 (-468893767294999251243/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2280960100156426668440008019002525571400683528584101325068977558492705710220779470412852480288747671464176159013082940920103957727682541301959206567242146218906844539182699035802389022133742720142071189553009685737007142856531418866656378510151810 (-940643177318508708999/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2177011850129772531311686047690137664339447330149578575311830108518977500605902555685977224309326804181405789516739525436208180767378467801289668271861068748833569316961165651104440938400394979559387352663827049372393143066627714130454122291171458 (-93898304334682400253/25000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2875857765168461944151063811013341421733392478301450981143663689363738053183889738636540063246219848667777959311578571419017037436663766335372077968399301552008472384387231641509912237482950804976922389386493039958982038533216663873551512890814733 (-376532656214601602697/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3240598831867206408538092427170270735985916174665414062300884762611611954909303840850280770527583229223985864992575055363580575012773286236073665145058093668705243230556793681763493239621077406574535182921312959418594892356335388860722693573345549 (-5831899121229159549/1562500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2899310995214097476365239108046540271347083101657665590104365410069598294769614335626237759163163206400331956757918988742918366116896572003837147592513359151185432417470388292875986684560347832919578388824554924316242863178085295706224233197670529 (-937257906946613666673/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2221275718798043072321572808081194343182374185069244138490615481453991010871715192358502611846029054265809148043683033891718470913747030098774463477848503966736233595811713432491450633548479437271061206675750302780323741433254550844623939302228247 (-58740558292131076989/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2745472244449733644985502659907389716473688653357714421834571078703679192308443953591801071203268443487567398016638627686867017772733996545791871627466598511948851592824236575068113938601040221344774372316008732348107912236701803503179848072802582 (-375901558190403866889/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2891636058507989961857818999493837537936933174189622591850505871333608093495474492585008650647508775195164877427876462151605960396127637593331934220741448146949122926110777395778874809459396174796945678669642482089876294270596456309012956984115478 (-187651384160278288659/50000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2997749485752408244241692111849572875447902634046128073181060457744003028721097039462602624426398256217061585918321277488867860818474063323465370152651889018946925816043377030715050494777080670612681669530819714150048165684300026086450425685029145 (-188275510019555303229/50000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256041354214334544164140865919507080901457060380464739445833767586099156765688889592974024082982086110382900065566762754809661114777111079756342101911838180312056342020926321967484350211460109226481424491485938771002806999068209725136403728617753 (-468775193033795831307/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595758103409940013270649228009009019810238879347726026324136757266636742763368310035945211352178362198775978585424508799930465844850955653582462620997102836193766717070934363747665434938722517668983624561578879276254951644402630300416251540811906 (-1876318240084074222231/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1857838405202515248327574521229448584162698331341222126021849929731541955372572450038355730915631474095334138663251190734897742315253481926644529789337720028101072209964428279807870758827512068122806273835052709715598667264568990268816361832820866 (-1873255263606431311983/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2447940830147780308853435327535993989225814320997145245806678663748293135820284497870912181127698997292081862532042427128885630722215878843236086212015653925217763324694015122760325568607881858469295448802232685381018704697350393945708709534429314 (-929498741706453462951/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2691068982616053384298695996800994419563742295184981113715144382884926077838467369818585478887365086139165202278865241825204108305499176467844229430608000494971646054692518748854768292342877451300442100577809783096508756953628776384161595804205330 (-235157480311167804081/62500000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266832623931352006798590979684483893380928807278304657076399198348408629631212340361306271117233048333893508310763312389755422130493054469100306571494177607414744363941475982522435112019752737139518839729094058204437134209248727722622338882330893 (-940657633392944027067/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2787175751857366917271840767789430935321542597275252643446346979052971614666803710165458243535499779993006304906872666234029241697070286065147137947515414538682128274380630943546419364058483693884818249186900636170949390604458715541275339153657986 (-1861803500689925008947/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3235152158046660999122424628568959043656821880026661499070304387991180893685989461020591965822756162616449060007085855974239626439206705471387440477814933654288296835428652805052095258528639119602094296780781059095500894478526727910271876805415042 (-1863071019602208063/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2782053544661003230724283100736953945964601519507866136520938801095276076627704757665763272825339226409286407046756241097871410224711413045439970123767924809497470239440528400727006535607889737657201939881145629897528000990548522665676653117673602 (-186525705837751599531/50000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2845160570943307569839803735047607025698726807907883575009823808007928008516274769007041556230628050249138154801309293545369723832437323731463337838574057584434686912724485767408546587561419570496170377137334483434183820590310596355263433313046823 (-376022861105580034371/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1965509985928923463841359305627138416239901361455667357982754070197776346961434511553505466181197169445892218215039726347174902111120228343167167190791575351906542233789815893020746189776093423017402246450449721762202397186473244500205573585477928 (-231874810182440942421/62500000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2892479458146023822825008073691945082460723987807486657017475815834840954658201122978898836454498348950036825260482383058573474460291610885617574218762240126634251375378484227497651419448373902567288750100524050131476746815884771762712675850125442 (-1882983271115928961803/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3003568630691664967094752580163337642482419899146684514129671087245731889670508683560818224311765799421771271112221604019841926512325122890565404620379875871706054349073509116170999961664974157167869956036205044429041718793492895897057696360784000 (-234977876917475541939/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2552976305137102035800912709743998323208365119287491036426988770226100948478645590016728294239756236290135016825240156659653157702951575804779686476606389916477592151670774557225667035057756961837313022865934093623728227425215700134522820442243201 (-939712742651678196963/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2173597566270824128006633889855938919625099592659752422230723663244763701002603958590839744208211258946294079655480734510508598037410754294962292171001058630576390785397878432402584283481742918367067031198259276519199943527281667220327928957808770 (-1877585747904878985927/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1776814085528954660215732905006152743580988170505135891877048291777328562273222532974447605116982508319525082378638854119921454803371851841233119677301327225884564922602760963482812864694077049498788663331415550014604045158118962906597055319318657 (-372650638291039121163/100000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1861460725902383408555442795212798358355061322939907009539991452595730477991045745901573278320526263919694518956510450224500844150981689017547924990099612417673458435493427295827237263534229953445368818562931905842583668395936125359921849502978178 (-375761429609343763503/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2079441581955098754992403691640115607255152503144686893005424049528282821355366268640538797745250443581199112166016813924150498671196970481842281374523071091683991208115432722130436765001608752175305283844568864738552569608544611405653259226546473 (-1882278435937628150559/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1581976839648578056611544186241719426946974690023074819323984146339109802076170014921822139195387990816225624545103930661194212880131540202608805554807646021839342888930756413015186437151768993147005021166211697872701777502762310757315563901133098 (-93911057659729379679/25000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2103649287415041985084749589782136818238290256633146369584190996511132552139058272839242929582342806506894890977099177720077404809698618628024949039039265087375870208646654610360958120313398305998299724950759324301070009508164878964175872361001090 (-187708874951201212239/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900439854522488450546042208054274352010378822109188253279963350719815837032003795040751799143433965437075446541979758075320040666634533850379303407403851446703964233016302129672209483651252044088049490779476317164154830878192905175328015852830849 (-234027046735374803121/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1971712932402041313033813336500935071966741682352639894273751813211658334887642810673640253496558520670443087020139402701890894856332415062289887300655186284848100124957070119163665365205514827151966026277575467507517492055861260863095065420562562 (-941145513724729505457/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1163178284130202805782690361273535650290015597311296918147342429061251322062242837032486228783216441673051884196580932184306020033240941890811596709189479689379640842561169693848172467582523748217405211029530567718633476662873508572458875941654658 (-231293974138963344651/62500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2752773277455903738163917369115110703973640219514807654040785194985366685474776122527947496189573171182080495850402877688931443921165345104012225902391232105588585862099016345662662941663961393146661902059589451835340103223589673219919858504016164 (-373508342125625454309/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2004090336029624432859667812146686732355614045684154607012531020697073504530871139978977622352006463664006016039864985280970037852651287998416274229804067402627746000441599239058310358083640713361632969066970803459680246339980351239644819082883202 (-933922085577821289279/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2418201459730205332624401719495760055787450352310703565145773428876577896318284179391247702113234558883381678279760664948843634606096948790546084556767316339911045894495568207529162508419989281429085366225734325879042188492946673245113500986429732 (-931140460726089358929/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2320348920960183264767156878122308160301352952538096024226914497547721578668542708295177481095870064069811859796505370805564410494367133295159022320039683231632256427971685727033743406747124915020847238142303518531265728688265102311687437269201188 (-465622013762203903389/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2969782635062066876161308881307090771403716184650119923205122260225315952377960424527426842855416664724809893164895738899521098452072950776256351246161963689273764450162679151262483084294609674940913746779983778902416073784994185334703277994549378 (-13927937316831402297/3906250000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤657) (j : Fin n) :
    Fin 657 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough657 : ∀ j : Fin 17,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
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
  by_cases h640 : j.val<640
  · let offset : Fin 64 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h657 : j.val<657
  · let offset : Fin 17 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough657 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 657 44 7 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269659236924540113657360090455099641349720306146728847660604340365713183693066865752498625763552298437319263055623365451672930859419139822315869157761138859663174474089790249674507015742385452649981979250645911319150121995006324619872626259427584 (-470735773657006563/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269262255643401516453064179640163312720816999772848588605683269995612453993831108574353952603813374400311957182168361359682041031235193046412668434071759600307260709175737629554930609804644121112554773788929984252086512398450770266601277020340480 (-1882714482567205149/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269735684668135441988476716853463349230901386677391923314731578345906572239136804678088664261417167378526486123046624596807820882195703914700946414485801005934884593494580887939022446518419468772290645787479276404111253595686693043492576657572096 (-1882987166248940001/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257580259014034996842860417145217870639355693784111053274050073480836557855123140960952377878811304731510489367957994969553638548280583890951461511940523143379829998812021431795886185348593277195147166925858072787546767293710763298428214826664192 (-375197398061375697/100000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3257013477787240324306796812757053893132874952783289989479963595245004200719409496676091756271070879457188987106402938219112630581001011209422186847807048095953514350807899063915669563112649652916684944415094844233639004338923546087180456927723649 (-1875660614082591693/500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 657 44 7 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 657 44 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269858469902653400591877363038151460050018031314948060318373119522739948168640625516728235711968058867685144726099447566866030213239655345105647699181801474523727738265187754750060102439479318320504555168764577306427113043601539032518164895138055 (-1883057841872244309/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269369308531366354443864580209944649096822120307564160628577264832969364993757075596414830940342919407338039432081774289731870029870591274248869421905146861728298227421190116025974332729092026400629374894088502006418217915256429104619002989019399 (-29418377609092443/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252527597124452022987727633745542698127083757184236056534214185199658523668298115747440558189961122162656585380113244863085269897317385463437331367854901713720918162694547763761401022642740697797390664967903000515223633898415627681490941275787392 (-936538646904419169/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257996462930531097832658371791729309717382897105590519232464119380321159581936717842554814833043513079980621441244991919388724019069522732525714594208703907155712610384061830361753889408967937084845959021899461572294260045135640027421117736751367 (-375245333614347896169/100000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3264309249313271659551126164036517677814086434102720279130020952187202012373238380221766382896564082710397987718674238538909910618327880296139651113791497979290409173116906131807370537808433149371291893168128199496823942537863455862674191988719878 (-1879862127718006349709/500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 657 44 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3261741568864916498954201473424277535007815048455773327835183276637446357158115398260743008603586581964644534892484855145941817302074244015054557916096539291628167686451383027710475654513270929941247764386181174063007592867646847061914420709851398 (-187838342178682677/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249178717110194668972993791546179153960427463813544410464218678535387468383038030372953018574654614347354885013262447427800362573191166577062215389028541570570415661884003125254510877099646510626962815032636831331521553835002026373699131250999558 (-187114869916145001/50000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 657 44 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269263505896107492065227930251777738648186233937108133076431741522292795135858566787053391689385601648660824792520328172896506477773131669961387604321168648763539372433857926195033621652624578284939149302636461980040129162843221333726614076018816 (-1882715262824242899/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268461078081132019763052763389801413990867540223258178430207041743407095837124773327208089923268753368500391843254259046724646648510801819123766596686341758861181937862790868153220183646615004322014772658925772462601933591041947847312723013214337 (-47056327481695623/12500000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3254366223963524117713521107220631971684415559093184394122071073048671159632506716296305539246018740005956847223416132642272359375020775747692766089949522079211495134983150659126109054901294708864236025267660292189186540916212689456180152007934218 (-117133505646550113/31250000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 657 44 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3268185215030902918308279039933193925070309657673113260670976879747455908239101184160850103983288827351899080727363775606719317274682032383115688536086750003353525043480932975404490442161633823945509864612843095551716736990544820196480862478303498 (-941047116752927907/250000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 657 44 7 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 657 44 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258267351016866955060732244241529628355840183293391768250156254134305971537075325752314816614661098288117228305013214296311968008269055064889463900028597102075197944769961216477340977392363433994993256943989519686828491322912927646735458512109698 (-469095675965310963/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255900648691028073693353511893496876863686920438959494684884973892724400584988743876799741276051439867676398849302391504020761663085714595701674992945244404895260269929665211216420213079753848163387619011534057264253152933403170526520519365369986 (-1875019753385225061/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236074193370526276832645724459325646027650743281496169656046651576728970871435285898099346673366715546262754860115376317067250394626514266750916568446388737920071187252912047214435493998746931949918953036388822067805806498986619623200216198316300 (-465900509650213491/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240055492878651868589731779254952660113357931475398287812132641175004003624706090123891329995789965538070497805758601196387551311318278356021963871344177174023758205822550225750670450162302992424997890845741357728018839451131420027692800297304332 (-932947412259193119/250000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 657 44 7 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 657 44 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3266166109004308904609001970857230649159774254826201929456253758873349738648553565461416426271431103844966309875296945917727317532853691159279832093772070881645163946473173249861901704499729223149029313761976894380663702286748460179981886491099405 (-1880931466591093203/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256883555693524256307955152026863324456319188139766881880919980858858513622447478261849241536851789017053403804276422607418683425938486232097784283926069711039245951780449859880075309116203414347322531049195124965426945356755258849911237517410573 (-468896450868991789299/125000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 657 44 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269795540516443126519747428733878994311775051118293642606890005970024881574201241815487704402672850956543404974363142111179366718825042386475100504250670922412120226734421875893518456753843632636028448258099244200228517720825704671701748441579789 (-1883021586125525259/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258074733959323462961643689038455173252200919444130196016597192791609495617522188012400695544328415830760532183727565420486705562885246213860850330780063612690690795210801521510449595099942258601025699930384560489873516129780041436694491009286413 (-187627184993704056273/50000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 657 44 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3253513890228027258187744942817839425717708062358000832573886184648288110160114828706989349683057249373900202649300162862976339929650479505018671399963292211193559905256915055644270760602046159061168861261197454011410885708945987632158861348995348 (-1873645245814048389/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3222531299775759352011586222499867261880782406308012272626400539574725381495953142956946290552294135026111009258946814338275300149940705714260178722129949148448030093091496300552807374338640589555983421451331695101809093948679765700150432621011222 (-470332418361566710881/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2443107353185746748914081875289989669880634115538569231958130751952713735383348838855844950901886197412586077834242816207836186943835944690640690389602888169461101203602586267842643199740719968587992740682691159807271736722060639139207387891532055 (-470139868392037894641/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3169128135919285507053253279097135588006900364928948836067242976208902135240361441899153928760543184942310245278268518887793667558971135469535998849145080096267589640767363618658238201536598816624766897082227743700506806357685112242451681022566678 (-188288596231246023513/50000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 657 44 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3267699439760694961920114621806181942132491764072978227039015568041263208445955518832501815995341348575557752750759341528706257970602958195279221745823538566236674382531858193546546282374283785292764654193702137093185159122896348701199366107332889 (-1881814501875687987/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3254065460046897063577929103173632416481956113344002604477481024269052739095372770849621068830089867189626446671534594980010013226197656583304107405516359117097726446204585594004054447863555989653512334565479729525346425071710438410028396908032131 (-936981464419825023/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269847660426131486125100446039948360369251909981234683632458683830678144650810551057174735056464446842239107352849686367037446350489347975438590378986079407402617089832911213138295411534463949592597353820623651617307024154517680279446832208818450 (-235381447964156839263/62500000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 657 44 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3265885140755529820132928477513740347316315674525979260737719744844407689633279598163365684217499785449131714305169160917395445166617503981798391040423527023191370930414028676167691785150037587001735184375628936141391904592696229228027030297018641 (-470192430273540627/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3086442152258437153580512220975750741193377952494461659210618550952314153314644107828535636642801758238468411335164206292117826006418378264810242402262566313874403265193749892177798557230687680554898361737144803466480294364954349192888745647263872 (-1878295457263258589031/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1597210283277531721431470421296708343729310956140486245827375587569925435435727700690223489642727345853449920862936385324976569569500346885932558902947183681750795705622189728766129125138322099626791990932959834908584354047758426055674699862487170 (-187935940728775024599/50000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 657 44 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263045895000623643808910771002362403629498227208095217180110391793112705163484244895738928078519760104874098801422825937746654152087463640464160805976308226181503447565540869691215022171515016515662847586344598688535577351899503300282872359715102 (-469783649354908293/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792919777446527973819338165264502872507066140248903752286617623843629093527445864650117008953387495980916981738313181094071392881321526377193405291722732077484529325145078572910181953231778045981061394606603630120763159085620902592444064451723551 (-235361332332918440817/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3014104093495614487549670346664047506310091523480327753222406678332455891713606281078787190699836026363589925451669586004179204052113346878423309121700240383246824710816700051926031231992349285197010277259978324258599298595098841273790319291949342 (-936590310017553763437/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2270686982045320244614029123308128072298429123215397422756688329952910677544609497900737289682405110637059792948496560374209700902068886833649652819343982890910132582230895538401219587567088136069674931247275912342041250792413429395216945188073601 (-1876335282088266440433/500000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 657 44 7 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 657 44 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3247857252093640767941460574651863832877430331147021706945324607871476042092058156647640772435640552893379573113388505962832311098505531065927847948599287666519315153792134812280371205021616845203404638570133680363855154535818755565471274817343619 (-374229776226418273233/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2340335408627074205637394311555961798895968840052734174058298285213056592936950687093343758119783224232173821806683925330195834088397281114567660306572888717893914283240972037918554714506109299407217893253393199361708892401516980873487792515576098 (-469475202490101244887/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2046068221812398122565332719907937040075668715878308846946179860864984185459384276550233231982997839317951705807673771513390302163123535798584790614141636325964542196838308825621699483040593165118768876933162872342108776974878626781614304776200475 (-235209838855378173429/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1170368279067906547049442240162387100280806272759108059140220421885466731194267783778380833482770167740928699344988266001361406414413242958629088707616546200550178102072687559889772499794867718087363346055457521759494547700969563246487094959661340 (-469576384947853486839/125000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 657 44 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2842160303058619608271096431087033635176184388946987968052032462555808245921962034768581212323598345308677453445738854806623296271256977902107272250146865168721283474972641987963104004774366439770369751307498490566809799105906814888088697119592734 (-1871913865139799283509/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758248614250346189449729069845761675407509226390300540789580908754655473225189283859236240748295272172985403713856728096771147529527953888188702045323860099594272146401207438445621530999903201796586160800635999986122597296101293343830317756195102 (-470067335311981720359/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2019028277222089645634302977616397721540830116133774740074891985591011144002581182791903509131695329514614197744793880526035315708993632002511239268803043792268765351075681285705126610505347711923038550689459040292528225614014166439081913605411103 (-1870038540943687349139/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1051093311351032807466779334886000281916355116283122606386164533970055230383077848325250272863825120427274634025811556501240700691591015026465203507772520907534592531173199773679111949076869524623185728342762891586863103736429472209718264617812255 (-934756131263551413819/250000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 657 44 7 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2521639372230361927503819994686177789806039752013259178510710927964474577817034950366707198104381111144490788746471812334075622727018691000752522302149624912489322436473455254061645116142857175260865465969837677743616921614944601163429704339800350 (-1882614166495662460617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2684192462497489267842611368485036303430012989272425946313623677523220343121360305639300012962193303136258847440781217299842713312374776331388873473358177692142325214713589509016838040853506677312082507802939245249345908181527719727770961045745794 (-469184208535714251279/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1931892956743176761801781964664841298910881030355811729090955826568855656449969299654804288260387987093324222456309413183149515005575231926695737855011097001181643821669869680640041087423304052556211471643223133114859991223259918962984761401573506 (-117424860667820961003/31250000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 657 44 7 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 657 44 7 :=
  .split 0 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree23 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree22 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 2791064324289784874011649701833349726964270421852558219882495661784296575092845056934696803290956295511854703043314631408075146057483387575319249934952606490140069809637501284674785253121548073797517814394817070383190941740281897178836962063057165 (-938946322821548648139/250000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 657 44 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3246197541626207304876883376393655965181110061886041984348888054366368495078705410388502057673137181704214428634692572697948033516834512194354510938741805950258739025817275874837911802387633821198939992136369740761258538552138123970573543692730637 (-93471596269904671467/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110627613638983089141890151612152611809843662505446539674109399850226036082008013880885714985612092083628643559028367587510594075857389000784731552852260837842013202624122482857510583932996951966576461882150838672188686516798481867400583247470868 (-374094682527522393783/100000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2853524735500619887254719252344122846817232137856413132974934551200540105317752405369176450215602464735854103315317205646993793952646452039718343877572019858223724966836409043131586895419114194897434708417720554372196386819758930753210899050504471 (-941098187847360813351/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3111714656273130902103496085697737523827263601001365607275008006755607287322526044030249382677947699278975797178505661303767660403473580902100124577183270748978421378736628626277786151859635086125905410381634699715747394913703723881854827985666327 (-235289467288378491183/62500000000000000000:ℚ) true))))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3234799769112042445880439461305493661322064835420687308380343896212750376738477359824457312169222724035627413282737642302640337679144978530664380490037150005935998279199735967449079838312168695356923915537954747348153066395099873186877657966256409 (-234754908013513383303/62500000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 657 44 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235675935789750542842531662909216129678230965928089159405039100554103907660096011541744724329180010025828170377841777922262417175666225261515162215566556236573990001812867752174252038778021707898223331294444749563119061458581105237723446700724497 (-465843173002243549203/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3192448865224998141960965450856896948370311911969673885703629170477215045733563037823560214178961785140955485034422218167942084036071593547115032047657407165237678588583399167202773165901793258720864170528626513298952848790990633766894740407869570 (-75290379514725171699/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269280462448434882315752558437204791198933753467229091825748761920447969219163947923461132318059325963018835423666850821885100976522630652702088770389272532493266956406495497939405087996209447481968464072864473065587492595226764984594607090860162 (-470681244919650992043/125000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 657 44 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3251031305104486002793464963092338296558491825758128583320938148373824452790825587411862021757973097050681849236898760150177174905488840663887871417234212466213459135821974192725329705479481210685242385950092562544463158295762317569276790703444241 (-376061484067610842107/100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3253070050517339004343302493930346883602792775026688003256369183135928928434331381431875971391848903579334691278079684697987608066187394026057760012875202808534744588210806961071715289963324126703285142352784761860076790036221280585508221111230592 (-1873389653958125239191/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1840815302965480959174448162935035407783287275952810611776696970420939965880509019398695317778562206124172649043009910739694314657270779337461136718991787293738386631595050845191085627304391043064542165522208482820323442161854833298906667424903298 (-37369858197295652271/10000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 657 44 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256864958184520152396882649188766373235482512295177329303307376369278679362219860859890184270803883393274781027206783911110894814749437183073788504214292149226670880967550483914533991782335554194029059991349997038023666008679388935452494034891026 (-468893767294999251243/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2280960100156426668440008019002525571400683528584101325068977558492705710220779470412852480288747671464176159013082940920103957727682541301959206567242146218906844539182699035802389022133742720142071189553009685737007142856531418866656378510151810 (-940643177318508708999/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2177011850129772531311686047690137664339447330149578575311830108518977500605902555685977224309326804181405789516739525436208180767378467801289668271861068748833569316961165651104440938400394979559387352663827049372393143066627714130454122291171458 (-93898304334682400253/25000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 657 44 7 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 657 44 7 :=
  .split 2 true packedTree34 packedTree45

private theorem packedTree46OK : packedTree46.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 2875857765168461944151063811013341421733392478301450981143663689363738053183889738636540063246219848667777959311578571419017037436663766335372077968399301552008472384387231641509912237482950804976922389386493039958982038533216663873551512890814733 (-376532656214601602697/100000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3240598831867206408538092427170270735985916174665414062300884762611611954909303840850280770527583229223985864992575055363580575012773286236073665145058093668705243230556793681763493239621077406574535182921312959418594892356335388860722693573345549 (-5831899121229159549/1562500000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 657 44 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2899310995214097476365239108046540271347083101657665590104365410069598294769614335626237759163163206400331956757918988742918366116896572003837147592513359151185432417470388292875986684560347832919578388824554924316242863178085295706224233197670529 (-937257906946613666673/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2221275718798043072321572808081194343182374185069244138490615481453991010871715192358502611846029054265809148043683033891718470913747030098774463477848503966736233595811713432491450633548479437271061206675750302780323741433254550844623939302228247 (-58740558292131076989/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2745472244449733644985502659907389716473688653357714421834571078703679192308443953591801071203268443487567398016638627686867017772733996545791871627466598511948851592824236575068113938601040221344774372316008732348107912236701803503179848072802582 (-375901558190403866889/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2891636058507989961857818999493837537936933174189622591850505871333608093495474492585008650647508775195164877427876462151605960396127637593331934220741448146949122926110777395778874809459396174796945678669642482089876294270596456309012956984115478 (-187651384160278288659/50000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 2997749485752408244241692111849572875447902634046128073181060457744003028721097039462602624426398256217061585918321277488867860818474063323465370152651889018946925816043377030715050494777080670612681669530819714150048165684300026086450425685029145 (-188275510019555303229/50000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 3256041354214334544164140865919507080901457060380464739445833767586099156765688889592974024082982086110382900065566762754809661114777111079756342101911838180312056342020926321967484350211460109226481424491485938771002806999068209725136403728617753 (-468775193033795831307/125000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 657 44 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595758103409940013270649228009009019810238879347726026324136757266636742763368310035945211352178362198775978585424508799930465844850955653582462620997102836193766717070934363747665434938722517668983624561578879276254951644402630300416251540811906 (-1876318240084074222231/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1857838405202515248327574521229448584162698331341222126021849929731541955372572450038355730915631474095334138663251190734897742315253481926644529789337720028101072209964428279807870758827512068122806273835052709715598667264568990268816361832820866 (-1873255263606431311983/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2447940830147780308853435327535993989225814320997145245806678663748293135820284497870912181127698997292081862532042427128885630722215878843236086212015653925217763324694015122760325568607881858469295448802232685381018704697350393945708709534429314 (-929498741706453462951/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2691068982616053384298695996800994419563742295184981113715144382884926077838467369818585478887365086139165202278865241825204108305499176467844229430608000494971646054692518748854768292342877451300442100577809783096508756953628776384161595804205330 (-235157480311167804081/62500000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 657 44 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3266832623931352006798590979684483893380928807278304657076399198348408629631212340361306271117233048333893508310763312389755422130493054469100306571494177607414744363941475982522435112019752737139518839729094058204437134209248727722622338882330893 (-940657633392944027067/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2787175751857366917271840767789430935321542597275252643446346979052971614666803710165458243535499779993006304906872666234029241697070286065147137947515414538682128274380630943546419364058483693884818249186900636170949390604458715541275339153657986 (-1861803500689925008947/500000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 657 44 7 :=
  .split 2 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 657 44 7 :=
  .split 1 true packedTree46 packedTree59

private theorem packedTree60OK : packedTree60.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 657 44 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3235152158046660999122424628568959043656821880026661499070304387991180893685989461020591965822756162616449060007085855974239626439206705471387440477814933654288296835428652805052095258528639119602094296780781059095500894478526727910271876805415042 (-1863071019602208063/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2782053544661003230724283100736953945964601519507866136520938801095276076627704757665763272825339226409286407046756241097871410224711413045439970123767924809497470239440528400727006535607889737657201939881145629897528000990548522665676653117673602 (-186525705837751599531/50000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2845160570943307569839803735047607025698726807907883575009823808007928008516274769007041556230628050249138154801309293545369723832437323731463337838574057584434686912724485767408546587561419570496170377137334483434183820590310596355263433313046823 (-376022861105580034371/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1965509985928923463841359305627138416239901361455667357982754070197776346961434511553505466181197169445892218215039726347174902111120228343167167190791575351906542233789815893020746189776093423017402246450449721762202397186473244500205573585477928 (-231874810182440942421/62500000000000000000:ℚ) true))))

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 2892479458146023822825008073691945082460723987807486657017475815834840954658201122978898836454498348950036825260482383058573474460291610885617574218762240126634251375378484227497651419448373902567288750100524050131476746815884771762712675850125442 (-1882983271115928961803/500000000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 657 44 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3003568630691664967094752580163337642482419899146684514129671087245731889670508683560818224311765799421771271112221604019841926512325122890565404620379875871706054349073509116170999961664974157167869956036205044429041718793492895897057696360784000 (-234977876917475541939/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2552976305137102035800912709743998323208365119287491036426988770226100948478645590016728294239756236290135016825240156659653157702951575804779686476606389916477592151670774557225667035057756961837313022865934093623728227425215700134522820442243201 (-939712742651678196963/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2173597566270824128006633889855938919625099592659752422230723663244763701002603958590839744208211258946294079655480734510508598037410754294962292171001058630576390785397878432402584283481742918367067031198259276519199943527281667220327928957808770 (-1877585747904878985927/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1776814085528954660215732905006152743580988170505135891877048291777328562273222532974447605116982508319525082378638854119921454803371851841233119677301327225884564922602760963482812864694077049498788663331415550014604045158118962906597055319318657 (-372650638291039121163/100000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 1861460725902383408555442795212798358355061322939907009539991452595730477991045745901573278320526263919694518956510450224500844150981689017547924990099612417673458435493427295827237263534229953445368818562931905842583668395936125359921849502978178 (-375761429609343763503/100000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 657 44 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2079441581955098754992403691640115607255152503144686893005424049528282821355366268640538797745250443581199112166016813924150498671196970481842281374523071091683991208115432722130436765001608752175305283844568864738552569608544611405653259226546473 (-1882278435937628150559/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1581976839648578056611544186241719426946974690023074819323984146339109802076170014921822139195387990816225624545103930661194212880131540202608805554807646021839342888930756413015186437151768993147005021166211697872701777502762310757315563901133098 (-93911057659729379679/25000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2103649287415041985084749589782136818238290256633146369584190996511132552139058272839242929582342806506894890977099177720077404809698618628024949039039265087375870208646654610360958120313398305998299724950759324301070009508164878964175872361001090 (-187708874951201212239/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900439854522488450546042208054274352010378822109188253279963350719815837032003795040751799143433965437075446541979758075320040666634533850379303407403851446703964233016302129672209483651252044088049490779476317164154830878192905175328015852830849 (-234027046735374803121/62500000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 1971712932402041313033813336500935071966741682352639894273751813211658334887642810673640253496558520670443087020139402701890894856332415062289887300655186284848100124957070119163665365205514827151966026277575467507517492055861260863095065420562562 (-941145513724729505457/250000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 657 44 7 :=
  .split 1 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 657 44 7 :=
  .leaf (decodeClippedLeaf 16 1163178284130202805782690361273535650290015597311296918147342429061251322062242837032486228783216441673051884196580932184306020033240941890811596709189479689379640842561169693848172467582523748217405211029530567718633476662873508572458875941654658 (-231293974138963344651/62500000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 657 44 7 :=
  .split 0 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 657 44 7 :=
  .split 0 false packedTree65 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 657 44 7 :=
  .split 2 false packedTree64 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 657 44 7 :=
  .split 1 false packedTree61 packedTree72

private theorem packedTree73OK : packedTree73.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 657 44 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2752773277455903738163917369115110703973640219514807654040785194985366685474776122527947496189573171182080495850402877688931443921165345104012225902391232105588585862099016345662662941663961393146661902059589451835340103223589673219919858504016164 (-373508342125625454309/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2004090336029624432859667812146686732355614045684154607012531020697073504530871139978977622352006463664006016039864985280970037852651287998416274229804067402627746000441599239058310358083640713361632969066970803459680246339980351239644819082883202 (-933922085577821289279/250000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 657 44 7 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 657 44 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2418201459730205332624401719495760055787450352310703565145773428876577896318284179391247702113234558883381678279760664948843634606096948790546084556767316339911045894495568207529162508419989281429085366225734325879042188492946673245113500986429732 (-931140460726089358929/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2320348920960183264767156878122308160301352952538096024226914497547721578668542708295177481095870064069811859796505370805564410494367133295159022320039683231632256427971685727033743406747124915020847238142303518531265728688265102311687437269201188 (-465622013762203903389/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2969782635062066876161308881307090771403716184650119923205122260225315952377960424527426842855416664724809893164895738899521098452072950776256351246161963689273764450162679151262483084294609674940913746779983778902416073784994185334703277994549378 (-13927937316831402297/3906250000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 657 44 7 :=
  .split 1 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 657 44 7 :=
  .split 0 true packedTree60 packedTree77

private theorem packedTree78OK : packedTree78.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree77OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree78 from rfl]
  exact packedTree78OK

private theorem numeric310Clipped331B0S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ))
    (hk : (112769/100000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(31/10:ℚ), (497/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient15 (112769/100000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (39033/200000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S0Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8613817/10000000:ℚ),(-689109/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8613817/10000000:ℚ),(-689109/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8613817/10000000:ℚ) (689109/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell15Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7687961/10000000:ℚ),(-1500421/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7687961/10000000:ℚ),(-1500421/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7687961/10000000:ℚ) (1500421/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell15Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1274863/2000000:ℚ),(-304037/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1274863/2000000:ℚ),(-304037/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1274863/2000000:ℚ) (304037/1000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell15Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩

private theorem physical310Clipped331B0S0Grouped4Support16Ordered (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ))
    (hk : (112769/100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((1204569/500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S0Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ))
    (hk : (112769/100000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S0Grouped4Support16Ordered

#print axioms solution
