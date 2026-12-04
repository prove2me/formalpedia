-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:18:52.205849+00:00
-- url     : https://prove2.me/submissions/64448cad-da9f-4bc2-bad1-727adcb4390a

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

































private theorem receiver310Coefficient16 (K : ℝ) (hk : (1740731983/1540700000 : ℝ)≤K) :
    (0:ℝ)≤(98839/500000 : ℝ) ∧ (98839/500000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (98839/500000 : ℝ)≤(2*(1740731983/1540700000 : ℝ)-2)/(2*(1740731983/1540700000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell16Anchor0 (p : ℝ) (hp : (⟨(497/160:ℚ), (249/80:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (98839/500000 : ℝ) (3/4 : ℝ) (4300777/5000000 : ℝ) (86967/1250000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (98839/500000 : ℝ)
  have h2 : (⟨(98839/500000:ℚ), (98839/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98839/500000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(337/160:ℚ), (169/80:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(80/169:ℚ), (160/337:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(249/169:ℚ), (497/337:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1361466399531/2500000000000:ℚ), (8729065829/16000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5445865598124,5455666143125)) (right:=powerIntervalFromScaled (3/4:ℚ) (5445865598124,5455666143125)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(215305563941/2000000000000:ℚ), (1078465171841/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2215305563941/2000000000000:ℚ), (11078465171841/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(726612953291/625000000000:ℚ), (11630476446883/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2215305563941/2000000000000:ℚ) (11625807252656,11627477043112)) (right:=powerIntervalFromScaled (11078465171841/10000000000000:ℚ) (11628803368920,11630476446883)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8598100039727/10000000000000:ℚ), (4300776618207/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4084399198593/10000000000000:ℚ), (255734350459/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4084399198593,4091749607344)) (right:=powerIntervalFromScaled (3/4:ℚ) (4084399198593,4091749607344)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(807395864779/10000000000000:ℚ), (808848878881/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(694207041703/10000000000000:ℚ), (695735669191/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(4300776618207/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(695735669191/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell16Anchor1 (p : ℝ) (hp : (⟨(497/160:ℚ), (249/80:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (98839/500000 : ℝ) (1 : ℝ) (61329/80000 : ℝ) (60617/400000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (98839/500000 : ℝ)
  have h2 : (⟨(98839/500000:ℚ), (98839/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98839/500000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(337/160:ℚ), (169/80:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(80/169:ℚ), (160/337:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(249/169:ℚ), (497/337:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(1976779999999/10000000000000:ℚ), (1976780000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(11976779999999/10000000000000:ℚ), (11976780000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13044400666101/10000000000000:ℚ), (1630963285061/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11976779999999/10000000000000:ℚ) (13044400666101,13047706280485)) (right:=powerIntervalFromScaled (11976780000001/10000000000000:ℚ) (13044400666104,13047706280488)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(3832091167991/5000000000000:ℚ), (1916531133927/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(1976779999999/10000000000000:ℚ), (1976780000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1515040235811/10000000000000:ℚ), (1515424165971/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(1916531133927/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1515424165971/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell16Anchor2 (p : ℝ) (hp : (⟨(497/160:ℚ), (249/80:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (98839/500000 : ℝ) (4/3 : ℝ) (3170441/5000000 : ℝ) (38361/125000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (98839/500000 : ℝ)
  have h2 : (⟨(98839/500000:ℚ), (98839/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (98839/500000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(337/160:ℚ), (169/80:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(80/169:ℚ), (160/337:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(249/169:ℚ), (497/337:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18329567348257/10000000000000:ℚ), (18362553793913/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18329567348257,18362553793913)) (right:=powerIntervalFromScaled (4/3:ℚ) (18329567348257,18362553793913)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(905838053567/2500000000000:ℚ), (1814936454437/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(3405838053567/2500000000000:ℚ), (6814936454437/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(15770678134769/10000000000000:ℚ), (7894333823169/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3405838053567/2500000000000:ℚ) (15770678134769,15777529197983)) (right:=powerIntervalFromScaled (6814936454437/5000000000000:ℚ) (15781801138423,15788667646338)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1266731332117/2000000000000:ℚ), (792610177773/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2443942313101/1000000000000:ℚ), (24483405058551/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24439423131010,24483405058551)) (right:=powerIntervalFromScaled (4/3:ℚ) (24439423131010,24483405058551)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(4831136285691/10000000000000:ℚ), (967966109033/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(1529937925703/5000000000000:ℚ), (767219789759/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(792610177773/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(767219789759/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[951387649271222466009331100116995883565054522491591986811781114399616561119457674010953682706801556808139677893768318945871661898280430940733411780199419368420100016235480776358267645948410704865481546675440503286412153082214641901943633176255286960503857743454115322917354753752631815942099145811531068953363877765069678140243039949001425127256089549577402592852310612993402356309503619099536490757955654106867552,
  943037275506799869424218090454919634983538011899425129855395464412843657054461346049315814407010762348668535051066695599193050986119296754865728660533247022889867970675580702510049526748128021810478881026339228968190595096040670763957783881458933094017809960067092502839609491993132470828721619893335800938902413320120926381434622642663004720202844731692058266315304797676925063678244717415820629674223641769158626,
  949291011712203385974585259405872838309085482332747952559961679912904113879645255162815899405617841923431534140402590275942518540867204261559396094451093934800622302789710256615061482358314912655806682593791111409721262850845549113873366404193944233627809878897614289020860792343638433965011980089824820548927959187811436420881160577942481740085442050799223177888036180156383645373212363182032102573314539230144834,
  847533890803992712094700723950623372003890184568848514830408243530830174584347965484240005180353577387850871761001916297556048808367725161022140177293501873650347639570567470149451868865833839561503290189431465841155052553924159585881500266307949433772021721024269492895916308743423537075068488120927666990434397653780005965174384598224624950773886168694656059012720468388948738136250151930488647586146324372160205,
  410515090159416408038257425325508349352784944800831833625876036020484399148934057442235313071436257696324943839359559408312284492425673123307152939605838383250205347892541149183460685745356124814901630857713066474625999401017755502852936646896088076751102077039817833606142613620990749767894099609149091218011140941157642810151523069546810673211808396346615441647749093739820677036295982158838544092363748664275956,
  992622053412364376461923794201265102568467478717597778427364784837644997893195458532013066999432170961690396368043463042911754838444569353612261563213495151670215520607250708359958120504038964551671862876927448323248694870413885276675761758468469286503150958669354437437867538288607158578049017652593339721069337783647031351420891553955384220483438755467724893935547797544482193575281098191203692849135769280656967,
  407069006754478969217163264140244725822252018416410191432412541165629465894331339796804228525490102304507674742327163150923682030907831211990505511675673531674354016184868949479682803005082348868052895878128658217361260622346014137545191889688554013195359331672344974591763151872557714448843840010188116284982557111973506694878021600433174907125962812148349531321287449316336273863302399326926319771807040096029807,
  846640975225987628996905845827664633553106021799105405485728545915025853142066269901826273257166219069336225970979001451952808314717514296250854982464710361463343145456147159832689453282287377923372455730332342412437758658949415402862166593431822264693355624024781371836167189222232081419907153883031390519475292939747110325229983021853501734178987071203381136648155521089873995646233907060176685674095750552568035,
  950166806737173899348073224561879218863599801670229264097267067730755923154799704621856586532984584046899871178438344223102877375393063508404952948034333412875341098268976114826603410891069862276950771299957970117431524932036893162913358128599497839164567507423509620118298402618354077460150182779825755890480708084182940727413556483390691803268653770718227176328849517258622345671663610667327073261927053643910297,
  747862125186530693948198397290904649277485002967667530112714488569776357776654462538688642206785549068303556782135720509083369671955701618146555938012720851285629050341838516341583526759978105201110062929818990319929502451219091294877813760261512774794201038119507335023625730726017063261278698003835884666233201559787317223451276472488413253587528886417440165314712333340780449660508854140794014995008988655769909,
  1135326202624648802461303417779100023187358999499749076810275444052851076749771773037997695342649014731402673359828954635337597838272291575727135655738466251505530074940326452132605258493184487973779184555938705718350259253457757217139866093008856466897970058961828262978381219711932637867109160880758313748115194163113827428855613848840269412782009362308215007953529722746727549981148334132930600324524224711280193,
  1028626151128024335147963627384631105861753282231227961268493790364988246083394886874627480037250145633770813099425033745638432485541243349687772424839811424593142974255600786787669119892435259909318834601485657585727755014547355673946344503275834709710993064674847589798410767973740934242238309913457861852690141676163654631871220965060917960672444738281819975815418618605932468840736021576069996004297950721723099,
  574527731596267842041170822736550274569862356263684235717831947353469245070653098930533756582901075628122518916065170816912156096700964876532822815388451828867013738585640708154407693937361642813821939324581429265903808922137985445725862773640619542685773100301574333038380884490421827137914411192287572418313980613067898917255279296991350636340769733557867310522537049837554577523979888267330937518383833106110884,
  518709441181503575492839197575594750372846976499274949838703064702526524271274135663146919739333001626145480537025063905312308879926179961058849762251870596285516456739864726516127304231374964975739035844372499610171539024079322088114686158113623258587426675961006927591551815840394686692076036606298269760006613353838546471852398320561366232938159968895533939541232314097885938641932744968002930455384519455089597,
  1047848453422791703889588045851959072763252618243653626196313135191606289561668753264290131989570666033147744358619900772447752057652481138435687737123254147136126239266293007321328704391110650295405160469347013801590446652025099862875582057464817449193576158251934174503122197612655459684696112248766569894834133942744239457355349081130299294384899170314369120813057605690595940175197952780803703899936819138993429,
  1166925606140643353160569969754331807223121942236560283101312461922279551379917225833819083246157170021853203137847343446772640920047102470215651409437724567506833433761364589843192074921215400436838610486792503549154234230259460283910078987888079479296418981149876340205884557392641001228474217513945642525160383603061881966254856282256810255943439938383709710101519280858809693216148241890853933359280140546616110,
  660409485732401899021144753585180775908811592670224830143463592300085799655988987646903447272647057012000431481400530887440642215219137678472153050811069419260439266007508736352983560879319328291270476402936711473713058765500073561862975683985619502536450485555750668962241969962873217587525427774602873197742909152418407982949935338352443017090166705072148375505231519635694753048522808669883419820205932709168544,
  574515290691710108446051171093948688560103093847561031321704961370304846526107020135120872758288958920626792154455006990984098052736386695457767027020674326228029153744214829301257267311300076837167850192914692723096606176241244166084216209777029159044822077940885396278811741900308800506322098899634360381024651249803347400961444784555625855375735854832614631312163334351921360867426216309294550871000744788421995,
  573421437616150868406201418610542237007260635037683592034514029319877327989380532744862835934442698790344728442484194617561423154233956029954655605473891972316233364472755378433342944758551162802419319204191485618548762809507934433819149796889435672395793792121111651060349820794239484184418562641355222730139757913912642351248403619941496923397692215896657648268704211278289595869516042182867857136312533756759296,
  586780985570689607330255126647653184903066161420092502039407893909652276130527530127876896810798697977901709987833267743744568993873061909732609499819301739986520334865139593478877643215683477988791306256765017008705008018071267596200917397197291364607221921862307511212522425322746587009951285205331574321837927012593802386591218520959303561984467361460837317461083095959164542524133353199462683057357967209898440,
  1095830035990265541757336093772922548050323731862619483358505342196412857119527989652007724673729932784223002397501161001454580984597106519011752188377489927743326342185823327719168758907504948742271299615102739266336232071744454534118709269848305313169887017357691232127706406445646971372509390418689080454057446026924260525715406745927378698735327956995835805351255581135253399582061166823331955677660890540639534,
  564546415483269356194652102142894594895505459959248246595061354423768738354803873194966116202196353621074383792237338863443069602943339990205546316329683871548004315899594508120365892140594529371170328891417070063278628227983500782475280115473686324123197133085047933827382753713515039748377586383694746340611224664175194136171866861539058056832218130650917238809314992542696627294377723760908013734902576157301906,
  575639334301354220688508351068461731103315782186777566212797287071272970869275608260577144676026497649977212483165281578890412253367579035170377428155854874869937550492210065418908699994008936682454203475558613432289294363098092307689886367575707083018817534222975799411450024635530855534710161192339122648625771714809694182244955562002757989005909275016182544888952361090422904726844505227385575912397793208837651,
  1139905583387324563455405353038544095393987282575200812624371507219634004578928303241637605334884196554590523067336422543594491690309260632332736480917851608207763706122457644725677758706377320291588424536000939387761550753035283899616929702506343017067547424193925077834619212765818727090643152137008660938550148002992889401678464929658803363884881382920774753661927360791660008330899574664947272069842185514497791,
  1124505017091950816949169345932430694814986741663818528940310890415281666562344596338991291359234200135591576695923225683683583626269075099444777795022874457382772521310998216740559247872985780694872796235981103487152393841987265183006867778587100333462717800932012632927926571126824245908322353112824635924959277965593391105972881781680706496802103833589076681514201248978825791408877604001854520988016179449409339,
  567923823935298301785424328911361956060556766404248781043685381971296417322532220187330376564945146356174806064158415917582516838946453920622485508165301454072078722802351504490769296240413159137261879361289310838250790649014492335115126632450218559401583224206832427474026727427707008132373701211076591964445060756669411808248452714564567578281903885390207923131149749755349944431533916649935194553484154218803953,
  1012418391389489695638803256367964075409758530507114453021612219655888416910541784507637823195661706019489977043124577811292453590765548098305702481155610398713082095378312068613563258613857874571000193624586906716814448483704595609380917708710681870347656083029072899375531378694962816907000843319078692855661098747474668842250538376952062668538364228415456559669260252027412761260180354774293894855314738933193946,
  1062738099362558244010424754360387980780338799149381957980340518666532713316448359148867601221995654839428314660611869844700750667817616964053774934236872720895760478818814234691327935082752214876551674072608269276867354880417514309858672179411459803390344272490703869889704462983165101651022983663321650213807648514931055133502930681937442532753377147286441922371070757141047096905450041652043526387781320248186487,
  649297244470816898297164849121778807334303278595688139930885311068153382672755851818912153340488518338313433419092985916078435962127191395719852026803378611051620537504719042332929443583509460846720860808057341731713077571213309949858569988907118587688234123862808519194864425143070956433398626182991019199017146879252367469021524912808106954393684380308915365651413938243229315002292941097181130907581605857626614,
  666994685190934519248061794060736313059677703575501623221708070266369799302498993726126049882767734123361483659328923970798030424610336702835217554461742638937559531829387384038346052802377869906860562591874219298920744151639150694644785060263476234629694799757333145437460790456567024361385399988797653946120046565410732601729773764781714734229749028516146549797846581907101765092334914967046077533659419201223646,
  900457796221426199590108597187560486907273204606386014603762013922408428368247466139650026195033871281652140334807138812034556669795361615402386956991695881096921370593279728231081951200341519426228411072855748405784863351044834789054628864048753781757708147064260039527051923559907027598236616851937229648224201862112665815688467834669612230747483007514790714989149350475542898268666024240247734262208150335807328,
  1073141122616009525721391930299421889238005217315562596407963929132492970793069233221406462465174794247865937914022812986603553649383068685636903387293865070605486606017081208642270937227768116152358388388681317058554015440324069150908534353233857263418018880794303616099061838017991358765643069011080320384538907992493593219654101310463308872865069987371244651201342898843573656788223649387638106519673085401167945,
  630193994611229678892801910786857752843218904079771946475103877331130612049295254638649222467779227586894218430597738479944425850114616649986572973084684090796150471449446719572177160244130166029631186613398416239338048513567394876504408307776277685453100446907944790498956406841057344896655042180077664347852922872036574644054366382682372736944014025782169444760855284054717687854946533860322198583302304543713737,
  495580542350195622074648058676374344143548855736156099643991723867738892679919276866515819380368400102616142220150202121858833758338104837898283133562018832432921614573319794241636264376127541397140600969563132187753165421512600997405700870299312394050405312595413681950907465036878686470172367496040080752026893286269218569836803532764938599144880147235774711359709878988572278499652885945401781130615671605562109,
  556485595473481657596899923286247235930098220633882999519608356114879819347616745320961846160548703641333099694075031316791665006996904006910876850128510893309590414038044623889886589888383621109100568974451654529519545004454002314532688682662258867129627461544200992919554767116508275175713076314916135117636194855794530685494963429729997745794720915483297397214964667660659428414860677139024850662112695313468338,
  1182664521571945313892370618981060651817196684193296215911816737399464526359228656786336088838121061232191632660126347895961291721508045511935220681233737661565706557733421794613311049093253956065154691063929860000919235876464546992744736223330922083098982939837043375855075502367273283290541938675346738079115705989574218399280323577073676453855880453027898147119571649097442839093776207658979974701968227272280052,
  882568589740148212609564836151649883932969667115017070108183370312189163212709719756526203217799990714571785324617794722877186734400230071753994086661880182986535553011504141741884546443861629105638462043551543615973101473427599845876821699961845793150500983069755713637481862662070794624783290972130598230492086470748219282495530801483018190488936949628598874488511907824643168491503221434814885117172917757756366,
  613596944600815400532787380136698710027732495802883880199117679064524110459918218661755869623837933796310213547106303483833014060884348043660969254620125018390241495230796188873166357000925356336718911702524714282222786687988049206796452830236083697431640943101865574618949789323961822465059156846421995733129474111730920915839881062489183262940199416898449126921019059183429349998810278047115893938000960620455528,
  809163291096089705328058501807289037394794589406828995405025444539676075325084233631547037883874452255389878346442920835631214099559376007539336127828721379509315903420596220943493948448559922932882565856880076022272000223530262297501894641430055086033131721269955292393674071266813358638883283072486658791508632084748096183391063989648388360749759703998344365039189792824355547683310883689103450039082404925549424,
  1198908619890083581827895490534624720110364876008951366984555984937547759211769710464225217964310668238432964263445457751060777156659469523178807901086147483716402500432706765184996983868109518501715235200552110719599730984309647334820436707809935553340990248165520829715982943228220026989829979525110314795229109276854158867654888136147253536315568126628259491716982452786168541748162917255755632380195690971685535,
  435133075565675595375277981402822262596994668266072135743235448598936916035045870565219636453737399747737728764264271236902815694889739619985073811788373228457464527494470962806816382217108451231203578516386]

private def model : ClippedChartReplay 128 648 43 7 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5038600107/1250000000000:ℚ),(5033261221/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5038600107/1250000000000:ℚ),(5033261221/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491715424549/2500000000000:ℚ),(4772112739/156250000000:ℚ),(5033261221/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(4993078677/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934100874643/10000000000000:ℚ),(4767089921/156250000000:ℚ),(18917133659/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9934100874643/10000000000000:ℚ),(14187545093/250000000000:ℚ),(5033261221/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2491715424549/2500000000000:ℚ),(4772112739/156250000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865904711959/5000000000000:ℚ),(613479209/4882812500:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(613479209/4882812500:ℚ),(-114029253497/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1851644493951/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7977887488309/10000000000000:ℚ),(265869644961/625000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(168649275927/200000000000:ℚ),(2033783241261/5000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(566573564039/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443126843721/5000000000000:ℚ),(380210082747/1250000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030764494937/1250000000000:ℚ),(265869644961/625000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825740924359/1000000000000:ℚ),(2033783241261/5000000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8501519147459/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(217870836087/312500000000:ℚ),(1325294409419/2500000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807880855761/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8762525933117/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8666489486559/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10695443758049/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1799713160299/2500000000000:ℚ),(1325294409419/2500000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3788084488933/5000000000000:ℚ),(2033783241261/5000000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(1149300114953/2500000000000:ℚ),(970992128227/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575539308923/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(13762763673/19531250000:ℚ),(1149300114953/2500000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-86967/1250000:ℚ),(-4300777/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-60617/400000:ℚ),(-61329/80000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-38361/125000:ℚ),(-3170441/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 648 43 7 :=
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
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280335222923276514916040478872285928767221833884247476715492855682389539502131483977259991208737554526903229778099421639859837507192755291683808342910840628667000158101443175935223242633484556910809705012436244740330062902479848542250486332997888 (-727630716767918902165401/192587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279279905451548219171075418335403167478716242894755768346038820175948451465449952370374651518937348621545699634831713284262321271795471745940988048767279201218005528628940935755821368530552714181311730358781936793714461861180967367157139682967808 (-3636983142852954577437687/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280921070503840252152794245471640233583587315838973997812609250223231855309056225509577916711539278911527647982722361552779255375863090817778904286571849816746122227009819685504651006229383577488482862454048962096124888388246732362755074232500480 (-727760688979538699840991/192587500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269960964577627428433851440875512395314828969246555053762222570027365510691081235074199587835108016517432524880001390883334921630030856173820293185666939249524800864789730440347045255017313565269252252006578584735603661508683211884742537871180032 (-3626647836371065214352849/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269317475137923188272516466966727306490714093831434832220386981681379901496168233446780518885031686169290616269117967244928118341355887313625938191043726714523513689681559994031741384418182828235303455626913638521486157775960846616088381923381377 (-3625934093137600340986269/962937500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280956207814270280220803350299466612565221290820991195720999402676170687264129862278358571097281918505865078161581610497408178610232076273886076330861386682697436019447690536160248048396117159636746851841372045255383359365323892371253764565844230 (-1455536951256225468475227/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279810846100765955001940680418132618841575957222314898408944562514314448887724578629673485518104691168055283599063455994929535549387587832376429610494795817404506508748713461382636032337731848836471139734625233266199489402689482914082928875618566 (-227348251346336763197619/60183593750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267766484562063256661633203199871723991561349431969446373428516568434596731126768464801893742144779533539542856651151452064149042714446089305168432142246438587673674603660474253167538378741378436958385287659985629916164654211361499493766278254854 (-5798742276558846254893059/1540700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268948624542673522769396820167188387493755650208141259297631986052045596718651397525414160965063064210517101048494149442522924570146871617957209512440596521300919466200419128965917769733726316018587176592170122336671689220194031928405100460167430 (-29004199442133145218552069/7703500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3273727741558920715096766219424887041078087197917361066910317317310532086206250062129035503091758676542019918067645234996637842383105703096733632929202136816532335013440525799529658666857201301128253166049523126781193941630664079696286192717349125 (-1452330161628371415362229/385175000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3270835177735482157439910980076971023486213361857858114443735568718452445518484534795137493924541814097257504869574866299733119902020338348456866540955696038152417210592374393241115027792189969444021243748178765163455918349042696713311071727337733 (-145104690921186980122143/38517500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259511847351196942845926793637000346941750633401231112056277810879573205134955260534009917580464408158919541878746994327986674152163239526522688287810266039383631639417162429334686898960805996102256897724696307549800591283094318062085725798088965 (-7230117738660159056181423/1925875000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280586289294833484890896467422046291329946752816148251690480480850177394665673597448595284441277360773192950994302056270809623584562164263439547979689853389224631928739635182327151136789440169281859061851981482318289568309238503704224680525910144 (-1819216027453779463085151/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280862647236758530454197967811271340062801319149312126132806180826808321124127699339922512860312893951608216154262189572926212117053415852868377325924044517524620080240107119208304181083543106928903291214555409626979616039527902248868951387357448 (-14554954570773980607082641/3851750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3276632286970793002116530615297397747588186101082331746555983690988698195263593986826393352272492787336174322384882397212530522098022177991046941545502369604608349105157011616505712672677290490446039937901113438554141107951945476926471616720560393 (-3634046796044704625333001/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280551516641443111658282841163252155161483758589858537577442198067727416394403577628717198147040387420717887877061172848214253221207794425115030043302614338323719292882537825523369268736768415329914876710488592420152847274826949380896494251266313 (-14553574018178481770036883/3851750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267796855284050143879646605322971175951153803533821151075322397787013397319661442898650666976359687428010596676438451583596080426407153248392234246961845868330584864495882063831880534516367056853873106027716959016370850860825934514410109495910530 (-7248495081067514310774651/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264845217020245734224076035465185560866009211072581557238598984605223004020908045923291766901278294548211518493482126607039807446541580675596758867468693186678771125557364108012587843977117879830785088430608199523397852853821056206355802576232578 (-7241948064427337741203203/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3248882355124970512453942343724027265269570136655664562600740178733095917997627471950435258106731923065525747971675370269617410144076177864537694025212753577283747804041068147812433344270335538487303873036770304715488594711671167012691467586584844 (-72065396507401144104189/19258750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246849287943158183650820124344006688863525967989157531861315635774965516603459189354128750712277346211259774020405404634151886202319675962771182620183287218676494349511648423453478953317841983859146944126309582291869078538878594602076246964371586 (-1440406007991269180504739/385175000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278906835253414656009259776939250477998188901009013699993222792547149743204346507724828774313868709467362077710030944787318997934832203381302030916729968520266853529886071782266153865047494175348205638699116803432904965989469451925346286456881421 (-727313875717970281703913/192587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2929396268880378177890899934981804829464366206412224444189439171513467091355680884857780817839232595412284129717903021483667053388325706328152777166453511468633792708691915008280640657852468418870147102667667783073314589610241964621951580993306893 (-14472389684348235653597613/3851750000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3280910912200603127125969334420314361372894771566266987430923662946844380319698640993079076979099741965335005872381824715478072575368213818967317950181341774297682305243516069853187413774274406532134671550700436094476696979756756811915375778808077 (-29110336871531371803639/7703500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267810816439268998315099647367237152928148842751783893459220039229353824891530287881726818735299130146675963909753743499710704746473646176244992292766634565877156236109976528179793714281089337773553348274013999726610680241185200328877249900658957 (-7248526194371905848581943/1925875000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255106373565573891553989030414376212233169506494671218772588929024977939921237980201270753605873808071007428600913552246229621535992827231573951111625258675513253067950168856466624370362698250307276240375456321833220437228164387271865857806516498 (-7220345637381861641241687/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279798057057459298285476362990449201341821315578241392820911224199317889164551830820156431968513751053230785791168829411434154155843578673078407504159072484704991539571124461373490155549865102136814766284681360778428722961975672158108660234981652 (-29100463112542300484461053/7703500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2845960368018213634308365012612814304136274308647889599008004201365561070952348105265448237456307525036091044126451386196758579184874956928154705348626527919690000524561315166661420177983599865666348300270758137327047850761177934320916417212219521 (-579442174392853584190059/154070000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3172102487107251924893153068111320463300850798070622650220939436065485515946367857534701604941034996116456938071346658811404093649637741052841119638015562525439557827134018154969557584843678609271861984337768521997903490267576576315990153531785492 (-7275079655866751839366491/1925875000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278146603467272146701881519974669580659650230619420602523072299477122553344989679542484163493117613570166510406339849909476224442428354506658710192144099034905204466146584346832810053329789243034828475801001912361164281011890118876803318690693399 (-908931560187110287279659/240734375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3263965612147595711459980117486178744851936922108495237376861894136943873291368798759075794583322585580032805528302225922692316711046184502059525224038862974462094989396149097476902761041824042147096184195735135279858141636757278871302443850313859 (-2895998713349790546963891/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3117038023920530098229898365716080876766978561183892312267766481888321937334350603902818331318555124791946897634026685431889363271393765277159825531138337267958772008684109176596173019649064946368583221901900124913803137153681233833635133557809433 (-5821951633695000932597349/1540700000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3276052794841484921539155444287058060224478949028935106613438575354250366259547895407210528288755628315778370863470192768819998262609658742179447414524564370989254522141845643431813516648016108946443681641454653750827237531747687437386603624481048 (-908940105480308438004801/240734375000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3136762427363891141449339800924289815914057957407337296097064872991476541796410853458609139438763661067420371303441416180504316517284764059436649526626465457814400339307257002437288483006383113976593730120679042045933860498903722809121690087800960 (-2894741854040591226644097/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729769029715819845877214908620443557190731900976466451801948404461118510573537721178606224737193836870469033597932974159070299621343965561302609320579900563159314854777709453800397720020702030752371493479178280533600399698558130705043464364175490 (-20720011781961926782851/5502500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3274806449175026831542546187504377738786721410662101148522001397387383463633213777766974323276790496603995766224279930736222432521171411408753867789071807667170249658789760343960314873414607783874791940269073945866290482559204267275185834154344733 (-1816010854900369826871999/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2756181179816664642230855997765459536384110842044986250785064971895206164520559134533439148988920720437899146614461426137409663988159204560164808402356298576067408334777716750921615677811220999096546652011555895547406941854025100114530617878675742 (-3638432330775580987302867/962937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2818311029421375439544832800522869266326392190488595455493402867792734486936706467942981792885604805505488547715335466526891473327101202639351817200037279290296653790970945036225157639793094787434123438768863641452733419238356787857285272492392733 (-14485810297115919017486127/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2529977385668569937178061587219536802676858224027219550182321742302814798170012118960739508853894490032755674271498621056338670916512489609816949982539550454566182261014242965307770565249845758578660175748679236294535590067602128268652526937505921 (-28978941456141143074722291/7703500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3257398737949258761009954661536820756805004733746365669624970579780592738752212579365893902095206587508279205815264207850208122725913154315757956466970997416554262989962205959463605125042562323586869410240888720646762217421641210684545242454712451 (-5780344303348078181098401/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295270206114946139446235726431298416999681947309116257667017594840208067073755936627623515160965199728950188679324159488594719286669645710765698022452604432629315765397005639055312502099159457169214951526847960920898388975512742223435582569857307 (-3627493454875602954629571/962937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2138867655895002620309687102300137319194178159542560007606888771792172755242462987787339060930456965790894955098236719607004324593879888165709894768796288682149569417642825814317256869976071286910834804104842926614668058834304271675938844716028034 (-2910265915705026286503507/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230169324631934448714310666113268823083173870355826304688158829263688869310979503999054812552387174015085775396016644188282901600315350473383959846027638927953283572227488328299313752315678916072850898166014781844587649288716541421780662759497858 (-7255217095339153260118923/1925875000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2698923070116182084427405900726614887188488763099968849879474759961676824798311009334198467808717647199395384785365967767783263741951075798733047332149922101686910206569840513501440321612008392386540484661703478964998546666769009966552496530714913 (-28947472339011623713080741/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2282806853638089672032534954306895103600326726647956172244382247876373478843546574151137139559997656118851473892398459321354323235390570321131278551352237685506725927079884430436313641725507753304631775115587012954905844341699774350845381015974173 (-29105783784245009535082233/7703500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2059594158854838189129899415408534311037274406547665691585445862640803897665162325438292644047997654945457569069088145484706664060119832581440779052369234102535205911707406200112956569182051755608192984145708740294109262939418283835239520477790494 (-7230143608825924606848003/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1069665659019525306020993857552862154224081752795912665925129210983819658402404797992680781483591029271534290107528126028842918773227877661759893355389017592331675554658564804266889340402127292877458298066101884651751413118100111150218648459055390 (-1806916182144152207938101/481468750000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2529733925000975569894956202960051506942933681891310623757059049490078545988864426981238988966592191756641707658821660207734815264386879636926827904222850277780122468777714238029750744365515031990910686528922161884974419152899913871016857274364189 (-29111151729753002410288329/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1777305643217928831051837893842491649586861233694650383986321384837913899023894531621540765892728853530315540612633524156726373597144893238939115862975920434608728029304431730505261904478132843363552988781719042462460763629202897269954183190134913 (-3636930355359131373103887/962937500000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2721526623213320798334526335229491206135285673455758720750490413875692360694146481645807531827502874804647214664758931223794847989119448981704349431019639115088075686391540966105506882747040833718342328396498197982034495098335593310130250980081933 (-1451015912477419079467911/385175000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3255924195116993663665410450718338067189044780821588555144921328233236078992406508701168458351213775467044633346058504058545022294277126994844627911036170411529295654548843503602662157444437214236380297343906224474594806297916918902280897811792141 (-1805539938412284324275271/481468750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3195854970347493729297352124973335159243662325372558944669668970631600498151238248588820652007383428119214928905963378702640462305500265302796871017781518588600709105668123796715317684352540710439832919387459170243912426114460729705960103968219410 (-14463428943497081773396599/3851750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3145411050458787064175369606778889900508117229017283100397531621659524434886536143208140781553270230923493819675039379377514606957686144569734546198822433195102428489864701266521215625340411741544116764974104705674725729871510756280696042332229908 (-1155595835060231222967903/308140000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3272360407896209250457654349621969812331445702209555241081800171965613784173716741924354573154899019652140777197931115707244353115117323341410224871385514565808339244834539706486657405606940845206608895927607489350164260127405765939117703516647700 (-28353975697912761915681/7522949218750000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2552342192592694092214691561219936522863575809631841768905870987439556196267087262603278155756692492603160011683446970968888054956896700909832555625247397269608549870845433103895515472316103721903711717247136846231814099945244046304589972382941463 (-7261279964190504708050151/1925875000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3233961214203244782264191672460415690987575178980841136039140366451511853706597904451221793389956004646719706312056888889375564009717161329593956105106030501623435524824801964272658474160635993088443004394621954728706070106729508094203765935309088 (-7173442297176570709443783/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3123236854978490123619835504474236645537111263511327211986112622856172749211907254594983412524746693042530075546918402350701746979011575590312096040459520784027765765289872947422145558207628390255672949137389227445819516315714454998581182510956827 (-7225346472693573320650107/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3277573284460701721238634113038990164462638907253466706446032244530678226551827804809059606319368691342814373843465631361195537228759819831073857246970151603065942021732929800614291554622327725692212658872634018572120526915095105642722981180371074 (-1454036163752793420476499/385175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280924612886507744399662508345843419435405532099733073585270819565802507949901177413325185090277343163204965381581007571103511862536755240114189377219434903870176975811786057626792324748119661712375519252154704561863975550288236749733547913371778 (-1819403690237470445880273/481468750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2925197138885134866856449675688209884871130059638968792044387154437703329357396038998390571002494570588219855772364031983632862098212929339928691654000179224342089177368116123275836891824294663889427186861437259318248435863873722425918224300261656 (-725773629823640207749959/192587500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130227877407394370217747045015482756380466612408234169429901177119113120720330698126141334522441488201355941005650831937620087401264965062470922175066253209048331647053404564708489976843396735325536335637772317402222498641727392982733438830788739 (-7201074908820160581534801/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1798461377634397030911681136284902439056477589593952816703568028235773050327995349177538085175997566906294132291767536149420372236030274130863928113876292656619640312402270781396925653103177651973767905362723732145839337095711688033513174233248037 (-464357059966248454752897/124250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2898324076984167908948013387960586208738857252761917090479002539296965898786550000923406243859045132150974705470194487370722195396804476817695645484492087617308008022248508968028413358154588420900066614855560365646854619634295588757977027127664770 (-29009559002752973751051213/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2443220735478037367132884644140681195349315959175980377759527433036192591288732013586828382296474048867447288574804052857043874742032000363378543888054212381174116491467397033416414325872767722026020247998096548757295259772737446789306862832636034 (-7276633297752181956336669/1925875000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2948299334436582589317656457032222508455960888890601458125383150149341315611500322307875486503290255586141670222777499417140001929923247864953947668749205930059146694294323621602626618314068575442011287581967691709232196935809560484666833721651473 (-29016103916673110372930181/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394968430442443269517175240492183017517600671694105733425726821857360297973708705604357720550598379927600346029326453305508778058495876162530959241430894592901180005606654460359883292096070989930605505334153758424259021009278555088446779223580802 (-29064129953216041934257863/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2352235704588323186193814746964295199635561492097751066123215580323886067087180428195895013877242417926763012266195607048023382297236340424892520312466277646079788994941442767559738234237226193523483534306078818359147943343136686166626693529104514 (-7243086003067878289888197/1925875000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3052550900979139093584227534223688021999534234614918744435556223432212607833381330376691328601152851147827488642964181328905565983386753805245760868950732200463710519527469804933197157995477981497330315329812566431892883958102489059217120991723789 (-1157580318299531572873263/308140000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3253457264199210726165881592107490253093128748693108772362381174940399229318181691071134073780937358749385790811142834462871344204405913406843604825539152793390941357146558165460723985085202877264320305596986946390839364128801786412283016294113549 (-3608343799909981028946129/962937500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3176129186416770009393950152298482177872471549638011575550442081327384322435124643089770905374127374487131205447926949431939305822892276821998615076164369589006824975780459932235863366754727825029822215419384756928293948289612537146579971727519873 (-7241473514737485056110041/1925875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2229295725251052291917447389250852125904342375289981912379524128553780803395194134451640218696597318838950341738710278617952068766010038769121065980028503557514065240017602674643533443528715292238860186444360819511911309394203236481328258258362644 (-7266264306583401727565523/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937679687950417855593851306338555606433512431277334887466434903796009587350596320116125730940500382054302280313597153203485255252815304367108456804151908300785490972400499935330313083455122633481682419035223933476644226444929527848581685594980628 (-1818977903322824724836823/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2780286781305603321024916985805489465273819158621595942599603154585434611309520659395986093035593897861645227420033476105072379362839721280400730549183116097333679372471299606939956270243138693551728819152016186444792228880792870227619371867939092 (-14402209709075636980497183/3851750000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2656118428684525271344662328721498858105608997143896258273083413633707592802392479073032047263687408252997170241426755030359090332615666661927986971133535116622777226552726338949328093127920039510978552553338588776459441129475525277283767588491543 (-14552376849234321191215941/3851750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3077283530247151717888348746542926265521271219930336551690883227392293686684955222203550268702330016738432347201552753601841050119927850436956460557393724933859330246137219794125874673014040219586507883662763271245354886600975271623145577443553559 (-14468448159869967799566381/3851750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2609386483033490818975569403426477256107139193760115047271080982377781420069995435898945827728735003882865986894926250040667512990577351239043394007887048526241324968577435790341521741313016932415238953317455234824301217347226832551263678587310362 (-14514801738592684084234737/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1965995839339925378734048197192880785073178787406513610472080875544995277248016685409325183656943206518969932188114026336030229053884327474308113186244988238679153563275828614148335901074369890885190120116409578182616720240861731016949051248242818 (-3635026266985781874627621/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2126485882407223203982524788714821448597168145318738908763939510589748077740704591728417547482214075578737107077852221474441111377953092998825618448261242084283449777672948222634971745389599366824423074641813918141635572607422316156801482159046786 (-14327303425346334470665437/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2559924845020927956810162914886988952522293581105167621472210108933319441037357315371789816762736525235293374251689787196552764968890349115547332803574442779809695757219947546891777915823540221615199432507592959242381036606727093838631749109453073 (-5817629212007919101973399/1540700000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3278305984640376608932095431734314658635690641774332414888507298200162631059443182767658074865993100429941306153702310924053930649484523348825550198122108319024436881099105976475322803492415890079057536868902739586624105076273682408477590446432525 (-14543612011392335164614441/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2971390329807538029808004343469116048518157766914360459000975873853851501344434247909574819876097940732132333682510894586705052793354336578370552498782548471376741457537674891201250682527080501241869158629155993049189562269208311107976657345228930 (-719296396700321507035467/192587500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250414123065473565494900275648433322830978972244818474602080265867649215012145059747609805557003617844522317682992612318563380475367221960090206615504001081469648344302553228284894103322065179941233400701084553967227477230758211962831371024306306 (-180248435519522566197531/48146875000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2930481696604780504741655954813992033808132219136666923631667720691885879011737109122828074896201883115507998320121775033491156892914457749120080889469746933104288549746508737564664851671031079802920186678945962035355202559747690123661888451137666 (-14389343074631324705547297/3851750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2925429868217001202247859774736919210193594591188210390280225610685405818271298097815470011524042375989381007659454922776903428655353492404753299995332148501283490903113595501513846648223266127097308481862707507677890355878113173177618627495043366 (-3632961467812007358834483/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859112256428509360610282360890360353497607057181300851561145194641091175610276163690048052111433589839751146507535062677029551968860826394315580776714206316736641348567872056623408989820833737335538808347916113281666660200568884510930393311539329 (-57275912630713908314511/15407000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2704511882041258782428467099708101216941206049131843308567592556921685413597554589841798061036014434760351651489976837010803189790660568196791733313009023304717521186614674534534181249216573137179218501107034311094715087272821364269525163566194818 (-725935289106076626023847/192587500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2734187411430026279429260441841525634156891587950094995721037986176423466671029470029939069092816914043808781468952721464282637999841303510088303745289276695094304647090241519598985980286481187160787237945843587468869938773262746651253558038126720 (-28994025570507353487837891/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2532761464022816826364830987632622363456161257567662709987378206701625725604622736023196751312958171921276741340512438133026514743335895720748060898327333821776787844530781142472412697471275135225216510589062197291186524150193958819007264683765889 (-29073897596643582071972571/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2165650308897154792315097869703629959224655567050964718933175364874105647353920639450446898383790289563018049811906187683615010904083876553344459366748800977028887356958781351275382484944898346780288620135881481434649921932771947172149314981879938 (-3629083083750975472073673/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1603764342385630859724356994416606880317267884447724827759705318019024583694575692159577361889836071838123857633855420730975532443118608728269626313996267458303055638134833246369127701226740580120522628375907445416370613650251929345643296355532930 (-14358672948171314935251879/3851750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1738239101096116947850261478679778121541300544043574845752382949286743002194281503352717675279813169131155343476223654350492216011969484926582514170088537157505110844299663015376381540944621632374985370693592260118378107660275075040414959814230146 (-7265088750610431170369421/1925875000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2122771485804933192961677499228988390606208095641019543759132533590803814542688189589482807905750728093217399571958874526825218651705469068030583491141204410519549908195823947347763911810137645541903793746870555390466262062505971718250972586430760 (-29103172608122608592511309/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803485544181052350898244353238214382151810152996937300500532005820768738353128910181567489314373152048804459787714173451721742442350704618066058870221486731132189206317957864737057365301856363585724953771804152518316570713150892011258742090166401 (-7275124132410383991043413/1925875000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2071357812614075518235483401460028392860862303383530295972924274985723052310547299117120056655774687180875497667155995662686827204154936697166033966108413899940947037981963130729846017475648420163944878254140389463827875988089600275836416665772162 (-29087880806249829765587157/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808836938326615072662222674087794875692655478244464205243550939745239497421186065165308633097349016205110614221310334296231816926752732968583942904537443430477222608910632211768920817265778879038600639660636830572175177897691733933444071313035393 (-28885177966735835155778019/7703500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2049563329299413846435558366685681531935092505866241190662074406205375284494498480503604909176778891544582546435916431066245666087663444932769650754707531979749339054576787279858542917265401449488128227125663152433367259984076336836953473115631746 (-29080711957141828771276521/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 911732799487236035534402916740195495710850998030888381907583766969360931935893024020216594121954857520788673960990977172130884873557770465649515036795906873814193044511006392035998434270872567278938884363319029384104966737744885546535881280815234 (-7153149027002390866591617/1925875000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2123899552356001368147861452203489370590283291565928505522150429557201010547393720008704594787261915631539256288512135721838353789319512049235839122433354740709044728615056793617135358427469360112709729889066330876243141426550900542294019462525218 (-2879536061177432516543811/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2094903144609064951845031635207849294535938411143304682226519361455638063451619695309332446232343731268655669506691844138689841215291245519608522081614540999376588731913118108548149945345415097514123987791985196158732942496993717651017611925786754 (-14426958706571438029322703/3851750000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2185866947249705541828010270616385469438788860087781298878847858659330413413738951658771253288130955869050748066969686395678642018483995808062523691481562511394317764131222230007077305755103185817893070158648760790405089171869256804169867991478562 (-28698591090035288800089141/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2257395024587453194718825707128847125197030409264866858844644041368983762139993150271492582879142292066761552007869844132650691517452071611366914411598515314819748296803997237204328528604536909839274884424231194196580110308746374768595213183062306 (-14383275236455342812331011/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2989293401574261643868421864912280470087458424726012596817903205305599941516102083379508647566612636521040638861688460830674003496777013249336422521439675652587377574753694242125689107709878188525830499324044219581000705686193031489646949773074562 (-1374511382033403263500701/385175000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤648) (j : Fin n) :
    Fin 648 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough648 : ∀ j : Fin 8,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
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
  by_cases h648 : j.val<648
  · let offset : Fin 8 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough648 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 648 43 7 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280335222923276514916040478872285928767221833884247476715492855682389539502131483977259991208737554526903229778099421639859837507192755291683808342910840628667000158101443175935223242633484556910809705012436244740330062902479848542250486332997888 (-727630716767918902165401/192587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279279905451548219171075418335403167478716242894755768346038820175948451465449952370374651518937348621545699634831713284262321271795471745940988048767279201218005528628940935755821368530552714181311730358781936793714461861180967367157139682967808 (-3636983142852954577437687/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280921070503840252152794245471640233583587315838973997812609250223231855309056225509577916711539278911527647982722361552779255375863090817778904286571849816746122227009819685504651006229383577488482862454048962096124888388246732362755074232500480 (-727760688979538699840991/192587500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269960964577627428433851440875512395314828969246555053762222570027365510691081235074199587835108016517432524880001390883334921630030856173820293185666939249524800864789730440347045255017313565269252252006578584735603661508683211884742537871180032 (-3626647836371065214352849/962937500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3269317475137923188272516466966727306490714093831434832220386981681379901496168233446780518885031686169290616269117967244928118341355887313625938191043726714523513689681559994031741384418182828235303455626913638521486157775960846616088381923381377 (-3625934093137600340986269/962937500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 648 43 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280956207814270280220803350299466612565221290820991195720999402676170687264129862278358571097281918505865078161581610497408178610232076273886076330861386682697436019447690536160248048396117159636746851841372045255383359365323892371253764565844230 (-1455536951256225468475227/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279810846100765955001940680418132618841575957222314898408944562514314448887724578629673485518104691168055283599063455994929535549387587832376429610494795817404506508748713461382636032337731848836471139734625233266199489402689482914082928875618566 (-227348251346336763197619/60183593750000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267766484562063256661633203199871723991561349431969446373428516568434596731126768464801893742144779533539542856651151452064149042714446089305168432142246438587673674603660474253167538378741378436958385287659985629916164654211361499493766278254854 (-5798742276558846254893059/1540700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268948624542673522769396820167188387493755650208141259297631986052045596718651397525414160965063064210517101048494149442522924570146871617957209512440596521300919466200419128965917769733726316018587176592170122336671689220194031928405100460167430 (-29004199442133145218552069/7703500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3273727741558920715096766219424887041078087197917361066910317317310532086206250062129035503091758676542019918067645234996637842383105703096733632929202136816532335013440525799529658666857201301128253166049523126781193941630664079696286192717349125 (-1452330161628371415362229/385175000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3270835177735482157439910980076971023486213361857858114443735568718452445518484534795137493924541814097257504869574866299733119902020338348456866540955696038152417210592374393241115027792189969444021243748178765163455918349042696713311071727337733 (-145104690921186980122143/38517500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259511847351196942845926793637000346941750633401231112056277810879573205134955260534009917580464408158919541878746994327986674152163239526522688287810266039383631639417162429334686898960805996102256897724696307549800591283094318062085725798088965 (-7230117738660159056181423/1925875000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3280586289294833484890896467422046291329946752816148251690480480850177394665673597448595284441277360773192950994302056270809623584562164263439547979689853389224631928739635182327151136789440169281859061851981482318289568309238503704224680525910144 (-1819216027453779463085151/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280862647236758530454197967811271340062801319149312126132806180826808321124127699339922512860312893951608216154262189572926212117053415852868377325924044517524620080240107119208304181083543106928903291214555409626979616039527902248868951387357448 (-14554954570773980607082641/3851750000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3276632286970793002116530615297397747588186101082331746555983690988698195263593986826393352272492787336174322384882397212530522098022177991046941545502369604608349105157011616505712672677290490446039937901113438554141107951945476926471616720560393 (-3634046796044704625333001/962937500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 648 43 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3280551516641443111658282841163252155161483758589858537577442198067727416394403577628717198147040387420717887877061172848214253221207794425115030043302614338323719292882537825523369268736768415329914876710488592420152847274826949380896494251266313 (-14553574018178481770036883/3851750000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 648 43 7 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267796855284050143879646605322971175951153803533821151075322397787013397319661442898650666976359687428010596676438451583596080426407153248392234246961845868330584864495882063831880534516367056853873106027716959016370850860825934514410109495910530 (-7248495081067514310774651/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264845217020245734224076035465185560866009211072581557238598984605223004020908045923291766901278294548211518493482126607039807446541580675596758867468693186678771125557364108012587843977117879830785088430608199523397852853821056206355802576232578 (-7241948064427337741203203/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3248882355124970512453942343724027265269570136655664562600740178733095917997627471950435258106731923065525747971675370269617410144076177864537694025212753577283747804041068147812433344270335538487303873036770304715488594711671167012691467586584844 (-72065396507401144104189/19258750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246849287943158183650820124344006688863525967989157531861315635774965516603459189354128750712277346211259774020405404634151886202319675962771182620183287218676494349511648423453478953317841983859146944126309582291869078538878594602076246964371586 (-1440406007991269180504739/385175000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 648 43 7 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 648 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3278906835253414656009259776939250477998188901009013699993222792547149743204346507724828774313868709467362077710030944787318997934832203381302030916729968520266853529886071782266153865047494175348205638699116803432904965989469451925346286456881421 (-727313875717970281703913/192587500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2929396268880378177890899934981804829464366206412224444189439171513467091355680884857780817839232595412284129717903021483667053388325706328152777166453511468633792708691915008280640657852468418870147102667667783073314589610241964621951580993306893 (-14472389684348235653597613/3851750000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 648 43 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3280910912200603127125969334420314361372894771566266987430923662946844380319698640993079076979099741965335005872381824715478072575368213818967317950181341774297682305243516069853187413774274406532134671550700436094476696979756756811915375778808077 (-29110336871531371803639/7703500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267810816439268998315099647367237152928148842751783893459220039229353824891530287881726818735299130146675963909753743499710704746473646176244992292766634565877156236109976528179793714281089337773553348274013999726610680241185200328877249900658957 (-7248526194371905848581943/1925875000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 648 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3255106373565573891553989030414376212233169506494671218772588929024977939921237980201270753605873808071007428600913552246229621535992827231573951111625258675513253067950168856466624370362698250307276240375456321833220437228164387271865857806516498 (-7220345637381861641241687/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279798057057459298285476362990449201341821315578241392820911224199317889164551830820156431968513751053230785791168829411434154155843578673078407504159072484704991539571124461373490155549865102136814766284681360778428722961975672158108660234981652 (-29100463112542300484461053/7703500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2845960368018213634308365012612814304136274308647889599008004201365561070952348105265448237456307525036091044126451386196758579184874956928154705348626527919690000524561315166661420177983599865666348300270758137327047850761177934320916417212219521 (-579442174392853584190059/154070000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3172102487107251924893153068111320463300850798070622650220939436065485515946367857534701604941034996116456938071346658811404093649637741052841119638015562525439557827134018154969557584843678609271861984337768521997903490267576576315990153531785492 (-7275079655866751839366491/1925875000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 648 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3278146603467272146701881519974669580659650230619420602523072299477122553344989679542484163493117613570166510406339849909476224442428354506658710192144099034905204466146584346832810053329789243034828475801001912361164281011890118876803318690693399 (-908931560187110287279659/240734375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3263965612147595711459980117486178744851936922108495237376861894136943873291368798759075794583322585580032805528302225922692316711046184502059525224038862974462094989396149097476902761041824042147096184195735135279858141636757278871302443850313859 (-2895998713349790546963891/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3117038023920530098229898365716080876766978561183892312267766481888321937334350603902818331318555124791946897634026685431889363271393765277159825531138337267958772008684109176596173019649064946368583221901900124913803137153681233833635133557809433 (-5821951633695000932597349/1540700000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3276052794841484921539155444287058060224478949028935106613438575354250366259547895407210528288755628315778370863470192768819998262609658742179447414524564370989254522141845643431813516648016108946443681641454653750827237531747687437386603624481048 (-908940105480308438004801/240734375000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3136762427363891141449339800924289815914057957407337296097064872991476541796410853458609139438763661067420371303441416180504316517284764059436649526626465457814400339307257002437288483006383113976593730120679042045933860498903722809121690087800960 (-2894741854040591226644097/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729769029715819845877214908620443557190731900976466451801948404461118510573537721178606224737193836870469033597932974159070299621343965561302609320579900563159314854777709453800397720020702030752371493479178280533600399698558130705043464364175490 (-20720011781961926782851/5502500000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 648 43 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3274806449175026831542546187504377738786721410662101148522001397387383463633213777766974323276790496603995766224279930736222432521171411408753867789071807667170249658789760343960314873414607783874791940269073945866290482559204267275185834154344733 (-1816010854900369826871999/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2756181179816664642230855997765459536384110842044986250785064971895206164520559134533439148988920720437899146614461426137409663988159204560164808402356298576067408334777716750921615677811220999096546652011555895547406941854025100114530617878675742 (-3638432330775580987302867/962937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2818311029421375439544832800522869266326392190488595455493402867792734486936706467942981792885604805505488547715335466526891473327101202639351817200037279290296653790970945036225157639793094787434123438768863641452733419238356787857285272492392733 (-14485810297115919017486127/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2529977385668569937178061587219536802676858224027219550182321742302814798170012118960739508853894490032755674271498621056338670916512489609816949982539550454566182261014242965307770565249845758578660175748679236294535590067602128268652526937505921 (-28978941456141143074722291/7703500000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 648 43 7 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3257398737949258761009954661536820756805004733746365669624970579780592738752212579365893902095206587508279205815264207850208122725913154315757956466970997416554262989962205959463605125042562323586869410240888720646762217421641210684545242454712451 (-5780344303348078181098401/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295270206114946139446235726431298416999681947309116257667017594840208067073755936627623515160965199728950188679324159488594719286669645710765698022452604432629315765397005639055312502099159457169214951526847960920898388975512742223435582569857307 (-3627493454875602954629571/962937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2138867655895002620309687102300137319194178159542560007606888771792172755242462987787339060930456965790894955098236719607004324593879888165709894768796288682149569417642825814317256869976071286910834804104842926614668058834304271675938844716028034 (-2910265915705026286503507/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230169324631934448714310666113268823083173870355826304688158829263688869310979503999054812552387174015085775396016644188282901600315350473383959846027638927953283572227488328299313752315678916072850898166014781844587649288716541421780662759497858 (-7255217095339153260118923/1925875000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 648 43 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2698923070116182084427405900726614887188488763099968849879474759961676824798311009334198467808717647199395384785365967767783263741951075798733047332149922101686910206569840513501440321612008392386540484661703478964998546666769009966552496530714913 (-28947472339011623713080741/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2282806853638089672032534954306895103600326726647956172244382247876373478843546574151137139559997656118851473892398459321354323235390570321131278551352237685506725927079884430436313641725507753304631775115587012954905844341699774350845381015974173 (-29105783784245009535082233/7703500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2059594158854838189129899415408534311037274406547665691585445862640803897665162325438292644047997654945457569069088145484706664060119832581440779052369234102535205911707406200112956569182051755608192984145708740294109262939418283835239520477790494 (-7230143608825924606848003/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1069665659019525306020993857552862154224081752795912665925129210983819658402404797992680781483591029271534290107528126028842918773227877661759893355389017592331675554658564804266889340402127292877458298066101884651751413118100111150218648459055390 (-1806916182144152207938101/481468750000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 648 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2529733925000975569894956202960051506942933681891310623757059049490078545988864426981238988966592191756641707658821660207734815264386879636926827904222850277780122468777714238029750744365515031990910686528922161884974419152899913871016857274364189 (-29111151729753002410288329/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1777305643217928831051837893842491649586861233694650383986321384837913899023894531621540765892728853530315540612633524156726373597144893238939115862975920434608728029304431730505261904478132843363552988781719042462460763629202897269954183190134913 (-3636930355359131373103887/962937500000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 648 43 7 :=
  .split 0 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree23 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree22 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 2721526623213320798334526335229491206135285673455758720750490413875692360694146481645807531827502874804647214664758931223794847989119448981704349431019639115088075686391540966105506882747040833718342328396498197982034495098335593310130250980081933 (-1451015912477419079467911/385175000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 648 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3255924195116993663665410450718338067189044780821588555144921328233236078992406508701168458351213775467044633346058504058545022294277126994844627911036170411529295654548843503602662157444437214236380297343906224474594806297916918902280897811792141 (-1805539938412284324275271/481468750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3195854970347493729297352124973335159243662325372558944669668970631600498151238248588820652007383428119214928905963378702640462305500265302796871017781518588600709105668123796715317684352540710439832919387459170243912426114460729705960103968219410 (-14463428943497081773396599/3851750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3145411050458787064175369606778889900508117229017283100397531621659524434886536143208140781553270230923493819675039379377514606957686144569734546198822433195102428489864701266521215625340411741544116764974104705674725729871510756280696042332229908 (-1155595835060231222967903/308140000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3272360407896209250457654349621969812331445702209555241081800171965613784173716741924354573154899019652140777197931115707244353115117323341410224871385514565808339244834539706486657405606940845206608895927607489350164260127405765939117703516647700 (-28353975697912761915681/7522949218750000000000:ℚ) true))))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 2552342192592694092214691561219936522863575809631841768905870987439556196267087262603278155756692492603160011683446970968888054956896700909832555625247397269608549870845433103895515472316103721903711717247136846231814099945244046304589972382941463 (-7261279964190504708050151/1925875000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 648 43 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3233961214203244782264191672460415690987575178980841136039140366451511853706597904451221793389956004646719706312056888889375564009717161329593956105106030501623435524824801964272658474160635993088443004394621954728706070106729508094203765935309088 (-7173442297176570709443783/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3123236854978490123619835504474236645537111263511327211986112622856172749211907254594983412524746693042530075546918402350701746979011575590312096040459520784027765765289872947422145558207628390255672949137389227445819516315714454998581182510956827 (-7225346472693573320650107/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3277573284460701721238634113038990164462638907253466706446032244530678226551827804809059606319368691342814373843465631361195537228759819831073857246970151603065942021732929800614291554622327725692212658872634018572120526915095105642722981180371074 (-1454036163752793420476499/385175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280924612886507744399662508345843419435405532099733073585270819565802507949901177413325185090277343163204965381581007571103511862536755240114189377219434903870176975811786057626792324748119661712375519252154704561863975550288236749733547913371778 (-1819403690237470445880273/481468750000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2925197138885134866856449675688209884871130059638968792044387154437703329357396038998390571002494570588219855772364031983632862098212929339928691654000179224342089177368116123275836891824294663889427186861437259318248435863873722425918224300261656 (-725773629823640207749959/192587500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130227877407394370217747045015482756380466612408234169429901177119113120720330698126141334522441488201355941005650831937620087401264965062470922175066253209048331647053404564708489976843396735325536335637772317402222498641727392982733438830788739 (-7201074908820160581534801/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1798461377634397030911681136284902439056477589593952816703568028235773050327995349177538085175997566906294132291767536149420372236030274130863928113876292656619640312402270781396925653103177651973767905362723732145839337095711688033513174233248037 (-464357059966248454752897/124250000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2898324076984167908948013387960586208738857252761917090479002539296965898786550000923406243859045132150974705470194487370722195396804476817695645484492087617308008022248508968028413358154588420900066614855560365646854619634295588757977027127664770 (-29009559002752973751051213/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2443220735478037367132884644140681195349315959175980377759527433036192591288732013586828382296474048867447288574804052857043874742032000363378543888054212381174116491467397033416414325872767722026020247998096548757295259772737446789306862832636034 (-7276633297752181956336669/1925875000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 648 43 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2948299334436582589317656457032222508455960888890601458125383150149341315611500322307875486503290255586141670222777499417140001929923247864953947668749205930059146694294323621602626618314068575442011287581967691709232196935809560484666833721651473 (-29016103916673110372930181/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394968430442443269517175240492183017517600671694105733425726821857360297973708705604357720550598379927600346029326453305508778058495876162530959241430894592901180005606654460359883292096070989930605505334153758424259021009278555088446779223580802 (-29064129953216041934257863/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2352235704588323186193814746964295199635561492097751066123215580323886067087180428195895013877242417926763012266195607048023382297236340424892520312466277646079788994941442767559738234237226193523483534306078818359147943343136686166626693529104514 (-7243086003067878289888197/1925875000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 648 43 7 :=
  .split 0 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree39 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree38 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree37 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 648 43 7 :=
  .split 2 true packedTree34 packedTree47

private theorem packedTree48OK : packedTree48.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3052550900979139093584227534223688021999534234614918744435556223432212607833381330376691328601152851147827488642964181328905565983386753805245760868950732200463710519527469804933197157995477981497330315329812566431892883958102489059217120991723789 (-1157580318299531572873263/308140000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3253457264199210726165881592107490253093128748693108772362381174940399229318181691071134073780937358749385790811142834462871344204405913406843604825539152793390941357146558165460723985085202877264320305596986946390839364128801786412283016294113549 (-3608343799909981028946129/962937500000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 648 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3176129186416770009393950152298482177872471549638011575550442081327384322435124643089770905374127374487131205447926949431939305822892276821998615076164369589006824975780459932235863366754727825029822215419384756928293948289612537146579971727519873 (-7241473514737485056110041/1925875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2229295725251052291917447389250852125904342375289981912379524128553780803395194134451640218696597318838950341738710278617952068766010038769121065980028503557514065240017602674643533443528715292238860186444360819511911309394203236481328258258362644 (-7266264306583401727565523/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937679687950417855593851306338555606433512431277334887466434903796009587350596320116125730940500382054302280313597153203485255252815304367108456804151908300785490972400499935330313083455122633481682419035223933476644226444929527848581685594980628 (-1818977903322824724836823/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2780286781305603321024916985805489465273819158621595942599603154585434611309520659395986093035593897861645227420033476105072379362839721280400730549183116097333679372471299606939956270243138693551728819152016186444792228880792870227619371867939092 (-14402209709075636980497183/3851750000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 2656118428684525271344662328721498858105608997143896258273083413633707592802392479073032047263687408252997170241426755030359090332615666661927986971133535116622777226552726338949328093127920039510978552553338588776459441129475525277283767588491543 (-14552376849234321191215941/3851750000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 3077283530247151717888348746542926265521271219930336551690883227392293686684955222203550268702330016738432347201552753601841050119927850436956460557393724933859330246137219794125874673014040219586507883662763271245354886600975271623145577443553559 (-14468448159869967799566381/3851750000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 648 43 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2609386483033490818975569403426477256107139193760115047271080982377781420069995435898945827728735003882865986894926250040667512990577351239043394007887048526241324968577435790341521741313016932415238953317455234824301217347226832551263678587310362 (-14514801738592684084234737/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1965995839339925378734048197192880785073178787406513610472080875544995277248016685409325183656943206518969932188114026336030229053884327474308113186244988238679153563275828614148335901074369890885190120116409578182616720240861731016949051248242818 (-3635026266985781874627621/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2126485882407223203982524788714821448597168145318738908763939510589748077740704591728417547482214075578737107077852221474441111377953092998825618448261242084283449777672948222634971745389599366824423074641813918141635572607422316156801482159046786 (-14327303425346334470665437/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2559924845020927956810162914886988952522293581105167621472210108933319441037357315371789816762736525235293374251689787196552764968890349115547332803574442779809695757219947546891777915823540221615199432507592959242381036606727093838631749109453073 (-5817629212007919101973399/1540700000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 648 43 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3278305984640376608932095431734314658635690641774332414888507298200162631059443182767658074865993100429941306153702310924053930649484523348825550198122108319024436881099105976475322803492415890079057536868902739586624105076273682408477590446432525 (-14543612011392335164614441/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2971390329807538029808004343469116048518157766914360459000975873853851501344434247909574819876097940732132333682510894586705052793354336578370552498782548471376741457537674891201250682527080501241869158629155993049189562269208311107976657345228930 (-719296396700321507035467/192587500000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 648 43 7 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree48 packedTree61

private theorem packedTree62OK : packedTree62.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 648 43 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3250414123065473565494900275648433322830978972244818474602080265867649215012145059747609805557003617844522317682992612318563380475367221960090206615504001081469648344302553228284894103322065179941233400701084553967227477230758211962831371024306306 (-180248435519522566197531/48146875000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2930481696604780504741655954813992033808132219136666923631667720691885879011737109122828074896201883115507998320121775033491156892914457749120080889469746933104288549746508737564664851671031079802920186678945962035355202559747690123661888451137666 (-14389343074631324705547297/3851750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2925429868217001202247859774736919210193594591188210390280225610685405818271298097815470011524042375989381007659454922776903428655353492404753299995332148501283490903113595501513846648223266127097308481862707507677890355878113173177618627495043366 (-3632961467812007358834483/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859112256428509360610282360890360353497607057181300851561145194641091175610276163690048052111433589839751146507535062677029551968860826394315580776714206316736641348567872056623408989820833737335538808347916113281666660200568884510930393311539329 (-57275912630713908314511/15407000000000000000000:ℚ) true))))

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 2704511882041258782428467099708101216941206049131843308567592556921685413597554589841798061036014434760351651489976837010803189790660568196791733313009023304717521186614674534534181249216573137179218501107034311094715087272821364269525163566194818 (-725935289106076626023847/192587500000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 648 43 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2734187411430026279429260441841525634156891587950094995721037986176423466671029470029939069092816914043808781468952721464282637999841303510088303745289276695094304647090241519598985980286481187160787237945843587468869938773262746651253558038126720 (-28994025570507353487837891/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2532761464022816826364830987632622363456161257567662709987378206701625725604622736023196751312958171921276741340512438133026514743335895720748060898327333821776787844530781142472412697471275135225216510589062197291186524150193958819007264683765889 (-29073897596643582071972571/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2165650308897154792315097869703629959224655567050964718933175364874105647353920639450446898383790289563018049811906187683615010904083876553344459366748800977028887356958781351275382484944898346780288620135881481434649921932771947172149314981879938 (-3629083083750975472073673/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1603764342385630859724356994416606880317267884447724827759705318019024583694575692159577361889836071838123857633855420730975532443118608728269626313996267458303055638134833246369127701226740580120522628375907445416370613650251929345643296355532930 (-14358672948171314935251879/3851750000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 1738239101096116947850261478679778121541300544043574845752382949286743002194281503352717675279813169131155343476223654350492216011969484926582514170088537157505110844299663015376381540944621632374985370693592260118378107660275075040414959814230146 (-7265088750610431170369421/1925875000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 648 43 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2122771485804933192961677499228988390606208095641019543759132533590803814542688189589482807905750728093217399571958874526825218651705469068030583491141204410519549908195823947347763911810137645541903793746870555390466262062505971718250972586430760 (-29103172608122608592511309/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803485544181052350898244353238214382151810152996937300500532005820768738353128910181567489314373152048804459787714173451721742442350704618066058870221486731132189206317957864737057365301856363585724953771804152518316570713150892011258742090166401 (-7275124132410383991043413/1925875000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2071357812614075518235483401460028392860862303383530295972924274985723052310547299117120056655774687180875497667155995662686827204154936697166033966108413899940947037981963130729846017475648420163944878254140389463827875988089600275836416665772162 (-29087880806249829765587157/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808836938326615072662222674087794875692655478244464205243550939745239497421186065165308633097349016205110614221310334296231816926752732968583942904537443430477222608910632211768920817265778879038600639660636830572175177897691733933444071313035393 (-28885177966735835155778019/7703500000000000000000000:ℚ) true)))

private theorem packedTree68OK : packedTree68.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 2049563329299413846435558366685681531935092505866241190662074406205375284494498480503604909176778891544582546435916431066245666087663444932769650754707531979749339054576787279858542917265401449488128227125663152433367259984076336836953473115631746 (-29080711957141828771276521/7703500000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 648 43 7 :=
  .leaf (decodeClippedLeaf 16 911732799487236035534402916740195495710850998030888381907583766969360931935893024020216594121954857520788673960990977172130884873557770465649515036795906873814193044511006392035998434270872567278938884363319029384104966737744885546535881280815234 (-7153149027002390866591617/1925875000000000000000000:ℚ) true)

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 648 43 7 :=
  .split 0 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 648 43 7 :=
  .split 0 false packedTree67 packedTree72

private theorem packedTree73OK : packedTree73.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 648 43 7 :=
  .split 2 false packedTree66 packedTree73

private theorem packedTree74OK : packedTree74.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 648 43 7 :=
  .split 1 false packedTree63 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 648 43 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2123899552356001368147861452203489370590283291565928505522150429557201010547393720008704594787261915631539256288512135721838353789319512049235839122433354740709044728615056793617135358427469360112709729889066330876243141426550900542294019462525218 (-2879536061177432516543811/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2094903144609064951845031635207849294535938411143304682226519361455638063451619695309332446232343731268655669506691844138689841215291245519608522081614540999376588731913118108548149945345415097514123987791985196158732942496993717651017611925786754 (-14426958706571438029322703/3851750000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 648 43 7 :=
  .split 2 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 648 43 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2185866947249705541828010270616385469438788860087781298878847858659330413413738951658771253288130955869050748066969686395678642018483995808062523691481562511394317764131222230007077305755103185817893070158648760790405089171869256804169867991478562 (-28698591090035288800089141/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2257395024587453194718825707128847125197030409264866858844644041368983762139993150271492582879142292066761552007869844132650691517452071611366914411598515314819748296803997237204328528604536909839274884424231194196580110308746374768595213183062306 (-14383275236455342812331011/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2989293401574261643868421864912280470087458424726012596817903205305599941516102083379508647566612636521040638861688460830674003496777013249336422521439675652587377574753694242125689107709878188525830499324044219581000705686193031489646949773074562 (-1374511382033403263500701/385175000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 648 43 7 :=
  .split 1 true packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 648 43 7 :=
  .split 0 true packedTree62 packedTree79

private theorem packedTree80OK : packedTree80.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree79OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree80 from rfl]
  exact packedTree80OK

private theorem numeric310Clipped331B2S1Grouped4Support16 (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S1Grouped4Support16 (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ))
    (hk : (1740731983/1540700000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(497/160:ℚ), (249/80:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient16 (1740731983/1540700000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (98839/500000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S1Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-86967/1250000:ℚ),(-4300777/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-86967/1250000:ℚ),(-4300777/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (4300777/5000000:ℚ) (86967/1250000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell16Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-60617/400000:ℚ),(-61329/80000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-60617/400000:ℚ),(-61329/80000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (61329/80000:ℚ) (60617/400000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell16Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-38361/125000:ℚ),(-3170441/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-38361/125000:ℚ),(-3170441/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (3170441/5000000:ℚ) (38361/125000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell16Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩

private theorem physical310Clipped331B2S1Grouped4Support16Ordered (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ))
    (hk : (1740731983/1540700000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((18513794583/7703500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S1Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ))
    (hk : (1740731983/1540700000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((1740731983/1540700000:ℚ):ℝ) ((18513794583/7703500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S1Grouped4Support16Ordered

#print axioms solution
