-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G0S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:28:27.209157+00:00
-- url     : https://prove2.me/submissions/c0d3691c-9d14-4cb4-bd32-d67c543148e7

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

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩

private theorem supportGridValid310SharedP25D8N64 : supportGrid310SharedP25D8N64.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords : Array ℕ := #[979942091066408621920329956375947773951934774488824550270503219007996191625486759518010527767881320018745020895406584248803343347437557419329148026684033175824575787281948000046685507606418155912609456332800470319898337349387287139987158011055846860998527025131209724491635403921341702491373790544753376151474011516614482410484929597004532164789012192974102514941758112208733604345418620232619604660022026988926547,
  1001679168683745097246277303128883422043173024729236696402301560908889125755409678173250470169853389811857125680675354830636339217463079736740163373061561799511825143374044671640496786288266283006197901925060691260502276600674838569161186358902222296131410964446799075171211479816833259529423829824039260451633194271990876239998030796852716502328906845218537174602121509760686557374472071399884264834219641089856738,
  951068253823291379768504102220450154756884237631339877357067521448520500688496422426499396518017369880369955212168224447606300524687916957906859382858055516137982028851871178772764644960565088534383115439743854920551886474238529964734653412140684709842416687736838877038166131339169158859387267566393908969143972329753253246279490274531531820317036206638516925399716846268669888184624488367796145696599722362783028,
  1035893742833325326303479052388378765442427426131233416024342837207118897748805109401874379806608810007006919077470321205950661817131829902558740080827215762358931346958236757973690377887180731476368321004997810608473748522702038857153000367818485727096771024624724152219828749002774207451126366438258855343614214188317655767797374567055775975590149283349434352425093500091194382452638505179975115736434868021770902,
  989914024097421375911865182956044300869060649884371591031086878453353461055602596113455369461162128439222503882879363816521201425980528498825226324295294081471452079502542559072908099231107002551346925708115193345833639101791097439222277214492868027323367744077553827911554302971718815804613561432587911110606227707131585758196951040873833038409094661625738710898228229642999319608474360736965413260082919364941453,
  867806444267872182975669555308692450137291869542532451951893062434344145869943063617576125875194859318346526337691639744342366245760840668693295227748867618441074852512273979309455418553514204638579029860781159242650706542258461422246611555614298262054033525146983089774692243020922283022156021840385308286766605961902169056221921286596667169802880481830784739776042272929082294720491485980763772617253169351826358,
  757480210565725730300698871813763384470165608722372900505830562442981300126868631438591165557636950224052091535920217777558411764936152028914145151412301153123070532574011313252519682562174916578157368919284391259677096024707055449095558001543807424915330755023224633654388946995212339881222581912084190935842809738876110344344918767054463407299320551433283196028603973896491280461620169299137742013086860287564034,
  613194810640272131879851269937350632222494599793793908712576725684803695475328452240678967028823946879201100541417184575801676614427273352829070221821856015624304240997202258017243835144661979684753385976338529513577119809214158230553476645883220081894687112177122311093846859078151539900936568317049280790380903335070957881609688164427849033502971011670661914849345987298545869706411677797590738026483812943342421,
  1052114815953960061209870206928940558855664881993974857795288277408760300858876235169883246149875677256979942666223568811495292145034885262144481949972751058102945200327166691249882274924544059131804285209172821922546720135878665831340107603289120704278487792910022288419670034313674806869104752846941683107522689256339043941436869334025836851555622703137552534853028085637988017235073447214950683795505916887754332,
  773359522723129517666522588324266461625304882612034230030396744772161548607615236856424218589487472978279876100881686635342938807709370706243649134803435637028317527875148089191255924363634455128761927833408524978275377466634390818343065511686926776980445912562456384940933897787987473880026518076561915928273752364085354390370289504890047099684054699345839178151807564973127447593920355340303860057491394887461612,
  1090423259033136980684095865499291272027213908135879201859001463535201811856596925898003067190618902542679975030730758836647812578991845903087848728994642701131028544871003362193119253676573705323601660611095804057322044059358368480551825819305385367846794039995565066651777420237910373920955535552907793096555389634949976433323332659110824669870480957693650608161441374063015661591675647530055728557547063060433500,
  614369085182644629177667286511577375825223256549017494155984024223571313849030698075464507486648444842052182917095622677220321286446220799815367508149601407479321300340642928746307398428964491978440239025315807339574235643732368943550958988092495690919334766297442550251672695910051161609315697514814473698555875166173832824413791544958327572131339131318959123504168859559017575958447711551921410042749557735470187,
  606507114787029729088884922480854724437104527238813444975422510267482424353517900306890344754231158037464206359559424007862834874923217723495110479676105671417229241738992083683193983281782862082225213606138151402622292562248264512105420359601203283642387121786000427411549921479755706892900902995312584578892321662119787358436495985405065422692878857929216205081806730188867465657335524942010043184380853190157176,
  620599250905640891616322101742620255416235491363538569804613326075649537140671566804680120430231309157371952706817234492251896235909943692108079124458467561686175856923828959822912415446842668512472115541066590542950501482094079957179746696271315005274116408619821636037625143372231895025868457913715468662741834899852259695595039724470795841793873281659911441517837288485890993375670632251474096194430171757698382,
  608150459733237493248445640090878075214748562803826092939879330998490824253713034026622334432669627261226319820640318109268828749565270828920347397416266514837715581243500674453106569264570449196621476577106614371209034569603598259785278911745962373565380963100249753913938510084229512401841493898056833938147981991220897493020996169106944479537739621515963229566153564473881910784274545885138569224484927097858978,
  613854011361160542556846788591393652844635085335267544647651779762834583515676163155611847117359943695729530675137964642502421869396620260779231723185660669603577036224727336092272927286967956406632754984370162332188144491671304979874791062588948940578332543496700581443325438724899953543172298383783315264607159381272715861188967326047386986293749877337135001525923488771530354234478417905464866620125427050092459,
  673747432747083509280483130328951929220989965197031503216096229607165669251373526013677942952547099917305716342170292528839961733999301733415247227001363235824178915279978537804945200143209911819661612876938088067894391927524690376336767501238699250206555287917194456250324673387911209381520600614204684866882760524919419713160050050184060363425748156230000699508355425257481471304095337048963959341408031791892298,
  1189683421763930259392669121058452771316785479074080780355847193310544438875996378222362500997882708482116238260888695187252727075178335541450268089907320750335063808710278118540725572809316773014113534254889411733262043828189167270712518639031450926220745301255146118325635654383239742385265144295679982811420398455442472304400916026311210493863794739409462736552078556615956816820465702637303591913752236721459539,
  1101730372680208492886305832321205291707632158603322667935177449077222711856590641990152217111714360258882389948698077323334625404500388856486075533688616067985025716481020389009999435427676468623548024975426374938372405803926109870201426114644242572886837844897050072587090187839095598042225052813537765319934618564655997560481182764599352012367368412968285089442777870382549168366630693917824318127471052122002917,
  613804228808900719840893208466704976823846053321878885450490197257480686659195459880742239120640478838951733792106296284130507811843269823384124121572008617431229957601973454580670347359043103560320970900186377146917258969214503608629979817954106447916620949439644038330536222354766580506152889567681715831241330609805533001502253049059805875911062922257038772091802277558153799786655021257957406959229118377296479,
  675788862274766685081406789738043942351420478522520846402781781421830309701589123777858034990850164194276376510383569280645533959876115898796455493467272412871414497277852406224248880637919773717859723759454671836827033933181524459137451272764842962734851655229134299243888597051163440860691816837582844289049620152567440185989250221378886376020528600950168858181816478006271872948917351712541808043253364394254396,
  631264115295990023257190710927283762313281052609701997005352048621231155750096360680542909386907077009959935541187924676224607678193505912198276523366338562092775718628770429289473069263792902266805109904909781147508769370782952635478924792049619070566593130014480956893229892356841023107645931249183395453422020713487584703072130519571111849356252142553637236879522506156893686470008764353925758910745631081393823,
  1150701905849543738371890044426607187110984643121948850822907542899785195371403828590681243598368373900714276213103735634745654790093143996239232279361363088850152797381219078603546753423486285066489161702846312358363879882046261084945760858340744712706292638954008267130153100294120221765341460263973587979709841805373023366573935447480428656874518080988353653985238048562742176808151150755777599725256034285932163,
  688086682895880074790737023528601011995903795073592582663991084954455812858048522612733694420090498833466583504664359912846789757141457940929392038846981681305737502172964402919772386183856376643308928004953356453214107092205195703181517477516413650805538444879839780141693705359492216737873663950719046337521983165491829203525385592092777394478088566517256782608107646338786664003302989082685432715612954514968300,
  633640619010358517404851476371885217927375431688325098376248439150526988352723302916459596861315903846481220030967130887024040596427183088939975906731233523100398569047767153427482208271585674010496735737031914785325274636401796845982091575086977263293000115422153067289968404285143074321222496840860983855395971177023515450483463325577114158841937929339324942689418446924659932751642156137362852216442925766539051,
  624155294928697870666264118414342162726705979022169420241273466531381477408014674148524242766075491643594223002285714921070021102559020539759561530538221364853161255579442088219558889189588939669193535860213432142842080264533930718635854640835963751143730973580762369995396869702459302079776121002534426849138583801837404050657717821048886920096678107283708641569188699330565534060984350278636157127606382107167088,
  1187080434200778503064187029582588634113283845695866878582897473151282951360077231827935359415285770103954969337134241139122816745217563380492539932737506472217627518066447229561736871942171700385496951817483978581928639664665353769126520413988171786911493070898601730642125351287327175340469774417851279348626179430420397887853270405311813512880809868590871997723477981992911988611976508997990391539105694444043364,
  672707921275480380168706520766597280468929173515879683955212592906959144570301776522623251047301120430010191419385463329901523140215074054326051415066135853707637634321285159048523824459509168135387971682337649227662433504370281407100483132195893982662093237900487458013858856569258501608687090858172709105671988469750714361559601966693468806899547455694087495461507490403705577812519070644942518992440437304916143,
  794717735439781799396946843768243049365992579497048912759526255146219228876782691491374610697207781945046534270974209986855092548271760547273442307083352581194927472194687950869315316438695235313247960432161460966408198143049287400902525596410142660705607489613681807871732306032350651701826222071254620115465243701768567326541006020641562696389142361696080581292192782685855208274462909167334753182099546047855227,
  664887131645789673314376841047008644967166304365134418216307848807619942168333376024636762268505109757600241765157864114761375822257951581093011097552242507213162313653916402358011653547011232874471956906998301333824454622286597349667294303158264993434753262687426153272103381698881443925387474423333486708234273010370490727924710527006111675096349759258549728249903887002497529291101535180665508629679920275828207,
  1172333416867682011360477208563415542428237803112095084175431373814490290968528278531782770347346509215175280863848986359280493599641524604780970823160941549531202843011732874163086879519498119701868289132335061375158028896130913838757382316245476171917788805998622588144986288005608675612209669482241558752898448183567285636255241885918885968408470330392755571025426466956475111290524967465400616189923844572515839,
  761511450319847403981541810961809591258935031677933071109131929698872603040012306801214283054412339262949307176853041150301194958491335041437206439832165896062324031119406761694627463832081288084161039589379729042388417494429222724285422209342098111772967102080981828828216826627164840443408110895581427800346075050009885508619977317637480300561301450127510617375216928329201890443845207474039829023481030349448040,
  1017635025931178093379081352374607821645024470509771151104904404979746597446839701998990483252328708718817188711460894415320155514252915066026568131891257489532769181648473714093741950099171609871755206549155945791609217833197724308059521808810672483941854016377929981211355205789078616708122092625285802111465455021632396597745798358765396245384205611477104389807113436793799075035697209870894908528909118275220639,
  1205849967770335804412879694152418381773950266229447475050813132592358249404540668016498606933423278632470439377715724994121596247844191612541067438852656785121111439730501155606384159577249344794733240496607581609013544736170359776891178257007605617880832705755379794134602314954343980063900672891502855479314281531883762339863716502056212904727679339574435454109391164900982198138975453037493501940888823020403482,
  690626476159164770006318327918576967045217848598284989411068109718139377814598644344829247595501684100685881814664333825665972164948624115994899941018832251117264646510785042882086707426111364384091050473737262535128224802899849193117065709145185490140346418716639620742573474747066539713633210137241699980275833265078586471309080755217160532013978852211930031478795371417134602548889603001810807659520679180116058,
  699813392516130617561894062563658660269115790302253473242133342813172516288573763758244711314060675332427234398489493913359925534356755603283031922226231605623615343677136083668571424482422081695692935084082096861388990304236259829863851144409667503819775681460787705445358848586540918208744764550877294645657463545737667200223672799295100141193273116144624488769975214880440098925090375767534723333089850402407481,
  702651987298527364883474407239399044825050524934281902537907507144336712108535144860035089302690859406505742897643776210070729248019234911623008658144209732790926607081742321877339441027689024398692543541964075869800596941658914035010635389461603731576354132671280773882813995563173992967593039651183325971706207342206069493075437307155980706383059062210928703626234386954292504053677282747592020346420422222768037,
  34901749852376683972607538]

private def model : ClippedChartReplay 64 593 40 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 593 40 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269374361636053727903559631040337056794998491287645068782510725726589630527741617982203716118157593048969895943822037647703397052311152423327339211607561942248984423287422437599190643513051015687211107915447182502267299111569760031006564017930496 (-1882779061678950717/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251299380122232507865347737519518573220512191378380586900155537531467684334373245825796813549397318151226664009566639630106361006940672195680821533599674493670985725390178666785983289610195937440129958981860064008507187134796301785057706085613824 (-74894798622615747/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3263626194584804001648148122331841801715834789096755239846628309471904888939269393111688171664370029527308180408219559626219218261343161193035040082628895314142521507668022476564766583654261070161396032713392400322822604974000391862793901608698112 (-1879468825345890399/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248086595324428073353435240361845457092854415385115745366951134118042908312101666858453430419290003328026981422422541213987618279751779451640954924134829069339172216373137651756391683227422993018659009484177113089359160413345073832593705278537984 (-467629944076569177/125000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269374361636053727903559631040337056794998491287645068782510725726589630527741617982203716118157593048969895943822037647703397052311152423327339211607561942248984423287422597460130735358631821793241960419021119445640092590548342009939536286646400 (-470694764959337271/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251299380122232507865347737519518573220512191378380586900155537531467684334373245825796813549397318151226664009566639630106361006940672195680821533599674494388593591745240124770064683465026645103877810862034649680562951746962356183674004399739008 (-1872369974103077499/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3263754163158665632818713044982558446574494638035723970999047749395489110813241737496438640505782951258368078794087306325546155725532939092863718817095454252886317589147081563224838486280271203550775144360157652711471154075190732726508467905265921 (-1879542447274948641/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248086595324428073353435240361845457092854415385115745366951134118042908312101666858453430419290003328026981422422541213987618279751779451640954924134829070092954975483356023757122737728021864553468478774744068548631314345370719279562323874058368 (-374103954319032987/100000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3230254970290475868226274876710460539271389764260018675974492991609137149996489291449308122042438832988964143582971774823003730591483863019504470098296711395743713583124616234501054382585941277751276145249058351764713357235354337221195208107393282 (-232531353972265670373/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251619314580354404927114689978488918482519854739402489975347980410584568957310943212437379843231185106504123994038370916855865413118556746747504079639412241747790549660783942054508466598658995653008520773385757833963967024825495138208015177736450 (-117034637076538874367/31250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266417722361424626842622348282825992991827363031019965531828196036823169193327322438115721421267402765710820392588409429797888286271877924608696269489228381195151418103797989826184504644909587097077191170563791138234316988050463618794938364510338 (-188107635260100933/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3261230736446722852456925175801831467917247369544795928777523062521921645973269269610407625096531795954967018660473526943044862203818809755008780071730970737092544941367022513241446574876308556244358922853437459366448289412149747401904487865725058 (-939044616145986243/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3211288219987051417595469216356244954776680184911270006852621153564619287687938527269344598725069315787402943790697036340727177781862240840126969740451204603196034681416062109259064967830036274573090682106956478677413409954844855395213929716023556 (-231166023722033691/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3226585556738675890071405459472327811740121724283698667222569580390861554144839716153251153993152858362424414086148331409998888767309010262148451396429984088294551161902840538186907698244295644024233920433656823656482190989982484210327122977128708 (-1858137648398633949/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3207039496634462898917827209471152921256092584949446236107472659823908981725319192150179264948562427812352426845520520801515983312417685785397533784893724507009203064272042757521279015945665932084445294683276444968956965680866216350825772119842946 (-923440711814563467/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267674226331120354236526342693739382599703902863167992083023089812728005343159428172650509360441839916700210425304621115282102287899903592388379144834700655342236594238323264373929439179599924559433458639117315526953761960587710944291948511265031 (-1881799992290251011/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238370360606192662527529423194682418561906207155173752861958266347972149466498689674436281385379838024335083016481362973436806334211666040507419906886688448146038321040456426858487071604631270701251085873327878573466344602759926838566861722779913 (-1864924355826766011/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262274593268644900737608119607539078106569239398453553454047068304754220546136028348874702905978583910536739907975496511977269642887390900951520252157067341528532722363257259593896361658708580555975224894610900946300615100479183295934551478403339 (-29354537034818817/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3241245446938675708306687488704558131030004076301770152892648808298536201805167091801107720805138111158012658887767728842265268892200893558476695196293586171082943171303363274544961700323040669196964149987283562179755988174662933481114339064578309 (-186658004226329769/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219002227090226086147793485046499522527953974507756869415930960651212422554216658765184450723669763818601485850580044563057043730241318256964999490245585856729801276002498086237563331615861260138641288080153157524585397321825707317805956181106818 (-11586065974559217/3125000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3250615075141058481626756252997837065615964992021811465497616743276246412712118884674723920305091115382500211020714813040287001953166293575466860605360005267800165555036582811814933284872958204422458003719845178165306899946518199898564020482158850 (-233996984522616124533/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2884603595411262494667621464730713467557152938326276887621184587512351366807121028786150319400734660867813166889435247661702567496164887504471859728044935135937760214696386432003255176310668707744844490428657437362110506991912271778233728569868548 (-1882432678898917378581/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2730097105514081430400734505270847865901431781007814051827763248542662585486981814750241607571651216207921701005852224314900034844281229756123524827716854640747716873332535617035242407857381817980448604667608066707789719841335500182028421119959170 (-1881501846283340649663/500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3179906564499133614775995403992192978187457242904178976401548026359761083280588042899896701766954386604956091910047888702317638032919864948262115029498241033396461057327141182432388503389770374709596332133451242345806398670117660235705149581852935 (-1831256026682480103/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3211379774950846362673502908933311150035183956160282284049298100482340080659849223724455828297899570264397544165068558273359456438643336984024631098183322293958809656721738559259119409560381622545653607581016343929048993003020936415531193914523909 (-924690470131520601/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3235039088317547619779169247182442102898661803672442679759024089036646238373014361315331983572441550119363409008815241532455269752267477945583287786016967310422498521191479656796493361099105683443083012036749237919048803322244249367981919608574081 (-46575149431168878219/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2888989195388244056250906515770245853799594590044608625143225053802056130650368871674608372411446900328158243159871802704589081249868117919235596547689766541440335352991700859415070811532183330946584753804610257130767322055130421122002746372223236 (-1874514408164893203681/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2539499909358144271212128085160549421029769214163187348729565992033730177093676479278526383571275028568712542502630768206083243476577631128742111994699849558030020598488031914531416020063777325907038625846591246139858531285731833333466772530114690 (-467841795029245460181/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3260303074985679995114331437770294476686250186281532881094728458930898987368920810870150668086263397269467190497948579945023257288108773241528508605763933118385708679715569308343871982349175142549458581660176484793548980500849949784422687080087815 (-938777515353278241/250000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269352872917666897753544840321290683548608291677865909022252803065045689562470432267999199557329320457099805356736052959611243366131793679904108869327182092710166639952046637093171639079078316223728839135430489866272414147422167875616776765997320 (-1882766698008902373/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242435869843464826907416746981253268707708786448341975368044841584744547393592370445266385413655388968307202154550987428539155919158590108844875687497149509223240989414634172965645272343207425536011614185426105631908879502245750599349894794608909 (-93363280602265209459/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3230405000615215263831478557199514461095710137734734957717226869917204786334234898946185470453307831805890228512875129079079094160846549918532351255179611722614553272005580527275724549888404441563793151008946150624389201799894851796223473173299471 (-930168632727863937/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230826726481163838266180087322808027472591237690311506762937676481198359974794451544586869356049790851876655185330668125532613399027774227523248049707264467692812294753280455295094004014039793572133124565953644955160324725233497505615949703176465 (-232572514529319604977/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2543155387801656911086755096181546061633047860639674512393641115758314078315711763468215600035514390114131969409824215979759448161819599011766677633768547723886967529056140603385480179163488181443927447832225042000570109412176817807500642993414273 (-940192128881645226021/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2913481593808153739805954435515231259518263259742399808339527313518101701788143780676425106117495655267260565455894782805423442868057072080187447595129607463569649448513311225851114590282878998867925230266192378164748303676644328466395695090422031 (-934432405394151049803/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3219681531060575560503254532300847108890722017918615477570509213018186292565704811713717580019665820081594094323875383560681373656515072037868119660932859716982200961923757112767568910708891472011441309022600299743865976620494715310980249870336269 (-231770219929907499843/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081638160422723987558773714941520486294786391551861630082011086427875173150797883995578053697966811001217041267347615522945387186562001915920411678329066066034858503456099584751471036375879130496066357540864242415676927461668577282653440422609167 (-1872498516974646035499/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269844170137326987911176338610727397251151446542539907467356672318417959143144350104857659082108933901020053251991031345186885578473483349651349285354193137852494800090986997451879001718868694933470355213286788787616387332871588944154335570374931 (-188304958932564238707/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250036989546045182611325050008259986891219340656994381882680450117953947912007151349587748238024094903488543327620625413698124299165082454192778646014266298191917440107404695289058411532753596282293672671188185426842081721736745590502095685845268 (-18716429298529377759/5000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235532000446953063012816796048805538858821592676471074632099726348610702394512947219576707177506612152714577119787493127995724452703519558497016735925116680284069597866462160994368181125609217034319124181753838723757372852706585362664048618799382 (-1863289752615805569/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2103055782036652771585695439784406368281103241390109590713625126727475441646047772913661510963748105219400117169185854603853042698212775668948372973019744337827401635782408233572365588864385413854531472745096505597375994422731377416150040141299992 (-1882597002355198525353/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146938155998573017711233852002623247268315159494626897794580274701199252853557050436721670960034671032666866073461492947660383634302614137382078101341672351945951642817894306315492236859209092460955936675212832849990890888184692175871834916290838 (-1854830547199192641/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2933454354742207376773415729105690350540982362366843255408309745034913564873944445102497278074917995910012703646437807084210002113774211438706046992296690607545376002951245090220907389118840876341887514252323661980611133941745787254131978542338328 (-375137664093018707709/100000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3164816743649800758363775674016147576787366425093344151374306147266263684127758756637194544773692113505357862994830068153039298735360947556997132544558662969113416794479511507712568766127302131376071483074279113419523921252467253846968082982195331 (-1881692598075322149/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2321139002529685744344136367939993914015918252025657112317685371133861906258744451890993232350620711773564755110339310923229483880589165417807340099066572760745091686811097096138029538123438467948840334665465570808735462631110169145651776540336259 (-1864280746667420518863/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1438179441399915984093752891136391724503654301456967091255931004898686552031613280759089511202917915175166961243696279924950699673596744630646376061706586231303301879975522570717971590280587528869181295820510413463235057965230606074499750754615581 (-933291109936832557887/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2829218051701438643673541951922722593332453429940646715714794245971724701601288993454649843715132154199837698653965835922271154580674329550500822912366121665113821396129131478602111585468253811524681107800825091298184446668671737650415899669028995 (-1875461284388423967/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3018273634176812199327911680665798873082473836350335866410203271588967012141298245843333145208143177277789839363361840635354369470449514859112384166348119367576347964371380574371614153859778728473814144097014191638575886868291597392287088280486170 (-934091430873032037921/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946165607214374167657889999285303728303646820919427378656105655326018465483950734519090249141995810788817029401182594671854992900656422593014088284628426760016567185752413320265064740086764079717069753716206216633726493995580703500230755097239840 (-235002698666918968677/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2195046146336780427476215254134114211347095701130792123340196601955791726082701381324335893421267279722797181690864664415088607213509787633327521014908379357612885697040491058021130152486017815611400394542404336297926425124146701841892188453814556 (-935643262023754723149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1261000269849717995970355822146665160827833272875608909650219167503967731010046695170567280943424909382866705879488373051856475224631618046728328497447592065421105189272646253494250597497627551098156304426719533718569192370949374089474740502401307 (-1872008703367634631177/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2860906487947131683038714532131058530667626282367627425851988396449416333789883804403166359909524343844875798009575281708098823149459519363951106737554135934400424558193028847260627797603874634352564920231351410575373386065682097542184295159390339 (-1877429353495689501/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2299985716524766678954330094491796323293285966089241091105645646142611092183371508698318718933135867128519113980224438260671919695492799973409232669108773508729114742341619201005295447671931798799107780594914505576242778751303764473523319706218627 (-1866342568068983048043/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589860255993438891524001916646127443283097557775140255807670967942494729067602519846430767562505559962164934561346082446094595249792709375979986787006816683665476903908504813901847109947209657479861676653708872056486269244380170812890408970367260 (-232605810074426727711/62500000000000000000:ℚ) true)))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3223349069233316823607100581374827974135306579603445343344982326778008319879868131362695713187427897731394090174852163753284105457034961192780134821656940964248369237130112381071524126226559227611292800499490590749024556945127647916147887324385559 (-928136921748727154847/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3033035758582472774215736042057125101588440195891045683637926508944915600068555089518254472001789471028166844560329207219181953108823423052595148056404315302731864090430668913276059733543600959644185621917236855775602471320201905694030755356147997 (-1874089948393096089/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2747837123490376414285802030941608625996579587304789621715706929293343546841976093619693202835364300951942913245260467675383596292858511445894160456048190818866913072974603346514495897858268082058724728960981365781944394828582780816777601513095299 (-92539636798759671/25000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3239568779918914835193372114352973895893690678282255486001873515761285002229115911755003144461834852523285137195859056938967320192402198136195229155549918454704164416516771186161766981251446116915308162129494849781042762990722025764912174653460757 (-932807255739452837643/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130180576180010679025625109473824759708927090299229679521929322055622961550807747092803799263471075220042506396724578654413528759356714203900347301970993543772872019251040691079198625715364905518267691134395495299119343446565196202544949017424154 (-930178490053949379099/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2814689464082517262769242322046323457515896248346452461227338992985092351263168933379568595771753359538759506959934010311363395816389636280361209357980734097055818919423052869310927711927964662988130291348535519123592558900291921971151942463836444 (-935222240077643618307/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3100779685635697753838294593873551832716266763027614860828020725492006226010202795627783285332959811478625689615377730740669699392751638976268938598059812826549531978674448046407525160130338817694099753240581077410735977389525394821407446213087511 (-1875090256453787062269/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3216741145071126823896642687100295684293335490324863521894831043860054403377168034363288897210971138241903725641479233057367858350923973629118015597315391908277382943913068345637508976733674748564332153161717175209042666438010738228249059218116739 (-463117115401943426211/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1793491779408979513569187933071765013081567918500265767354540252596732759411075605067222576844909236917486500013993334763701368282768356242649839933110312852651579426236518501693757416568163382408604346632092424522306224556441984980216513665560861 (-232711519030914102723/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2688184389153616958048804217755333584006701665211313913659227105198856835438474356720281000693444806330662254724910623078022227353489904326899748874414957295050768756722680087141358171412129442352898058313538375699648992329326160758471412601675907 (-116125475948890544019/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269400877412197529418292400558919041941881280816402428600264784025997497882851299062349476357060233963526883179802862263816107682506712217202298978927981896872913928274579420322308396278987643218978457638811830545096154192829519064295116569628949 (-94139715688932678333/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3008483400126530270257305361565957005377451980031817353986500087655223854315798414966980250435832644596369750330913399516337276164961113587668109831886751606735341558485980050348366788046092685726324501849541815826351668069547062525849413448163610 (-46948928667456105999/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1724832328764733569609274629810158591475529430643829566355311146498594636425625955872241556557381998018113404334401667318277781015276267990928770024079263833933291058684730520404799284481428204447796485637903119677812817705144898960633992838476059 (-374855504692556947971/100000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3219941557576526623332364232259074162377734531618090481135463208727690870583536631982641818499322901072691884704127186037110248368134897303948515908205427786514926389977049278506313280148548117409877554766487537787919459773182693376201159758835985 (-37086230644542527241/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3186857917451547907672154677470473863265338767693506120155776134525610955696631194151376095485537062241854155759710696921154979435204341578420358443363705614759040883010901087670856281712559160219712370068432128871163575400663637444326574781235473 (-936757425533877767637/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3222550626598841987034534426204166122822800659851832749187258732935397110466733124926703416153386759165855284543203164792889400919766463021828623776910943323962095062148498946499388499100820512319568986343060456648480533247923456168164331045196065 (-930617301576082213257/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808401459680898869282669671982836453343973690439438928183280735502880542312730207000559509047833934285525138104417985556238755510384134335458873069249402243217163797269083180895408583531109348386435777068028884319238401263231575906599377254891809 (-58430385033573335331/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2070418794690951452645000176085401007033776866676021621997365022686034024188960771722344162472052523535759777543224869146063777292527739070614477884044446387657838021989480131043511592270294182189566757513879785375611803162685774547114406704881794 (-46835592005784084303/12500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3156144495988144703652191770787710981251877398457253953330857491128541104405717343794442491427896832917212281807687163793368262388415552537436032688874878036678975326921849140515812785130721012197598895582448642061339985958666468096232461299106066 (-47041937046276521517/12500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1523990067042784033478355303598162526577122150885977017145819129307212402380501053410114160779781989251893488363558614308138215945172143068620461791417232180159068953776687020619952379461485931145042092245675689595353016680973685346147944419807521 (-187873060530401490297/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383475285414952373329909515310512793547363253887640344151872219529725635097595357504444283954150297008846380969825296463175834945503891582505058870399607548114005099966812106622405672013021686440740220264334563365687578028683906891508347133575459 (-1869475248608499676527/500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2541185432334574291487787533020022744098247156367032231758393604061052294625150215383895685234255361459523376217773116490473932201091637261493828669038430461523664970772080038971283565301812302893348030790953232654457348002281615066041356938395940 (-7347975379442111511/1953125000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1865338228388965372812489329411528006988912571860686045748271533923286040764174640032754378685705305939850705121384739599140905364580292411100329699127546887773779316795069775894177148069349558836071481896836915971878416842927915878320203157950753 (-187624155141376617669/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294458088841497919727179133537521181580605884989825099617595453450427993321590672023374479899075434366020542622177054385907815270171633960819233566348150515021325953413663167572932349659029896862228890504581536404810787611164668938628357525852450 (-93960568204599039561/25000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2136598577467970233352249181376052537385232575495806063818739289628559257659966783548003059756457919093165324938044781474067934922479113559330373205272577286183528344532126552834425592171788460155573544001368372455579661106618600777166922548343076 (-940101919005374308209/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2149246472453643135407592024760625948657595926116492997797129759345639918058691413468855908612562801893245176086234940906550666656497005581132742030357560388942416669034800951742412673569714238156319983440711376455288394920899059096334952107688228 (-1876409049381275837961/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1026192705422560730852294575987806115611888314384867336520198084619731638354975151585929153531453707899430399612673759755566420986536782448682737076026462128187000520835987516551906146805507334941528043193971569516461936959448808512105449608188193 (-7355595735077659983/1953125000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 865460920785139225545871354058355790064093498456625542973012230433254492023409096643469274651729126162932808002982706513319414342272943177739102342444953794508459744605138880737767068300868686214417094692103594457054746996828229917857376601723010 (-469321421795138527713/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1385675704130871354914341702189599827998623915284023787360000402703269037524831848968049251376259079342625644553343087734360435903559748552784715046005413324900774781008555725321530203413633860762480607394006580806010985250165747418759305410146597 (-469098455525277332643/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 728047755651988773843542418852714215990203639912306616616633761295955445864007272761060604355424224991638052246597131843309589513135563119132332010691299080673656216041427971526967170119293358432609917349485279869820571762948657326598093353963813 (-1866248563879736098923/500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3148120947152468531859187266563378765494895615142307239831352772038087858064429844020023434342230364860064968561010720230582242054042668459719367652809848330978368941423685656722511287903951327913077166610838422189452786916187732969679708695011622 (-1858312160078640668043/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242459885114195790271262552336285387860387351703146422529536498051685289012048455353664718444250112927942936489014813685976708625285787621691109242560932183235390776645985225706174338018162341623896956871715630654241307402377111143965200604762242 (-93363973470914856753/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2861286773145256877599863723394829870575146431669587263715263955614786924019297922950414974060594690352391819322230156937010728656966183001426689895299798477017548925364324560019534886588016211234010220574270231058290356733353720592172918157304101 (-1852507290787980018741/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226417215421177214068607684200264542958127860906153482285129896801634459385960164988635214796595307272303730411814480199564332256665787036609930822010718667277098559613893921554896098568601043464626393208086122340243865577463524484439512289583398 (-232255089954784022889/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2963034239798952724962517889600571449868119224671153285463928708777600541074034780829926473111145652221848937375446095030010031680051094088428357041643697518930163373483632501859610259128738755538462662068414873637769105522037707978695125534368038 (-187772268705829296387/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2910715904587459403641711881058195421165392097202456983600754366567200749139705901579227215040401968818654880984332525754525642916982147464014769586331022863042815374454085713078825153283031706109604233598994041204889994937222594552278888373068069 (-234409747947541032819/62500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2199692450049928980233759964483286253608444642367788799063863469434533327195973542898086956276160505221747174230837776993438044594912516523804928340081292367843903365048245898003513926475844926843991090197207989565585424329837594892110391120097574 (-376346296485564765567/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2261507131784960847323745777919065582450598989374217058972030963686959599545417473599419656351126308515323948053231327154193948956060734684136361311062416055616481860405303752404279005926924455119844074736815577554643235930377610773304987646697602 (-940450037570516881113/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2981029752125138364956024987230685402866744596006912021314708067683348556441087160850102992754078108424642744160141870946643303844143880217817181694819586705972138719562930867869991085739256732661113621887482239476216103121521994442761407575114022 (-939137038223192333991/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2509353607731643084108783928078076950208838183683901295843367188341460087826344054771377488421426234013186951621639771494712160403922289937089441780289741417254765797520601289559635716024720349405866048319805002015593079295789658307739398980895012 (-468235335869159220549/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1435788906131865740237530986234969140097088959833251850299778301289039420612230625527088154282332147245428422465955456675336733375749655787625725928020520053544534692459582316533214063440602681828496954181914743736110741919719210644666889795924257 (-466867692175120608849/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1203706866557217234525196228905100507421936836774593708493398064200162612424496509464868609624944345127301584503468504150130806585856814936376551647913311453913799227917971955712517462582766817151081408199974603459596905253339396315046309330276482 (-1881884920478977437351/500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3243587899571401140944343540823016205971392790384083694766457112042687668331152818124511178152189212124092911956454296935951444187067145258048070144970053252609966034138748929698165771751733874591495823484315344879851659443563184961715011258478723 (-466982258152072321167/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3201778667669303076135667979452475110950514617528139119233134465146485809282507618631007898515634284837438953000729281362036300508017264023225607677603848181392096243642341069130523513300685270672603617227134639592026212167154506085192343243096341 (-1843851787019085051/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2996124469797570447734203832177425323616335703785849716966841210652627002135448167727833755024481244278956553057354671157787796084416416271186038897193098812986120427455823926736658221855478030725497817078628912682447181732105990285034438426263834 (-74108447138331171/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896000534423623167200692060424151702099067485308239388703202586746213168285482524508448868740830655529887329902246487421486490829257527604711716226788415757171716300827469267655512858240168598525956280435288166263468242122593765317582400002097436 (-468099765154534872627/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2464961666301785197646276691468520334080312093058411459801172447532524960084355649692245856503461020779734971420699787501349959735040383227562642356645033338278523624953115116686071804065419205038966473887840938138693349893764504015104126322901261 (-931587209812406439/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2615149470788696028834876025627857596904269780113234878103398089290409657103082050565699936741421930372432727228840693932424356582297553708153011627260730104947385304203812672596651453131399238720772331775549799636690803221599462039978205415383171 (-372611283559103259/100000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2889161990731008599473582616345344853814575313697756236007081363484310657435452169701613898784936548501745082836431988025222959785196609699850672904063980670857705068560140928377517562625501329914689307931995359369692137411341552826494989700595985 (-1866627050055843129/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2707927442199845094675748379492923897765136730487898118219326911447293584010197412953514928301236871691293157246950218004675353081734217171232569685356390042384811392116581748181517688897057493172009749695990407772285513040145251994600876236976257 (-116696193123334599/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1063545724116710232693979247885868561616415585882498690799405272930557821340778963751781432573797862534595601511297177338301720636399938303771083622807429668762421000572501024691245723899704837820466160631661948437901559429264348803016668275450151 (-93576402558641751327/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2420237001370498370783111791552505781136206590552937214096847716126618355650134242924376746200192247032013837522318453079062526274677566635238836778489262013333292287624820092919066457561066984796339381367669942743303446388020096114771058518556943 (-1874779342017116211/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2208258374137698101283602521650097919664364787523096160820131838377489617365829883887898334300233789982694003276790115299384345055652780805301086144751061991363925985254578219702550612994589625589669842556043292365380541844913385086837984203800849 (-1863815451773056473/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1857605102838158934058731012188493580672634409261080577038948664984976119438460688684680105365871888052869238302332849860381241737038062764284863716173267491626477998836074634321780485998048412113068870382973879072443457011643321355646499428880658 (-373746985284768987981/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1188195762639770013585718082286166172928175363593223351596951586661827567964882809550510694711172247557338464513023798319399251198002590156071778530279145669824480737114606494254415908518566550505242372196931001659476453191220281013036775566053671 (-1856105809230166670601/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1866138494308636637572309094213172701578424908647260137854572831162498734073819238941205142282338084763090166807427665982777317839510121797486416284530807318280044601098944835130744984634051003531939184229637535195334728967226866134666003852722447 (-1829603754663420057/500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2459819533202916981498134414870048828603069657007073777257479396670896052767961814828842476792734885395547053020036034774878960312587205023491947556900501958154497059722134380464431391700763654600499863713466456076884834461983865226262885921882385 (-927955702922270457/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2578272720234801047764402446867352351092047308870925130631121244980200456988253561011173800931308222536162079005125949281450138338208489365264405112981067299660429719099427838557084587522885792165316194509392801171536540884812405162963391812649234 (-235377182210397302139/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1862659457778281715967863875774208610036094905702767954099391700737084107565599827393564279405732983260006810332501127777080256681415800417373272335764902084763559718603608066751099168331182095743346373039348210296628382025008546338251170159427855 (-27920137759383/7629394531250:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2571165945242851582339660883933315348753929796406251903914021417747711743765923444887555668140312190481866472215643352916662079596786788832445535886096790918781646571865549484207826696013889711483337993493206677982362959090593925429328847053422865 (-46789780585637834901/12500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2151458377866299976757263085276828253878903156162469590321324701140725968384356354054973631366303008137600489615576729688949749903416382523645947761955766570430468526460825884331252406200331794861169887233773200968018232520879392307027355438727442 (-467369818023021499071/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 506680746426213605548030214337431877775263700157639416093219870635380810663584785272765382400579248094387861680066439420890845876404941924757047777450130593739768791465126988965579622425612419534721585882384710584755028452156483148378577514025255 (-930779617929296655423/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1536311151180451696289252675536706733989376862888592467727151783084082355274567580341106978980954105226832579579328799558210426388761388338894420017059701633292221447712529761305256303205461017841945302898360082578789908871260593771041453036699919 (-924157424848218551607/250000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤593) (j : Fin n) :
    Fin 593 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough593 : ∀ j : Fin 17,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
  by_cases h593 : j.val<593
  · let offset : Fin 17 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough593 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269374361636053727903559631040337056794998491287645068782510725726589630527741617982203716118157593048969895943822037647703397052311152423327339211607561942248984423287422437599190643513051015687211107915447182502267299111569760031006564017930496 (-1882779061678950717/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251299380122232507865347737519518573220512191378380586900155537531467684334373245825796813549397318151226664009566639630106361006940672195680821533599674493670985725390178666785983289610195937440129958981860064008507187134796301785057706085613824 (-74894798622615747/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3263626194584804001648148122331841801715834789096755239846628309471904888939269393111688171664370029527308180408219559626219218261343161193035040082628895314142521507668022476564766583654261070161396032713392400322822604974000391862793901608698112 (-1879468825345890399/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248086595324428073353435240361845457092854415385115745366951134118042908312101666858453430419290003328026981422422541213987618279751779451640954924134829069339172216373137651756391683227422993018659009484177113089359160413345073832593705278537984 (-467629944076569177/125000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269374361636053727903559631040337056794998491287645068782510725726589630527741617982203716118157593048969895943822037647703397052311152423327339211607561942248984423287422597460130735358631821793241960419021119445640092590548342009939536286646400 (-470694764959337271/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251299380122232507865347737519518573220512191378380586900155537531467684334373245825796813549397318151226664009566639630106361006940672195680821533599674494388593591745240124770064683465026645103877810862034649680562951746962356183674004399739008 (-1872369974103077499/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3263754163158665632818713044982558446574494638035723970999047749395489110813241737496438640505782951258368078794087306325546155725532939092863718817095454252886317589147081563224838486280271203550775144360157652711471154075190732726508467905265921 (-1879542447274948641/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3248086595324428073353435240361845457092854415385115745366951134118042908312101666858453430419290003328026981422422541213987618279751779451640954924134829070092954975483356023757122737728021864553468478774744068548631314345370719279562323874058368 (-374103954319032987/100000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 593 40 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 3230254970290475868226274876710460539271389764260018675974492991609137149996489291449308122042438832988964143582971774823003730591483863019504470098296711395743713583124616234501054382585941277751276145249058351764713357235354337221195208107393282 (-232531353972265670373/62500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 3251619314580354404927114689978488918482519854739402489975347980410584568957310943212437379843231185106504123994038370916855865413118556746747504079639412241747790549660783942054508466598658995653008520773385757833963967024825495138208015177736450 (-117034637076538874367/31250000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266417722361424626842622348282825992991827363031019965531828196036823169193327322438115721421267402765710820392588409429797888286271877924608696269489228381195151418103797989826184504644909587097077191170563791138234316988050463618794938364510338 (-188107635260100933/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3261230736446722852456925175801831467917247369544795928777523062521921645973269269610407625096531795954967018660473526943044862203818809755008780071730970737092544941367022513241446574876308556244358922853437459366448289412149747401904487865725058 (-939044616145986243/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3211288219987051417595469216356244954776680184911270006852621153564619287687938527269344598725069315787402943790697036340727177781862240840126969740451204603196034681416062109259064967830036274573090682106956478677413409954844855395213929716023556 (-231166023722033691/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3226585556738675890071405459472327811740121724283698667222569580390861554144839716153251153993152858362424414086148331409998888767309010262148451396429984088294551161902840538186907698244295644024233920433656823656482190989982484210327122977128708 (-1858137648398633949/500000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 3207039496634462898917827209471152921256092584949446236107472659823908981725319192150179264948562427812352426845520520801515983312417685785397533784893724507009203064272042757521279015945665932084445294683276444968956965680866216350825772119842946 (-923440711814563467/250000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 3267674226331120354236526342693739382599703902863167992083023089812728005343159428172650509360441839916700210425304621115282102287899903592388379144834700655342236594238323264373929439179599924559433458639117315526953761960587710944291948511265031 (-1881799992290251011/500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238370360606192662527529423194682418561906207155173752861958266347972149466498689674436281385379838024335083016481362973436806334211666040507419906886688448146038321040456426858487071604631270701251085873327878573466344602759926838566861722779913 (-1864924355826766011/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262274593268644900737608119607539078106569239398453553454047068304754220546136028348874702905978583910536739907975496511977269642887390900951520252157067341528532722363257259593896361658708580555975224894610900946300615100479183295934551478403339 (-29354537034818817/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3241245446938675708306687488704558131030004076301770152892648808298536201805167091801107720805138111158012658887767728842265268892200893558476695196293586171082943171303363274544961700323040669196964149987283562179755988174662933481114339064578309 (-186658004226329769/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219002227090226086147793485046499522527953974507756869415930960651212422554216658765184450723669763818601485850580044563057043730241318256964999490245585856729801276002498086237563331615861260138641288080153157524585397321825707317805956181106818 (-11586065974559217/3125000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3250615075141058481626756252997837065615964992021811465497616743276246412712118884674723920305091115382500211020714813040287001953166293575466860605360005267800165555036582811814933284872958204422458003719845178165306899946518199898564020482158850 (-233996984522616124533/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2884603595411262494667621464730713467557152938326276887621184587512351366807121028786150319400734660867813166889435247661702567496164887504471859728044935135937760214696386432003255176310668707744844490428657437362110506991912271778233728569868548 (-1882432678898917378581/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2730097105514081430400734505270847865901431781007814051827763248542662585486981814750241607571651216207921701005852224314900034844281229756123524827716854640747716873332535617035242407857381817980448604667608066707789719841335500182028421119959170 (-1881501846283340649663/500000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 593 40 4 :=
  .split 1 false packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 3179906564499133614775995403992192978187457242904178976401548026359761083280588042899896701766954386604956091910047888702317638032919864948262115029498241033396461057327141182432388503389770374709596332133451242345806398670117660235705149581852935 (-1831256026682480103/500000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3211379774950846362673502908933311150035183956160282284049298100482340080659849223724455828297899570264397544165068558273359456438643336984024631098183322293958809656721738559259119409560381622545653607581016343929048993003020936415531193914523909 (-924690470131520601/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3235039088317547619779169247182442102898661803672442679759024089036646238373014361315331983572441550119363409008815241532455269752267477945583287786016967310422498521191479656796493361099105683443083012036749237919048803322244249367981919608574081 (-46575149431168878219/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2888989195388244056250906515770245853799594590044608625143225053802056130650368871674608372411446900328158243159871802704589081249868117919235596547689766541440335352991700859415070811532183330946584753804610257130767322055130421122002746372223236 (-1874514408164893203681/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2539499909358144271212128085160549421029769214163187348729565992033730177093676479278526383571275028568712542502630768206083243476577631128742111994699849558030020598488031914531416020063777325907038625846591246139858531285731833333466772530114690 (-467841795029245460181/125000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 593 40 4 :=
  .split 1 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 3260303074985679995114331437770294476686250186281532881094728458930898987368920810870150668086263397269467190497948579945023257288108773241528508605763933118385708679715569308343871982349175142549458581660176484793548980500849949784422687080087815 (-938777515353278241/250000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 593 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269352872917666897753544840321290683548608291677865909022252803065045689562470432267999199557329320457099805356736052959611243366131793679904108869327182092710166639952046637093171639079078316223728839135430489866272414147422167875616776765997320 (-1882766698008902373/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242435869843464826907416746981253268707708786448341975368044841584744547393592370445266385413655388968307202154550987428539155919158590108844875687497149509223240989414634172965645272343207425536011614185426105631908879502245750599349894794608909 (-93363280602265209459/25000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 593 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3230405000615215263831478557199514461095710137734734957717226869917204786334234898946185470453307831805890228512875129079079094160846549918532351255179611722614553272005580527275724549888404441563793151008946150624389201799894851796223473173299471 (-930168632727863937/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230826726481163838266180087322808027472591237690311506762937676481198359974794451544586869356049790851876655185330668125532613399027774227523248049707264467692812294753280455295094004014039793572133124565953644955160324725233497505615949703176465 (-232572514529319604977/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2543155387801656911086755096181546061633047860639674512393641115758314078315711763468215600035514390114131969409824215979759448161819599011766677633768547723886967529056140603385480179163488181443927447832225042000570109412176817807500642993414273 (-940192128881645226021/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2913481593808153739805954435515231259518263259742399808339527313518101701788143780676425106117495655267260565455894782805423442868057072080187447595129607463569649448513311225851114590282878998867925230266192378164748303676644328466395695090422031 (-934432405394151049803/250000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3219681531060575560503254532300847108890722017918615477570509213018186292565704811713717580019665820081594094323875383560681373656515072037868119660932859716982200961923757112767568910708891472011441309022600299743865976620494715310980249870336269 (-231770219929907499843/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081638160422723987558773714941520486294786391551861630082011086427875173150797883995578053697966811001217041267347615522945387186562001915920411678329066066034858503456099584751471036375879130496066357540864242415676927461668577282653440422609167 (-1872498516974646035499/500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269844170137326987911176338610727397251151446542539907467356672318417959143144350104857659082108933901020053251991031345186885578473483349651349285354193137852494800090986997451879001718868694933470355213286788787616387332871588944154335570374931 (-188304958932564238707/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250036989546045182611325050008259986891219340656994381882680450117953947912007151349587748238024094903488543327620625413698124299165082454192778646014266298191917440107404695289058411532753596282293672671188185426842081721736745590502095685845268 (-18716429298529377759/5000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235532000446953063012816796048805538858821592676471074632099726348610702394512947219576707177506612152714577119787493127995724452703519558497016735925116680284069597866462160994368181125609217034319124181753838723757372852706585362664048618799382 (-1863289752615805569/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2103055782036652771585695439784406368281103241390109590713625126727475441646047772913661510963748105219400117169185854603853042698212775668948372973019744337827401635782408233572365588864385413854531472745096505597375994422731377416150040141299992 (-1882597002355198525353/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146938155998573017711233852002623247268315159494626897794580274701199252853557050436721670960034671032666866073461492947660383634302614137382078101341672351945951642817894306315492236859209092460955936675212832849990890888184692175871834916290838 (-1854830547199192641/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2933454354742207376773415729105690350540982362366843255408309745034913564873944445102497278074917995910012703646437807084210002113774211438706046992296690607545376002951245090220907389118840876341887514252323661980611133941745787254131978542338328 (-375137664093018707709/100000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 593 40 4 :=
  .split 0 false packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3164816743649800758363775674016147576787366425093344151374306147266263684127758756637194544773692113505357862994830068153039298735360947556997132544558662969113416794479511507712568766127302131376071483074279113419523921252467253846968082982195331 (-1881692598075322149/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2321139002529685744344136367939993914015918252025657112317685371133861906258744451890993232350620711773564755110339310923229483880589165417807340099066572760745091686811097096138029538123438467948840334665465570808735462631110169145651776540336259 (-1864280746667420518863/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1438179441399915984093752891136391724503654301456967091255931004898686552031613280759089511202917915175166961243696279924950699673596744630646376061706586231303301879975522570717971590280587528869181295820510413463235057965230606074499750754615581 (-933291109936832557887/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2829218051701438643673541951922722593332453429940646715714794245971724701601288993454649843715132154199837698653965835922271154580674329550500822912366121665113821396129131478602111585468253811524681107800825091298184446668671737650415899669028995 (-1875461284388423967/500000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 593 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3018273634176812199327911680665798873082473836350335866410203271588967012141298245843333145208143177277789839363361840635354369470449514859112384166348119367576347964371380574371614153859778728473814144097014191638575886868291597392287088280486170 (-934091430873032037921/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1946165607214374167657889999285303728303646820919427378656105655326018465483950734519090249141995810788817029401182594671854992900656422593014088284628426760016567185752413320265064740086764079717069753716206216633726493995580703500230755097239840 (-235002698666918968677/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2195046146336780427476215254134114211347095701130792123340196601955791726082701381324335893421267279722797181690864664415088607213509787633327521014908379357612885697040491058021130152486017815611400394542404336297926425124146701841892188453814556 (-935643262023754723149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1261000269849717995970355822146665160827833272875608909650219167503967731010046695170567280943424909382866705879488373051856475224631618046728328497447592065421105189272646253494250597497627551098156304426719533718569192370949374089474740502401307 (-1872008703367634631177/500000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2860906487947131683038714532131058530667626282367627425851988396449416333789883804403166359909524343844875798009575281708098823149459519363951106737554135934400424558193028847260627797603874634352564920231351410575373386065682097542184295159390339 (-1877429353495689501/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2299985716524766678954330094491796323293285966089241091105645646142611092183371508698318718933135867128519113980224438260671919695492799973409232669108773508729114742341619201005295447671931798799107780594914505576242778751303764473523319706218627 (-1866342568068983048043/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589860255993438891524001916646127443283097557775140255807670967942494729067602519846430767562505559962164934561346082446094595249792709375979986787006816683665476903908504813901847109947209657479861676653708872056486269244380170812890408970367260 (-232605810074426727711/62500000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3223349069233316823607100581374827974135306579603445343344982326778008319879868131362695713187427897731394090174852163753284105457034961192780134821656940964248369237130112381071524126226559227611292800499490590749024556945127647916147887324385559 (-928136921748727154847/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3033035758582472774215736042057125101588440195891045683637926508944915600068555089518254472001789471028166844560329207219181953108823423052595148056404315302731864090430668913276059733543600959644185621917236855775602471320201905694030755356147997 (-1874089948393096089/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2747837123490376414285802030941608625996579587304789621715706929293343546841976093619693202835364300951942913245260467675383596292858511445894160456048190818866913072974603346514495897858268082058724728960981365781944394828582780816777601513095299 (-92539636798759671/25000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3239568779918914835193372114352973895893690678282255486001873515761285002229115911755003144461834852523285137195859056938967320192402198136195229155549918454704164416516771186161766981251446116915308162129494849781042762990722025764912174653460757 (-932807255739452837643/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130180576180010679025625109473824759708927090299229679521929322055622961550807747092803799263471075220042506396724578654413528759356714203900347301970993543772872019251040691079198625715364905518267691134395495299119343446565196202544949017424154 (-930178490053949379099/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2814689464082517262769242322046323457515896248346452461227338992985092351263168933379568595771753359538759506959934010311363395816389636280361209357980734097055818919423052869310927711927964662988130291348535519123592558900291921971151942463836444 (-935222240077643618307/250000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3100779685635697753838294593873551832716266763027614860828020725492006226010202795627783285332959811478625689615377730740669699392751638976268938598059812826549531978674448046407525160130338817694099753240581077410735977389525394821407446213087511 (-1875090256453787062269/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3216741145071126823896642687100295684293335490324863521894831043860054403377168034363288897210971138241903725641479233057367858350923973629118015597315391908277382943913068345637508976733674748564332153161717175209042666438010738228249059218116739 (-463117115401943426211/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1793491779408979513569187933071765013081567918500265767354540252596732759411075605067222576844909236917486500013993334763701368282768356242649839933110312852651579426236518501693757416568163382408604346632092424522306224556441984980216513665560861 (-232711519030914102723/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2688184389153616958048804217755333584006701665211313913659227105198856835438474356720281000693444806330662254724910623078022227353489904326899748874414957295050768756722680087141358171412129442352898058313538375699648992329326160758471412601675907 (-116125475948890544019/31250000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269400877412197529418292400558919041941881280816402428600264784025997497882851299062349476357060233963526883179802862263816107682506712217202298978927981896872913928274579420322308396278987643218978457638811830545096154192829519064295116569628949 (-94139715688932678333/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3008483400126530270257305361565957005377451980031817353986500087655223854315798414966980250435832644596369750330913399516337276164961113587668109831886751606735341558485980050348366788046092685726324501849541815826351668069547062525849413448163610 (-46948928667456105999/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1724832328764733569609274629810158591475529430643829566355311146498594636425625955872241556557381998018113404334401667318277781015276267990928770024079263833933291058684730520404799284481428204447796485637903119677812817705144898960633992838476059 (-374855504692556947971/100000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree36 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3219941557576526623332364232259074162377734531618090481135463208727690870583536631982641818499322901072691884704127186037110248368134897303948515908205427786514926389977049278506313280148548117409877554766487537787919459773182693376201159758835985 (-37086230644542527241/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3186857917451547907672154677470473863265338767693506120155776134525610955696631194151376095485537062241854155759710696921154979435204341578420358443363705614759040883010901087670856281712559160219712370068432128871163575400663637444326574781235473 (-936757425533877767637/250000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3222550626598841987034534426204166122822800659851832749187258732935397110466733124926703416153386759165855284543203164792889400919766463021828623776910943323962095062148498946499388499100820512319568986343060456648480533247923456168164331045196065 (-930617301576082213257/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808401459680898869282669671982836453343973690439438928183280735502880542312730207000559509047833934285525138104417985556238755510384134335458873069249402243217163797269083180895408583531109348386435777068028884319238401263231575906599377254891809 (-58430385033573335331/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2070418794690951452645000176085401007033776866676021621997365022686034024188960771722344162472052523535759777543224869146063777292527739070614477884044446387657838021989480131043511592270294182189566757513879785375611803162685774547114406704881794 (-46835592005784084303/12500000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3156144495988144703652191770787710981251877398457253953330857491128541104405717343794442491427896832917212281807687163793368262388415552537436032688874878036678975326921849140515812785130721012197598895582448642061339985958666468096232461299106066 (-47041937046276521517/12500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1523990067042784033478355303598162526577122150885977017145819129307212402380501053410114160779781989251893488363558614308138215945172143068620461791417232180159068953776687020619952379461485931145042092245675689595353016680973685346147944419807521 (-187873060530401490297/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383475285414952373329909515310512793547363253887640344151872219529725635097595357504444283954150297008846380969825296463175834945503891582505058870399607548114005099966812106622405672013021686440740220264334563365687578028683906891508347133575459 (-1869475248608499676527/500000000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 593 40 4 :=
  .split 0 false packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 593 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2541185432334574291487787533020022744098247156367032231758393604061052294625150215383895685234255361459523376217773116490473932201091637261493828669038430461523664970772080038971283565301812302893348030790953232654457348002281615066041356938395940 (-7347975379442111511/1953125000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1865338228388965372812489329411528006988912571860686045748271533923286040764174640032754378685705305939850705121384739599140905364580292411100329699127546887773779316795069775894177148069349558836071481896836915971878416842927915878320203157950753 (-187624155141376617669/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294458088841497919727179133537521181580605884989825099617595453450427993321590672023374479899075434366020542622177054385907815270171633960819233566348150515021325953413663167572932349659029896862228890504581536404810787611164668938628357525852450 (-93960568204599039561/25000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 593 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2136598577467970233352249181376052537385232575495806063818739289628559257659966783548003059756457919093165324938044781474067934922479113559330373205272577286183528344532126552834425592171788460155573544001368372455579661106618600777166922548343076 (-940101919005374308209/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2149246472453643135407592024760625948657595926116492997797129759345639918058691413468855908612562801893245176086234940906550666656497005581132742030357560388942416669034800951742412673569714238156319983440711376455288394920899059096334952107688228 (-1876409049381275837961/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1026192705422560730852294575987806115611888314384867336520198084619731638354975151585929153531453707899430399612673759755566420986536782448682737076026462128187000520835987516551906146805507334941528043193971569516461936959448808512105449608188193 (-7355595735077659983/1953125000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 593 40 4 :=
  .split 1 false packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 865460920785139225545871354058355790064093498456625542973012230433254492023409096643469274651729126162932808002982706513319414342272943177739102342444953794508459744605138880737767068300868686214417094692103594457054746996828229917857376601723010 (-469321421795138527713/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1385675704130871354914341702189599827998623915284023787360000402703269037524831848968049251376259079342625644553343087734360435903559748552784715046005413324900774781008555725321530203413633860762480607394006580806010985250165747418759305410146597 (-469098455525277332643/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 728047755651988773843542418852714215990203639912306616616633761295955445864007272761060604355424224991638052246597131843309589513135563119132332010691299080673656216041427971526967170119293358432609917349485279869820571762948657326598093353963813 (-1866248563879736098923/500000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3148120947152468531859187266563378765494895615142307239831352772038087858064429844020023434342230364860064968561010720230582242054042668459719367652809848330978368941423685656722511287903951327913077166610838422189452786916187732969679708695011622 (-1858312160078640668043/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242459885114195790271262552336285387860387351703146422529536498051685289012048455353664718444250112927942936489014813685976708625285787621691109242560932183235390776645985225706174338018162341623896956871715630654241307402377111143965200604762242 (-93363973470914856753/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2861286773145256877599863723394829870575146431669587263715263955614786924019297922950414974060594690352391819322230156937010728656966183001426689895299798477017548925364324560019534886588016211234010220574270231058290356733353720592172918157304101 (-1852507290787980018741/500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226417215421177214068607684200264542958127860906153482285129896801634459385960164988635214796595307272303730411814480199564332256665787036609930822010718667277098559613893921554896098568601043464626393208086122340243865577463524484439512289583398 (-232255089954784022889/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2963034239798952724962517889600571449868119224671153285463928708777600541074034780829926473111145652221848937375446095030010031680051094088428357041643697518930163373483632501859610259128738755538462662068414873637769105522037707978695125534368038 (-187772268705829296387/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2910715904587459403641711881058195421165392097202456983600754366567200749139705901579227215040401968818654880984332525754525642916982147464014769586331022863042815374454085713078825153283031706109604233598994041204889994937222594552278888373068069 (-234409747947541032819/62500000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2199692450049928980233759964483286253608444642367788799063863469434533327195973542898086956276160505221747174230837776993438044594912516523804928340081292367843903365048245898003513926475844926843991090197207989565585424329837594892110391120097574 (-376346296485564765567/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2261507131784960847323745777919065582450598989374217058972030963686959599545417473599419656351126308515323948053231327154193948956060734684136361311062416055616481860405303752404279005926924455119844074736815577554643235930377610773304987646697602 (-940450037570516881113/250000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 593 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2981029752125138364956024987230685402866744596006912021314708067683348556441087160850102992754078108424642744160141870946643303844143880217817181694819586705972138719562930867869991085739256732661113621887482239476216103121521994442761407575114022 (-939137038223192333991/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2509353607731643084108783928078076950208838183683901295843367188341460087826344054771377488421426234013186951621639771494712160403922289937089441780289741417254765797520601289559635716024720349405866048319805002015593079295789658307739398980895012 (-468235335869159220549/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1435788906131865740237530986234969140097088959833251850299778301289039420612230625527088154282332147245428422465955456675336733375749655787625725928020520053544534692459582316533214063440602681828496954181914743736110741919719210644666889795924257 (-466867692175120608849/125000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 1203706866557217234525196228905100507421936836774593708493398064200162612424496509464868609624944345127301584503468504150130806585856814936376551647913311453913799227917971955712517462582766817151081408199974603459596905253339396315046309330276482 (-1881884920478977437351/500000000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree55 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree44 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 593 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3243587899571401140944343540823016205971392790384083694766457112042687668331152818124511178152189212124092911956454296935951444187067145258048070144970053252609966034138748929698165771751733874591495823484315344879851659443563184961715011258478723 (-466982258152072321167/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3201778667669303076135667979452475110950514617528139119233134465146485809282507618631007898515634284837438953000729281362036300508017264023225607677603848181392096243642341069130523513300685270672603617227134639592026212167154506085192343243096341 (-1843851787019085051/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2996124469797570447734203832177425323616335703785849716966841210652627002135448167727833755024481244278956553057354671157787796084416416271186038897193098812986120427455823926736658221855478030725497817078628912682447181732105990285034438426263834 (-74108447138331171/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896000534423623167200692060424151702099067485308239388703202586746213168285482524508448868740830655529887329902246487421486490829257527604711716226788415757171716300827469267655512858240168598525956280435288166263468242122593765317582400002097436 (-468099765154534872627/125000000000000000000:ℚ) true))))

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 2464961666301785197646276691468520334080312093058411459801172447532524960084355649692245856503461020779734971420699787501349959735040383227562642356645033338278523624953115116686071804065419205038966473887840938138693349893764504015104126322901261 (-931587209812406439/250000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 593 40 4 :=
  .leaf (decodeClippedLeaf 16 2615149470788696028834876025627857596904269780113234878103398089290409657103082050565699936741421930372432727228840693932424356582297553708153011627260730104947385304203812672596651453131399238720772331775549799636690803221599462039978205415383171 (-372611283559103259/100000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2889161990731008599473582616345344853814575313697756236007081363484310657435452169701613898784936548501745082836431988025222959785196609699850672904063980670857705068560140928377517562625501329914689307931995359369692137411341552826494989700595985 (-1866627050055843129/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2707927442199845094675748379492923897765136730487898118219326911447293584010197412953514928301236871691293157246950218004675353081734217171232569685356390042384811392116581748181517688897057493172009749695990407772285513040145251994600876236976257 (-116696193123334599/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1063545724116710232693979247885868561616415585882498690799405272930557821340778963751781432573797862534595601511297177338301720636399938303771083622807429668762421000572501024691245723899704837820466160631661948437901559429264348803016668275450151 (-93576402558641751327/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2420237001370498370783111791552505781136206590552937214096847716126618355650134242924376746200192247032013837522318453079062526274677566635238836778489262013333292287624820092919066457561066984796339381367669942743303446388020096114771058518556943 (-1874779342017116211/500000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2208258374137698101283602521650097919664364787523096160820131838377489617365829883887898334300233789982694003276790115299384345055652780805301086144751061991363925985254578219702550612994589625589669842556043292365380541844913385086837984203800849 (-1863815451773056473/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1857605102838158934058731012188493580672634409261080577038948664984976119438460688684680105365871888052869238302332849860381241737038062764284863716173267491626477998836074634321780485998048412113068870382973879072443457011643321355646499428880658 (-373746985284768987981/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1188195762639770013585718082286166172928175363593223351596951586661827567964882809550510694711172247557338464513023798319399251198002590156071778530279145669824480737114606494254415908518566550505242372196931001659476453191220281013036775566053671 (-1856105809230166670601/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1866138494308636637572309094213172701578424908647260137854572831162498734073819238941205142282338084763090166807427665982777317839510121797486416284530807318280044601098944835130744984634051003531939184229637535195334728967226866134666003852722447 (-1829603754663420057/500000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2459819533202916981498134414870048828603069657007073777257479396670896052767961814828842476792734885395547053020036034774878960312587205023491947556900501958154497059722134380464431391700763654600499863713466456076884834461983865226262885921882385 (-927955702922270457/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2578272720234801047764402446867352351092047308870925130631121244980200456988253561011173800931308222536162079005125949281450138338208489365264405112981067299660429719099427838557084587522885792165316194509392801171536540884812405162963391812649234 (-235377182210397302139/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1862659457778281715967863875774208610036094905702767954099391700737084107565599827393564279405732983260006810332501127777080256681415800417373272335764902084763559718603608066751099168331182095743346373039348210296628382025008546338251170159427855 (-27920137759383/7629394531250:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 593 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2571165945242851582339660883933315348753929796406251903914021417747711743765923444887555668140312190481866472215643352916662079596786788832445535886096790918781646571865549484207826696013889711483337993493206677982362959090593925429328847053422865 (-46789780585637834901/12500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2151458377866299976757263085276828253878903156162469590321324701140725968384356354054973631366303008137600489615576729688949749903416382523645947761955766570430468526460825884331252406200331794861169887233773200968018232520879392307027355438727442 (-467369818023021499071/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 506680746426213605548030214337431877775263700157639416093219870635380810663584785272765382400579248094387861680066439420890845876404941924757047777450130593739768791465126988965579622425612419534721585882384710584755028452156483148378577514025255 (-930779617929296655423/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1536311151180451696289252675536706733989376862888592467727151783084082355274567580341106978980954105226832579579328799558210426388761388338894420017059701633292221447712529761305256303205461017841945302898360082578789908871260593771041453036699919 (-924157424848218551607/250000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 593 40 4 :=
  .split 2 false packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 593 40 4 :=
  .split 2 true packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 593 40 4 :=
  .split 0 true packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 593 40 4 :=
  .split 1 true packedTree66 packedTree79

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 593 40 4 :=
  .split 1 false packedTree27 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 593 40 4 :=
  .split 0 false packedTree22 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Signed323TailsG0S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG0S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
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
  apply numeric310Signed323TailsG0S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 0≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG0S0Grouped4Support16

#print axioms solution
