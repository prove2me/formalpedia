-- Prove2me | solution 1 for Hlawka310.collision_cases_133
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:48:57.261204+00:00
-- url     : https://prove2.me/submissions/e0fba5b5-42b1-40ed-b4ba-2f7213aa7e39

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

private def supportWords : Array ℕ := #[595781482105138657414677815083579521347374897753543407945711069305002827899884469297389890068321404259615080214370488018483061252775360861050539804337771335801136507003122840778126197899381597636132247969467358063002245087309274580720006727271513383977134017120589682955754480792243574789895786325853738906677667822410372022039141870257744740154691955232598262275058307806723194777673062469557725201772156559134553,
  127964642705388636609148943121280083854036125421857327520927298101188359061844694829698240612965287172610311282895605217800295971708042555665256180751064074580975816655900646283859224249541668384540169458610802179616144567925455387921120933238342621095337834264096552447458422832478630504074923792318508165137489634687156001812735404164401244956837727278559759868428603136386954200679861183327580503309393746684531,
  635262374446686222617692835037435157887118236947421925988303729031616255490018651106266909354518354826014790265196942175579634517836429771761072266240062055553565447585260151574457658137269185998684427713535649697423610086188603711650288550733252935229283192466532605709129982961143275576702483398572207028192393888271125329132315812203190959680219327770067272093848142393174022551974905650037364553297842408471705,
  582655587290589829860638945819510263724360614180709632799493812334882841117895624655503666935983638102139464441926309502297481398942854343107427566707638856841022440558965459265365147700632500433444098379247115840529943117945453751161860982562668034451059589252594965423815166167219229847593458859071507257377417070672739853421803000032276199628863413850825327689595946917630339546823682362016726498531278404324776,
  614155049171156339629317601820876931071584825508965006682802926901190304731549936161756540251460228393412549422306262466028285574824854706793418256671738894986935084961986754985140867156761329010459228351673582960940788747014387100155097300086609644402885137242535903234479474989510415014034431032826892076347741075336389301586609936469279735749551841548485372546304746631304644210794415946265345401305882087917181,
  604994594404242025304854637263577277403304713848249857299856987831398267677363997328516809948402172482639147198435844060171584487530728146929299450308323060013311460207627165386778409780329795383663871840757582609228198128167696902490230833922490097751516251164369707160746989834058735515216194838055312086856074552162764265654056623998240225707153413113935527125516424292598646788391563980810600717762484493965560,
  747422103791476874471904500607739622461457900559307735335027506611841162328298800195714534846878277497005529703986310284509350001780646872898016435880391914265135184692720276243462613271465530555731710216134520596802664141660193149236485290153240045826706124441445086227077733582499561843371109588196569540966896061408986756435789955093574335212387186732556654725007093476385873863022436779385731368005342334294263,
  605691192601612264197213515621467198667872101096495956444349139032144064693865567784844699128747004919069491556201374653800758794346746725210686864995761558595404552535508803959217484465868875172929933943846817531597600099708783438238199176346541170944760931717350110940706993485946910416016608684424150512458519399007747772556938473357753525426212710626085958461761660914900457933367059241348525084027249460257728,
  502581901704486508010640624961444774063682115547961275525234919100574597777629550850298230243675328726859110540540192496346693945171229307141971955763934460438203838734020369659693794840487785415662931370535502043105866553799540023838792497724591639251601816815808246670381043260691880021994808016051730951615891903903695574755179886636796550293139337384376371130180339380350203421771057834789021781992466219029468,
  535963321376595916684630922239113756113015673595654256691842926080414275233959572880256103416850966386372141594570427460388925156937341021375788263905357303916014172296306058368068216980132620018642794870565920576727812961524250296786690027250131079192116031152878127422816260665439219415070463492641027256754648788463099953111615364226832185978537208994311371099262882411187987692039028378989618478313993248674322,
  784347101408316534271431040695047444703093669657820856864209300741775030940271258843437524670033015458828646412890927733058986091936848440771976967746164053772712120430454671889091385018940170706611600951940805471772607149413696142465576475630684137926586957153896181441215090346675870843273976149450993166241844886489295725437023836191463172459524564459772166712516118640300996269606481256032819621924112033286707,
  482681443618896501908450329202808174681922684256444522230393519629310948878162994610666761715120652996110620207150342791269014799686282169269828071444955753613066801761380047086797999855963612294799364101202918169987846244674525740716647358896648936748351686843358687218234674337361290456129133265690560262891644145580048286435289155068824449318622484613749624127399832108500518385075255804212866328238519272846551,
  524690408107918357392719093762809153776763325429434351461133702612329055120238240898782273686363287803140022838131500038151618086102856117811956099732341755917998702482391975879336846300148132257669600211345894429962460507883207497888635549370994763896597972345758119540474804676537478066854045280500571674111683980165587534447279258527233290504504741973620663916768896184178262840240011148914447018761357799306298,
  528915188294415437488898590392836027111513560670193232310504693140747839373406394569432040567270802384172759165907867653710466342597205901101598260549434023958310273171192956340782166444481620541301562005395334697311483567061701229857654213458493103506629198651764005791005395964449228023419755067852425239846208153581868061837659402559090025035870744631164307573212069544582894314403893298520290354706089574219377,
  429904528447679918200588256482445714505016598928242291386620829233473330241675167989341398246740912402828788730558295794188524188494429079564976249865139259730812391030423205493266477496679093588953602487514003895305174739324653467172495261454351385994402065164583562582375007060510234294887697902635063916407039592068922610550504921883253282232422452856935193038779883069282425081808332406839213255428649155290026,
  349844083455367722854727017612648991770113014879592517217488512667421846463123564411428240828479891046629747827416815030444864922249898571234565986413496362071104040935846610691446851105383375584432394205495552926752218558636457311998974804168606387959585866113042893302503869875910379841714575085833006763539432551085868584795878451148136409449806438711874620570076808163415676875452160068364976474197261847969222,
  420525613480441195552444000088210925350480634459096205465295191976677762845838882570297750861842975957786097610636193655005636566368835267999323041904237713291454446128232992088955451807542388002362095807040809072918707218810970182486340741355739943305251644054165380172005923508142863064272196922847365884063482129479917940768493435354803514967986641671257065408247676258906565608774670981707804538826385784237773,
  1094368620916196314220102772201533786953269444641461102768357016471236778076507484225650835460304035368493651596494080144267914692464962793983833991727347861916138837493751213024513848569380457550307194958338874697478111812843196947029842610983765809221015998418369157963751330232105448563128441336321765189888614004803814704944133600114822829344783163903692335578584759495591784654590204276324695943474040003226481,
  11342226710243717176020269431052889898868551157497640655735765371332326216969343858220444133452385771673267703993128654265847673865864278258680166348814521275126661667879974671175789500916720701463060475208185164326521121230549201220495981225462045682066631934154431445770619440457827525597048669079021070521200959673851501166891089178728607707492947282911742943313893917437371680062534121]

private def model : ClippedChartReplay 64 303 35 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 303 35 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3166417379676869319338365524035746189767522084700413169543849277629419579849582079381361767221728416781633176822706352628180224683198135375547267534103755003713230038011890721315202250594232342784316304556623000881297821830445365980587855598321794 (-1823487836163456789537/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2419614089006583480612872516989356083950970319261460078579547561523623198047189647460507731226345774648915863798437639846667451784055524286423458811255950743392952667572703548223488060781573462461078540913606248356555198310960488931077215865647361 (-935719856547359686323/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2642263961696609133678947159532031417203739488954407655284406244080297327490061409987093899691425379916270120081193869802812847554526065966592147154226772863456766423723203831294438072193902446488780186159136696510320619770981751352023832995283202 (-1876136374582413460533/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107185407469596715880783507977906915137242753318659087114694435405072616598853549751171451859367388679053402586262159378624840274160386969321063247245928941179219428584867420436522975359150400309571250427567490061021138412073844612031639289278724 (-1879714847624995439811/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2441207698386454847694311723294844578871854118543723463850436471748262738017890829148855954160967105443874414779709087622350999038044927346188849534033320570736830435367184244614732867006959245771910233958113984711221002369075306909913599383777538 (-1879217224622727218151/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3187582569129427769356864511005415470865371072091333221868240602805799381113609986172461458487284019282775881715952151656748381269805183409138582036231239360820713790306003874287159024715103222172405948758113007221410432874642202695315309017448708 (-1866147724580835552231/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2857298831669630125687121720823719968479925372178969437846814454456873312907264058456485884681330963340712309348954001716162573701721608755143859948658068510479817634127839221841580061501274384943161449538418602960551355403771826217349177237258499 (-1853293125170074974447/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2900379726855485549340707970555567181730244247652600939385400370211471589502031251716744141111629429246534209622894308524210550303195192941356805860463241408262905549038199949060312698167002717241956912306657604948666366871534008495492195949015300 (-235171391027602401399/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3161985728725210388707797817895516585501928891525783992272861153771939731967226837777483592125087628198214446748659388622298049743031528195946694282478391786757015960152780979690425035605731931838230271496092419458429299484783023165717323619217668 (-1881557499823325910681/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3261044943685200295262752810719467684950534765304358924220089051467416558570680734303045755551712757604658011907029773610828017692158753228103126178847238372772162227932423383447560807702428208494050377721281253510730679333386427332657850276020491 (-37559645438760671697/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2925130041989903858616656658119694714695860200051495122726696040586142169291007704938844136667997435281364989483715457752817322033160147992194302185137672975173716208846013800657613889528236416948513117826226468096127944930794672745064276541104395 (-7521787392936074319/2000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3209437924122721045648438760493271485440273498367835488976652329883563902132825866176793498027529379258087249707329157637347392442013031396223093468810904259608848691350133982305396789364400563947928276725406694367889884913028993977654480813719681 (-924131342001405766281/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2939869245095951343254436686745434408380514470668726287121553895381816599942170136784154766283145706496553066757721799883434869422999875546586721427498622522243556774910707546877101757656078012103635089306415438269962287449124667221629166341771393 (-1869034903511584161/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2418538559116104883007917176185993467287539734936174492486248049993689265335992990693368658342657715265240312040085705066121881401250215893114155756608257027560727362276537002646571789487055524234344235787244657223178202384269610264104934294106372 (-939815383979759194881/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2037731015829062794055485897583432488842881452637093700525215134097139047212628365894902445393578989275107410541304625933283868558690134095698394714396206105295467669344874087084602159761500387363135934877437584208532307863353946515913271183097985 (-1847156085214238697561/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1040137138511458259016275236725575848607729369602724399763448374676102506535771123924635385680243258306913968164321161213254519973311853058754667501058113340352175881727358591111557676584353893875559956347138966759998024997750520499298308934480131 (-1873995778185901288857/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2476936612768364925543038364753753264652749469458142178120108825658784863806388426062027183480593869352472454131329214545185508084105453879903266568826919693473976159773168808468932278622826981414232617799169950995394902164930854719026473076936834 (-186933400249543679157/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060785467355293370041487608198970022968741095422684798554700593192434140089530720474146821173496503703144645153740411918938090865536048002192937943930254104437792697040361979943378738737654275175027556569527278564893801055060157936580291212226689 (-1878525627855809042451/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2333196804284979647716902118441117207760359022553916053007173012417143705668497872700596711243853643290878694291405024201425029849487152551471502170007813098185550701886296047361933116931853776203464678580668808223107442797918077875018421350924547 (-939799174051549837779/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2049952939298972392906572459692566663249613876220830795795957040130723634595863373122321692205075638132848916863820344753455783670402549503416419644080249803166356910961744754069809063483381796562671912771053199429684321683493701631363989814030465 (-1841856071048112136767/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 797949254219015383246441354036016269314709334255359514391024690060833522007028922882052404515048704109887839609310837116756025216045749155080354781539949484685191960240752111046373758147764099607084342283613020870380462875710170285686569582354692 (-233778613065066437151/62500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2976529701931680084267679653754123316827261092920828524135981034233825684759627035385380356905952170525982965156791305682983661364140954993293551441919373952639403878452931849805220894005069075512511122570696691396803831682567367222496078472667265 (-1868658044607021094749/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2218174727429714651676332497134817956678373914786908926447164862008394129157324132710023286036745564224209278762138885344997941759364450195866523599041929140169081259195320982865875635917606304982999039403272502599468406900834004129796063242211589 (-376454245880063468841/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2341178052904098202484212272688901108173720881160370409713773920113018747372529828986816235792583727252325769738182869579810859402228031196596573255510983736267482594722874457766031190155430776400514734427552716994577614026173018223258134227054721 (-463370256024948532917/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1157427668667403052580237387752645355050582160823178332077189608299291276711946981879351778051119361699577888970907346990158941183216729212247630629575905304826213137577119827684007292807682266939746409967579866013730916473289953487676230180241669 (-935798366094563313531/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1168502745748720109054701144452683550005667758036803165130798860272580453541192813280723291178814947451336336003946983209357984304150419866228675013132354756061310462084430437459050880048726055850461268011131073646338115039700606957789589386104961 (-941100781425042102291/250000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3183555140505830730197520350092510059300283330270444330656779523716854143190821560264258922435050379928105905885993996757425165993998714615130018708716241653107367084503077386421569236702857115310263053151581147732983580463650614090150408877363329 (-936037431103049930403/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3264725922074532725971442629555294763418122134064229944470785497083767318843000633667663060525276275854409281386079970791800069460994776897319814350578285561632868518603211032116391377685893184588429640657057378681933242432863045982208878488486147 (-18801021179332408179/5000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2728017023621130799671186918810420373268737205319977192982350075546942779703062141371090258577062968768678948675992897300198303171525846669107311917054341120973201283099510731853521599770786706753358311549168721344034735776116163590407147440099457 (-470691666596242377147/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2189789849537680473441876732475970064513668843592747018614751673743833294566467907086193417263396484863611417021046861092256427991633396342145140140636456070204688623424418311808915613239029184010149152471660257288081206433162671074161544646135938 (-234299195890725033951/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3074387684510359806667924444145701453293659567758887223869403553241740205601540239615353239145472258384336350963520529737682815280231242719193964975720012794771965704065505179844552212473996460784114239735107037709614157759477987832799608667738371 (-467476343102963613813/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1601261518796408236682631073650477653004940946553348013784557631857770157689398476441515776053744855199452923305368436683251915023900170789407318810396016713944953959967913501782153628425150383662524996933540868473547682734024695594672120537215235 (-1879942553642602778823/500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2273264325905216562684506474607740880604614333022325642590262349539709856682539141048044016397452157114137266062591039460320199537825688466618170847383989868173303372857316777989493844139313466986592355487720617546628396613314919843257131873538309 (-116621448714251823783/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221717202935526437029090304177673360791871711951562653582022722657383439245858104521051624863190921158628002589050904132705171106061428499772949948342035368647774354307519636119840958562226570025640923739048220712648458060201253300660309489561729 (-231916760223449030847/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3190445387357232045663987501843314919359581028027768891664429707503281549447372920238392847217164729548195896268453122820249967214242930632836691960849552378275096820257344692926336643198438199895987307669609955480708019759111856176797147914469637 (-1837325154993034494501/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2342957891819049125512225922772292618616749022931869885841227529369663089967246697482671047056650174973419057987443507971996298541409734996642847530639554050342623431956849135757671762167454172001851081608982577720332594147470917528682077976281217 (-934821862401431639691/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2080227964860345089705722038328529534200748038591753136782168758085813880488060202974721375761220669272725934970419570740715537710182120445004716749867067475670605068629458384219093196327976644807630229202267381109263885192158104558825840218800389 (-941407181444022727569/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1687230848392165104000185244666980841541703285859640988090590550797962463993704493160812162897378025360397364732642158456414553550937517018823086176211877282612197488461490607023134907146929185281193161934104027570011016844654208169073339871535233 (-1878389425539997142313/500000000000000000000:ℚ) true))))))))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2815222931284079148344533294059391075342704800661241089689898364837909227809928513493272387300526644407420877383699689777141945524077479257337092571461920677962932215347531461871234533488041536657620902073968631531700251397877101223431197641674881 (-368387226095930150223/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3098950800348961208690137627675292002681107826588884053093232398975932528389589395658945187964173362611564181009849264869828203685760530545958531068186144396873374156795277227935670822854626260727991815765359957153466280603124289689472264986136705 (-1833300956455765839/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2691716092579219301846441361353119306279781306963641060121447820926587102671444930704560964993429586354519239392792646350721303138241832837680718181646432685694870021057156882105997227789289095930440745588918194556980165567087323639049329970057345 (-1863098259732973523031/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2567696650264831747132209685141081368167571988454046402478693566802097040448133233256855903059954376609439981897777970306220452849387883021841471381660181421979335875537754316193981998002162933090210107032738491629012638714387610067316535529255042 (-1861201284637941178929/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1965055232553987122262364292173517415345855604351227681731395702250897183392707847335415225691463628282263082415126225593951157500177177269185082700849241413892860001309764240494737671513648451945817024895277897849434557715023079780902572814905474 (-373267125629982634293/100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3016795783384262428233021060447864507762972625509712662381520872525882124973906125251161335272671337947528804333425482988805851849916597635443773325085697409732697490238552470862820762192690641708079083889293825863473476038566631186863914761699457 (-365686499227089621/100000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2758058121691794316870133009053885736431203295506377056087146100626623632188634714862418102395443483373205154072732505002655219274413179435367435882451837911702433163981554820736340934102072661319507663377811965076969663982959389229364980239786113 (-1872984428018136597/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2834647534547274418684428332100945707167347924972717727776842490487311634833997164246695787025013665908690204040783817633908683895379739593988112504206942604546465804156654107592349573816572694051343229250566826805002168563923672788031758952067201 (-470574138119061711897/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2286818732243652733069904322912517110713466010864670023597976864619466129988240647377909590803284488116974654432525951707930026790638793810538427120307921110443319248057368519123946996294155315455953267806494593216921206320657656266461805035278465 (-937593803536319356593/250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1610704078406650639612204454004594064550576959876387905626270315418426279239073969112802920695788457167361707136510319459262677775647360653322613449549210611287672324194446022169279654206420865403899328511510973458572772866127419760924917626732674 (-29362917567625229079/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1806609248473542659014040818038249034444032661148160529917524522913122191024358715166115767171389011943431726926924007978709841300876406272686116574994683973283800388641937463816787991050495547343944887691305159636740363516049437877757661002268931 (-470448188223421610943/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 585602245235729844707297506331697407377698229254155898816787740310457810891301958294648227117654825773254457879074670315516001374731736468222675829927607726661246869944773002983376360560597893777917497503424181961150268792992508902505232271839362 (-235155238108293829233/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1141570974064426290851643216219565726144009192769099733440837456457878733727533805853456960755645161403689338786804337897948853573544533036490350513218100549815021690907407292224952539475721421781242813820979747698893160399735358909593701075689601 (-2344321198980350109/625000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2935667171797462247760552548758548202091067796815570517626356864730101527057045628270604173129668549989286520630503495545902409162856117117406205629760481409152841822653697066254313393825159738170325106796821878674607177680715576876973507005366401 (-460856327818818847113/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1050243894871850410432958273358984201910833210180992968409216848499696013826524083056658446394772161744567474953621257229223301424712091200388737075641165324855819442673617010874032383299979240992682569547971296916714752376545820606870251492585602 (-470736970937879400309/125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2416311233920071670180752993418987202411263410953430775881693608466913993093554511558688012040966056012406719326313006453732387749251651991992447416021907332610928536794265586599630750734158721901964717155077086678087674103359836371830718712606849 (-46356498613639672473/12500000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2998088773080543593124355032096626489645855753201532084456500821061844578426594796263914976709875793192659809528015749949208147673990179582766222918481777270788377541776706873678210650816867266730064179165098714211223804756956021009090208795594881 (-1826069221696599267/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2131509736390702225452292564816121673259971976395360581203463105664479436440874189973394645319806419942868002183000836228439937537661317007729927373144691521052954232399439799981974753435019768404121703184048978432517920662352756712833425066975493 (-933883917975691871973/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2227207204152335220044780716457940922335443192764909982915143948006278312566314972245829302819580872861938011212132862406288770964466757484657364800252179764524236658516042520808624636994667845456822129215987923345253588590607046005735971237712001 (-93811790924380370607/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 584601808648415503644718685880957367441708711437075928551985227021712207697116379567442584437307424580316427391317510416298795329689339092931626594167630760732383605492124900152311398033053459464286796283159330384489466592931864813958765791543425 (-188022000332975791587/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2045293039087644118210014073841725116860337464257900722486441217718152844779020611965813954303818390662692357251887235980315705476199219630224415199205945568956210847037885339869208995010757259974261407349429175381302605784946891623541147521716353 (-116045070783878761533/31250000000000000000:ℚ) true)))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤303) (j : Fin n) :
    Fin 303 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough303 : ∀ j : Fin 47,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h303 : j.val<303
  · let offset : Fin 47 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough303 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 303 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3166417379676869319338365524035746189767522084700413169543849277629419579849582079381361767221728416781633176822706352628180224683198135375547267534103755003713230038011890721315202250594232342784316304556623000881297821830445365980587855598321794 (-1823487836163456789537/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2419614089006583480612872516989356083950970319261460078579547561523623198047189647460507731226345774648915863798437639846667451784055524286423458811255950743392952667572703548223488060781573462461078540913606248356555198310960488931077215865647361 (-935719856547359686323/250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 303 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2642263961696609133678947159532031417203739488954407655284406244080297327490061409987093899691425379916270120081193869802812847554526065966592147154226772863456766423723203831294438072193902446488780186159136696510320619770981751352023832995283202 (-1876136374582413460533/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107185407469596715880783507977906915137242753318659087114694435405072616598853549751171451859367388679053402586262159378624840274160386969321063247245928941179219428584867420436522975359150400309571250427567490061021138412073844612031639289278724 (-1879714847624995439811/500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2441207698386454847694311723294844578871854118543723463850436471748262738017890829148855954160967105443874414779709087622350999038044927346188849534033320570736830435367184244614732867006959245771910233958113984711221002369075306909913599383777538 (-1879217224622727218151/500000000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 303 35 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3187582569129427769356864511005415470865371072091333221868240602805799381113609986172461458487284019282775881715952151656748381269805183409138582036231239360820713790306003874287159024715103222172405948758113007221410432874642202695315309017448708 (-1866147724580835552231/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2857298831669630125687121720823719968479925372178969437846814454456873312907264058456485884681330963340712309348954001716162573701721608755143859948658068510479817634127839221841580061501274384943161449538418602960551355403771826217349177237258499 (-1853293125170074974447/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2900379726855485549340707970555567181730244247652600939385400370211471589502031251716744141111629429246534209622894308524210550303195192941356805860463241408262905549038199949060312698167002717241956912306657604948666366871534008495492195949015300 (-235171391027602401399/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3161985728725210388707797817895516585501928891525783992272861153771939731967226837777483592125087628198214446748659388622298049743031528195946694282478391786757015960152780979690425035605731931838230271496092419458429299484783023165717323619217668 (-1881557499823325910681/500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 303 35 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 303 35 4 :=
  .split 1 true packedTree1 packedTree4

private theorem packedTree5OK : packedTree5.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 303 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3261044943685200295262752810719467684950534765304358924220089051467416558570680734303045755551712757604658011907029773610828017692158753228103126178847238372772162227932423383447560807702428208494050377721281253510730679333386427332657850276020491 (-37559645438760671697/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2925130041989903858616656658119694714695860200051495122726696040586142169291007704938844136667997435281364989483715457752817322033160147992194302185137672975173716208846013800657613889528236416948513117826226468096127944930794672745064276541104395 (-7521787392936074319/2000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 303 35 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 303 35 4 :=
  .split 1 false packedTree0 packedTree7

private theorem packedTree8OK : packedTree8.check model ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 3209437924122721045648438760493271485440273498367835488976652329883563902132825866176793498027529379258087249707329157637347392442013031396223093468810904259608848691350133982305396789364400563947928276725406694367889884913028993977654480813719681 (-924131342001405766281/250000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2939869245095951343254436686745434408380514470668726287121553895381816599942170136784154766283145706496553066757721799883434869422999875546586721427498622522243556774910707546877101757656078012103635089306415438269962287449124667221629166341771393 (-1869034903511584161/500000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 303 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2418538559116104883007917176185993467287539734936174492486248049993689265335992990693368658342657715265240312040085705066121881401250215893114155756608257027560727362276537002646571789487055524234344235787244657223178202384269610264104934294106372 (-939815383979759194881/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2037731015829062794055485897583432488842881452637093700525215134097139047212628365894902445393578989275107410541304625933283868558690134095698394714396206105295467669344874087084602159761500387363135934877437584208532307863353946515913271183097985 (-1847156085214238697561/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1040137138511458259016275236725575848607729369602724399763448374676102506535771123924635385680243258306913968164321161213254519973311853058754667501058113340352175881727358591111557676584353893875559956347138966759998024997750520499298308934480131 (-1873995778185901288857/500000000000000000000:ℚ) true)))

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 303 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2476936612768364925543038364753753264652749469458142178120108825658784863806388426062027183480593869352472454131329214545185508084105453879903266568826919693473976159773168808468932278622826981414232617799169950995394902164930854719026473076936834 (-186933400249543679157/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060785467355293370041487608198970022968741095422684798554700593192434140089530720474146821173496503703144645153740411918938090865536048002192937943930254104437792697040361979943378738737654275175027556569527278564893801055060157936580291212226689 (-1878525627855809042451/500000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 303 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2333196804284979647716902118441117207760359022553916053007173012417143705668497872700596711243853643290878694291405024201425029849487152551471502170007813098185550701886296047361933116931853776203464678580668808223107442797918077875018421350924547 (-939799174051549837779/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2049952939298972392906572459692566663249613876220830795795957040130723634595863373122321692205075638132848916863820344753455783670402549503416419644080249803166356910961744754069809063483381796562671912771053199429684321683493701631363989814030465 (-1841856071048112136767/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 797949254219015383246441354036016269314709334255359514391024690060833522007028922882052404515048704109887839609310837116756025216045749155080354781539949484685191960240752111046373758147764099607084342283613020870380462875710170285686569582354692 (-233778613065066437151/62500000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 303 35 4 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 303 35 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2976529701931680084267679653754123316827261092920828524135981034233825684759627035385380356905952170525982965156791305682983661364140954993293551441919373952639403878452931849805220894005069075512511122570696691396803831682567367222496078472667265 (-1868658044607021094749/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2218174727429714651676332497134817956678373914786908926447164862008394129157324132710023286036745564224209278762138885344997941759364450195866523599041929140169081259195320982865875635917606304982999039403272502599468406900834004129796063242211589 (-376454245880063468841/100000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 303 35 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2341178052904098202484212272688901108173720881160370409713773920113018747372529828986816235792583727252325769738182869579810859402228031196596573255510983736267482594722874457766031190155430776400514734427552716994577614026173018223258134227054721 (-463370256024948532917/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1157427668667403052580237387752645355050582160823178332077189608299291276711946981879351778051119361699577888970907346990158941183216729212247630629575905304826213137577119827684007292807682266939746409967579866013730916473289953487676230180241669 (-935798366094563313531/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1168502745748720109054701144452683550005667758036803165130798860272580453541192813280723291178814947451336336003946983209357984304150419866228675013132354756061310462084430437459050880048726055850461268011131073646338115039700606957789589386104961 (-941100781425042102291/250000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 303 35 4 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 303 35 4 :=
  .split 0 true packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 303 35 4 :=
  .split 0 false packedTree10 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 3183555140505830730197520350092510059300283330270444330656779523716854143190821560264258922435050379928105905885993996757425165993998714615130018708716241653107367084503077386421569236702857115310263053151581147732983580463650614090150408877363329 (-936037431103049930403/250000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 3264725922074532725971442629555294763418122134064229944470785497083767318843000633667663060525276275854409281386079970791800069460994776897319814350578285561632868518603211032116391377685893184588429640657057378681933242432863045982208878488486147 (-18801021179332408179/5000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 303 35 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2728017023621130799671186918810420373268737205319977192982350075546942779703062141371090258577062968768678948675992897300198303171525846669107311917054341120973201283099510731853521599770786706753358311549168721344034735776116163590407147440099457 (-470691666596242377147/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2189789849537680473441876732475970064513668843592747018614751673743833294566467907086193417263396484863611417021046861092256427991633396342145140140636456070204688623424418311808915613239029184010149152471660257288081206433162671074161544646135938 (-234299195890725033951/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3074387684510359806667924444145701453293659567758887223869403553241740205601540239615353239145472258384336350963520529737682815280231242719193964975720012794771965704065505179844552212473996460784114239735107037709614157759477987832799608667738371 (-467476343102963613813/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1601261518796408236682631073650477653004940946553348013784557631857770157689398476441515776053744855199452923305368436683251915023900170789407318810396016713944953959967913501782153628425150383662524996933540868473547682734024695594672120537215235 (-1879942553642602778823/500000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 303 35 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2273264325905216562684506474607740880604614333022325642590262349539709856682539141048044016397452157114137266062591039460320199537825688466618170847383989868173303372857316777989493844139313466986592355487720617546628396613314919843257131873538309 (-116621448714251823783/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3221717202935526437029090304177673360791871711951562653582022722657383439245858104521051624863190921158628002589050904132705171106061428499772949948342035368647774354307519636119840958562226570025640923739048220712648458060201253300660309489561729 (-231916760223449030847/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3190445387357232045663987501843314919359581028027768891664429707503281549447372920238392847217164729548195896268453122820249967214242930632836691960849552378275096820257344692926336643198438199895987307669609955480708019759111856176797147914469637 (-1837325154993034494501/500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 303 35 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2342957891819049125512225922772292618616749022931869885841227529369663089967246697482671047056650174973419057987443507971996298541409734996642847530639554050342623431956849135757671762167454172001851081608982577720332594147470917528682077976281217 (-934821862401431639691/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2080227964860345089705722038328529534200748038591753136782168758085813880488060202974721375761220669272725934970419570740715537710182120445004716749867067475670605068629458384219093196327976644807630229202267381109263885192158104558825840218800389 (-941407181444022727569/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1687230848392165104000185244666980841541703285859640988090590550797962463993704493160812162897378025360397364732642158456414553550937517018823086176211877282612197488461490607023134907146929185281193161934104027570011016844654208169073339871535233 (-1878389425539997142313/500000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 303 35 4 :=
  .split 0 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 303 35 4 :=
  .split 0 false packedTree21 packedTree28

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 303 35 4 :=
  .split 1 true packedTree20 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2815222931284079148344533294059391075342704800661241089689898364837909227809928513493272387300526644407420877383699689777141945524077479257337092571461920677962932215347531461871234533488041536657620902073968631531700251397877101223431197641674881 (-368387226095930150223/100000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 303 35 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3098950800348961208690137627675292002681107826588884053093232398975932528389589395658945187964173362611564181009849264869828203685760530545958531068186144396873374156795277227935670822854626260727991815765359957153466280603124289689472264986136705 (-1833300956455765839/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2691716092579219301846441361353119306279781306963641060121447820926587102671444930704560964993429586354519239392792646350721303138241832837680718181646432685694870021057156882105997227789289095930440745588918194556980165567087323639049329970057345 (-1863098259732973523031/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2567696650264831747132209685141081368167571988454046402478693566802097040448133233256855903059954376609439981897777970306220452849387883021841471381660181421979335875537754316193981998002162933090210107032738491629012638714387610067316535529255042 (-1861201284637941178929/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1965055232553987122262364292173517415345855604351227681731395702250897183392707847335415225691463628282263082415126225593951157500177177269185082700849241413892860001309764240494737671513648451945817024895277897849434557715023079780902572814905474 (-373267125629982634293/100000000000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 3016795783384262428233021060447864507762972625509712662381520872525882124973906125251161335272671337947528804333425482988805851849916597635443773325085697409732697490238552470862820762192690641708079083889293825863473476038566631186863914761699457 (-365686499227089621/100000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 303 35 4 :=
  .split 0 false packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2758058121691794316870133009053885736431203295506377056087146100626623632188634714862418102395443483373205154072732505002655219274413179435367435882451837911702433163981554820736340934102072661319507663377811965076969663982959389229364980239786113 (-1872984428018136597/500000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 303 35 4 :=
  .split 0 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2834647534547274418684428332100945707167347924972717727776842490487311634833997164246695787025013665908690204040783817633908683895379739593988112504206942604546465804156654107592349573816572694051343229250566826805002168563923672788031758952067201 (-470574138119061711897/125000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2286818732243652733069904322912517110713466010864670023597976864619466129988240647377909590803284488116974654432525951707930026790638793810538427120307921110443319248057368519123946996294155315455953267806494593216921206320657656266461805035278465 (-937593803536319356593/250000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 303 35 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1610704078406650639612204454004594064550576959876387905626270315418426279239073969112802920695788457167361707136510319459262677775647360653322613449549210611287672324194446022169279654206420865403899328511510973458572772866127419760924917626732674 (-29362917567625229079/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1806609248473542659014040818038249034444032661148160529917524522913122191024358715166115767171389011943431726926924007978709841300876406272686116574994683973283800388641937463816787991050495547343944887691305159636740363516049437877757661002268931 (-470448188223421610943/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 585602245235729844707297506331697407377698229254155898816787740310457810891301958294648227117654825773254457879074670315516001374731736468222675829927607726661246869944773002983376360560597893777917497503424181961150268792992508902505232271839362 (-235155238108293829233/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1141570974064426290851643216219565726144009192769099733440837456457878733727533805853456960755645161403689338786804337897948853573544533036490350513218100549815021690907407292224952539475721421781242813820979747698893160399735358909593701075689601 (-2344321198980350109/625000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 303 35 4 :=
  .split 1 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 303 35 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2935667171797462247760552548758548202091067796815570517626356864730101527057045628270604173129668549989286520630503495545902409162856117117406205629760481409152841822653697066254313393825159738170325106796821878674607177680715576876973507005366401 (-460856327818818847113/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1050243894871850410432958273358984201910833210180992968409216848499696013826524083056658446394772161744567474953621257229223301424712091200388737075641165324855819442673617010874032383299979240992682569547971296916714752376545820606870251492585602 (-470736970937879400309/125000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 303 35 4 :=
  .split 0 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2416311233920071670180752993418987202411263410953430775881693608466913993093554511558688012040966056012406719326313006453732387749251651991992447416021907332610928536794265586599630750734158721901964717155077086678087674103359836371830718712606849 (-46356498613639672473/12500000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 303 35 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2998088773080543593124355032096626489645855753201532084456500821061844578426594796263914976709875793192659809528015749949208147673990179582766222918481777270788377541776706873678210650816867266730064179165098714211223804756956021009090208795594881 (-1826069221696599267/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2131509736390702225452292564816121673259971976395360581203463105664479436440874189973394645319806419942868002183000836228439937537661317007729927373144691521052954232399439799981974753435019768404121703184048978432517920662352756712833425066975493 (-933883917975691871973/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2227207204152335220044780716457940922335443192764909982915143948006278312566314972245829302819580872861938011212132862406288770964466757484657364800252179764524236658516042520808624636994667845456822129215987923345253588590607046005735971237712001 (-93811790924380370607/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 584601808648415503644718685880957367441708711437075928551985227021712207697116379567442584437307424580316427391317510416298795329689339092931626594167630760732383605492124900152311398033053459464286796283159330384489466592931864813958765791543425 (-188022000332975791587/50000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 303 35 4 :=
  .split 1 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 303 35 4 :=
  .leaf (decodeClippedLeaf 16 2045293039087644118210014073841725116860337464257900722486441217718152844779020611965813954303818390662692357251887235980315705476199219630224415199205945568956210847037885339869208995010757259974261407349429175381302605784946891623541147521716353 (-116045070783878761533/31250000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 303 35 4 :=
  .split 0 true packedTree44 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 303 35 4 :=
  .split 1 true packedTree37 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 303 35 4 :=
  .split 2 true packedTree30 packedTree51

private theorem packedTree52OK : packedTree52.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 303 35 4 :=
  .split 1 false packedTree9 packedTree52

private theorem packedTree53OK : packedTree53.check model ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 303 35 4 :=
  .split 2 false packedTree8 packedTree53

private theorem packedTree54OK : packedTree54.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree53OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree54 from rfl]
  exact packedTree54OK

private theorem numeric310Collision133S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision133S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision133S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_133 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 133).1 (representativePattern 133).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 133 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision133S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]]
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
      (representativePattern 133).1 (representativePattern 133).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_133

#print axioms solution
