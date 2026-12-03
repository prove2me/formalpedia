-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off02MinS0_Box330Off02MinS1_Box330Off02MinS5_Box330Off02MinS9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T20:36:47.441678+00:00
-- url     : https://prove2.me/submissions/41fc98e6-14d0-4b44-bedd-c0240b7d706b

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



@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl












end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def offMeanForm : FrameForm :=
  fun t => (1/6:ℚ)*(coordForm 0 1+coordForm 0 2+
    coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1) t

private theorem dot_offMean (p : ℝ) (X : Matrix3) :
    dotForm offMeanForm (chartPoint p X)=averageOffDiagonal X := by
  let entries := coordForm 0 1+coordForm 0 2+coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1
  change dotForm (fun t => (1/6:ℚ)*entries t) (chartPoint p X)=_
  rw [dot_mul_const (1/6:ℚ) entries]
  dsimp only [entries]
  simp only [dot_add,dot_coord,Rat.cast_div,Rat.cast_ofNat]
  unfold averageOffDiagonal
  norm_num <;> ring

private def relative310Escape (a b : ℚ) (i j : Fin 3) : Row 16 :=
  asRow ((fun t => a*coordForm i j t)+(fun t => b*offMeanForm t))

private theorem relative310Escape.sound {p : ℝ} {X : Matrix3} (a b : ℚ) (i j : Fin 3)
    (bound : (a:ℝ)*X i j+(b:ℝ)*averageOffDiagonal X≤0) :
    (relative310Escape a b i j).eval (chartPoint p X)≤(relative310Escape a b i j).bound := by
  simpa only [relative310Escape,asRow_eval,asRow_bound,dot_add,dot_mul_const,dot_coord,dot_offMean,
    Rat.cast_zero] using bound




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))




end HlawkaSchatten.MiddlePrimal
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

private def supportWords_packet0 : Array ℕ := #[963492353169694736170351215952622844333834842041484716104404119734116300584242581206087346593099521812502395971859654736412687216228880107912187564727681259221346183186672271930336240863409720982178439250229768643967282977835753358045539477518094301622400442670956858989063557466060675345362123253214653413620341812254325269017687757133411426565380918518516401037888358735042902158811517715380047714247291741314476,
  911764179581500392954135330235421136251232339030679532601569548709524190325538329016522515880697265940322549994930524266038795378413842693459194372505875963830124514976346688594006092827093831143436503680570429344039012719849222777263853398629568394751657201237141842829343241313526767527452954136104041417192584379062610817987155208681063603986180325338180572879933646541560875150909626842054491776858694115021554,
  982307725079527447587524844373065515751170277223968073469608597914875981164978446091368166275288504890263342646313521028778030851587625818039451127768958194308873070733046075471495918353843005354672542518025069434434971342895156402980085511949616389969942786333871337791252150301813754568606185698522620202765206883859697137215992697302962485913158399083757428368901777869284809198223813614553452646315764725746934,
  395480378512147185361263375847375645481773225453550878405927351530566375961165252216206391904956818249415155988701936839010892479863786018938548070774075983793169293716431408971003779964037574498777349520663961224936865004977765966865266671057809239709841766810424293318903375023411487902063112075317706011169449883182676899643740292448358219652713652755645359578634169748936209701911494719503971980476475809442963,
  865764641057264662168964899090563812830921686794852408705823971897027755881899238374412162163113073242825518005944341611223814749654957734218345767553728132767328028883707656674757935793650032788270106651920810170925341527033898027008108239355218772933084492503815786565862254962570676172359380939823129654388316247156701244502326933155900840585644482030929223852868467144190675426427951091574054947056309399188695,
  794456772778789797869682523395283406960059829221731764613889717823401181478564452253612570522300217189939974663959458670785550173438638347798924264883015075426902228202356330530637923405599793608269197353639783917984354129287766214012696365718073417998237063970815201168601483478455822973906987289304322273972355158540118555296583067365]

private def model_packet0 : ClippedChartReplay 64 93 9 1 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(204591/50000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(771263/25000000:ℚ),(408743/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(408743/100000000:ℚ),(771263/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(204591/50000000:ℚ),(1747117/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993310325761/2000000000000:ℚ),(872627/50000000:ℚ),(771263/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1241647488167/1250000000000:ℚ),(1540883/50000000:ℚ),(1540883/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1993310325761/2000000000000:ℚ),(771263/25000000:ℚ),(872627/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 93 9 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269038981347625095270129615803722936434254107824560832597273670160744686801538575664884858141630579424951525574795572533458747721259232151645465122538658508625893572470774533967311818742585364532212231573395090071449491788127785234239239996997888 (-1882585922804851707/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268166643568830320274999552276494933481599938834166531182221017222950069153768346912551281060130354988927977863797612395103022368844154772487825877415207308686949222275518355599785499711823432886607324118174226004840282081480412122202021084168448 (-1882083546944337351/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268287839940533522265142639348603312470187142374529480540683193057837080867086988672075731579521232875378430124025691276339057536757429558303836984780150459414209528623947402199528806356047585347452678381086313242366732467395865760041281907491072 (-1882153367202850851/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267591240807749011891145979681328356777138932543669634508509287761883339009390033116098466935426146886106192051611852637275704250579046135705014770351980758746339949220013152083003015782163730563375437280798251649839377174400266448920276505624832 (-940876083702382479/250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269068752990190745164637628335859542598751883641072021804414129692612928962678181109547385162523405913315363213247915165128060069539713295486614783303428332634384530269337014960468412161935298168466296792311805225925034324691441192674683174793346 (-1882603066975140957/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268765983459847611729822577980719160427244985150469386589494192522587532378942373649150120416160258466058277216448577763384396680476339089430064107271812505088922939834575801557519078353603043333384579364430434098901889704609466462446774035251330 (-1882428713889851301/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3257044760151825403835161633265207497778463826577591533598175612661302031263583283941838820278065401623217354047769297389807944769758219926290033060472862081305719059228697606149733511427987397912012561269924008895715459898430472195999327173116164 (-468919654486854723/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268039456402908928902081681443548345609413541882568815163080383699726880951749929174473619823169792487164437501963459768901247129868160577497092468713303359328541271896738042555540455235984705617041676653178132749494252676949594277764853596184704 (-376402055197990023/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267655550681322143634339497165802308322026050609044314122684290091312180376394548535693645455442538824118113671424399993051235203889367603497160253268823016784369670430948872445894631491191599410461770344916271534892482910292874897265890132181120 (-940894605590524929/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269325132935748646439797062263154835208528995929183910393490050591221001131941605028977467478552436863211244600888871456370619178507500757593925745581894235700505073757233066680577527962389913189313963137358222545682373513134846537149451234852992 (-1882750688530237443/500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269424345697368945259388370215911510406183058973150381363358095431817425269818740848716360797370117103596266640939801982933092376345694836746759885986445322933539974616406572231078563810495625008435610779653561779573557370063644778169561042157696 (-376561561580918667/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268775985481497394172377524618809904897610145123372457894820260415573043059741735093143999226912939991996984296589990622015385021586395653723650441746244069955478510943116844840413546924444957682924103045993202714734460899290510985034182560829568 (-941217217883321271/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3256866677281991035910496276472063772233192560228030668768773442485747150129334221145422512918619876949412954461104175275409936049262479508746560315201873741385040231590547776758702717611316029328036656106481676922603612790944421002125227665031431 (-1875576119374253673/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269601256455291402015752325444454725704680752754347274784723283431203105266486295018502903100596173484203112207503116067939715821218981112785829887090022394367462324417419254002895577343974846950930107005554321213687757491801978258920793102516488 (-37658194385345193/10000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤93) (j : Fin n) :
    Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough93 : ∀ j : Fin 29,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h93 : j.val<93
  · let offset : Fin 29 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough93 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 93 9 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269038981347625095270129615803722936434254107824560832597273670160744686801538575664884858141630579424951525574795572533458747721259232151645465122538658508625893572470774533967311818742585364532212231573395090071449491788127785234239239996997888 (-1882585922804851707/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268166643568830320274999552276494933481599938834166531182221017222950069153768346912551281060130354988927977863797612395103022368844154772487825877415207308686949222275518355599785499711823432886607324118174226004840282081480412122202021084168448 (-1882083546944337351/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268287839940533522265142639348603312470187142374529480540683193057837080867086988672075731579521232875378430124025691276339057536757429558303836984780150459414209528623947402199528806356047585347452678381086313242366732467395865760041281907491072 (-1882153367202850851/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267591240807749011891145979681328356777138932543669634508509287761883339009390033116098466935426146886106192051611852637275704250579046135705014770351980758746339949220013152083003015782163730563375437280798251649839377174400266448920276505624832 (-940876083702382479/250000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 93 9 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269068752990190745164637628335859542598751883641072021804414129692612928962678181109547385162523405913315363213247915165128060069539713295486614783303428332634384530269337014960468412161935298168466296792311805225925034324691441192674683174793346 (-1882603066975140957/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268765983459847611729822577980719160427244985150469386589494192522587532378942373649150120416160258466058277216448577763384396680476339089430064107271812505088922939834575801557519078353603043333384579364430434098901889704609466462446774035251330 (-1882428713889851301/500000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 93 9 1 :=
  .split 0 true packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 93 9 1 :=
  .leaf (decodeClippedLeaf 16 3257044760151825403835161633265207497778463826577591533598175612661302031263583283941838820278065401623217354047769297389807944769758219926290033060472862081305719059228697606149733511427987397912012561269924008895715459898430472195999327173116164 (-468919654486854723/125000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 93 9 1 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 93 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268039456402908928902081681443548345609413541882568815163080383699726880951749929174473619823169792487164437501963459768901247129868160577497092468713303359328541271896738042555540455235984705617041676653178132749494252676949594277764853596184704 (-376402055197990023/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267655550681322143634339497165802308322026050609044314122684290091312180376394548535693645455442538824118113671424399993051235203889367603497160253268823016784369670430948872445894631491191599410461770344916271534892482910292874897265890132181120 (-940894605590524929/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269325132935748646439797062263154835208528995929183910393490050591221001131941605028977467478552436863211244600888871456370619178507500757593925745581894235700505073757233066680577527962389913189313963137358222545682373513134846537149451234852992 (-1882750688530237443/500000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 93 9 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3269424345697368945259388370215911510406183058973150381363358095431817425269818740848716360797370117103596266640939801982933092376345694836746759885986445322933539974616406572231078563810495625008435610779653561779573557370063644778169561042157696 (-376561561580918667/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268775985481497394172377524618809904897610145123372457894820260415573043059741735093143999226912939991996984296589990622015385021586395653723650441746244069955478510943116844840413546924444957682924103045993202714734460899290510985034182560829568 (-941217217883321271/250000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 93 9 1 :=
  .split 2 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 93 9 1 :=
  .leaf (decodeClippedLeaf 16 3256866677281991035910496276472063772233192560228030668768773442485747150129334221145422512918619876949412954461104175275409936049262479508746560315201873741385040231590547776758702717611316029328036656106481676922603612790944421002125227665031431 (-1875576119374253673/500000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 93 9 1 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 93 9 1 :=
  .split 0 false packedTree4_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 93 9 1 :=
  .leaf (decodeClippedLeaf 16 3269601256455291402015752325444454725704680752754347274784723283431203105266486295018502903100596173484203112207503116067939715821218981112785829887090022394367462324417419254002895577343974846950930107005554321213687757491801978258920793102516488 (-37658194385345193/10000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 93 9 1 :=
  .split 2 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree12_packet0 from rfl]
  exact packedTree12OK_packet0

private theorem numeric310Signed330BoxG4S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG4S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG4S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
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

private def supportWords_packet1 : Array ℕ := #[978010393087880758182269197246069478048638824343023101533085629179881424069109002347870226515958485712485062903820744569295432486276748587938396793475903861109256450790547903044331718702330334837449435091400360434679423784384468678223595593418534220288742825015225438928050765559268108311857718025319956377529756395017116379742633075207359833088375490900026884505582874297978110297013386801941475306371369164831324,
  970267291045050646731952173251831839848184875671365210674280280747914462479328927177623237395053532775291513281694605427449170521787128645598754188018933470427900561223392708564856508557116358779982225146988416219154585708436619183608292758900351573230892359300473292214877876382047668367540957458848590981220265370850898938037203737554886393842733566121876953906579033524991109277908775555788168524438956511683168,
  962915251532152641822956589990214071146370119298578698800561091656710347007901306018752197221905565363991067593067632642801929017634118824554908556185964147264476759089156264495058134150642829689381385175775972815986122413884611526424191193060817481970273284635106900682217401602128413034662990828262458949927861835157252906494750147698162169278330455591043185193329190932425245066684983831861984205870193946274250,
  982577835432347723193308205156970109556617293253516178199386469308552232670795806247869932461686869378537118878398217004351278618810616061207057730384279058325333259757795158250236270461526486673483050934669945765488515439835353008055350235213680012758363081674341479986972652377855102701739191286005863448808224941275619422482679101877832601601280138671128626739681161691121645928241873695917938334699300700271766,
  878871625406563162632788380468961056085334888126458366288923300088109232894638750968987833310268048302777020547326711916134005481124747333162810324011777164156160787853579755191699654163294972962058015606328625724216819033218599150833360769845712082684914116636713051949358906936413793116257430725013790783877002340816701688991130329039144263471983645935749722140683958166581552443202157737575873306398638591895898,
  884132722957482212528716585821889327716876110272069417400188169465343338870844944712212998015303388949653580991699286878065540644299610441720424176974144051144452470889800386059648306086812792653065826951835472319149413663666349351292541809049060893803776753648803736742444808177389121575322981524272471221174427758733296179385083574209684578348715491011491923431164616619676449359223107519124619950274819784366765,
  623937020926061371770288993765320357526699665207903010452940520659925295431734813293512881122935463865595665070817435629295290101]

private def model_packet1 : ClippedChartReplay 128 101 5 1 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000027/2500000000000:ℚ),(25193/6250000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(498343085101/500000000000:ℚ),(381769/12500000:ℚ),(402661/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9966861705697/10000000000000:ℚ),(1726799/100000000:ℚ),(381769/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(86431/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 101 5 1 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280251482038894999379351874319709773235505834872028165721457556552218528369074474092618883875934121937670746532615188392923392390576764113322288649922970969607447683121186598578293357586092068178942348398953167313061173585645032685853655117152512 (-28422349386346980440727/7522949218750000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279364688213184957878058097620209156374479793810672232733670607818376991563776097391833345289379826117213772443745204603585460997127224922883850106627283069443155398304362904670703315881365737444659057823734275378071713646475527002048664638669056 (-454634655736631773055823/120367187500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279477653754573049255721377271159420709444635101870452172322870127724285773380781048104403136992836631811506067879198236041985598749135448775542847713434879108073602561518732829357541889353958305632972951708489456307171081724808895196666899546368 (-909300614159296792033521/240734375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278764254351049344501347813529618495427861167271574976382653784683899475155888414631403917251277942712335621352078055336725897228796696792221461856730816862851950109184603025575857672634185535545602026828634862890269121473993709181186009595461888 (-454551413344099321425639/120367187500000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279141622292859981709658214731257014911841257012632790364623249604671807351116312833539220988245844694354053407004922246643515469567521781993178234782891163661250353788557150952084210336289372553485672033790501892545416466485147579028762557051008 (-1818414901031931901007667/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278821505506219293228432745373515310620908269332692202196951856686198303294769077752194005805949759675268003840782032977716877003732516604222735939838060992309785092134489704548447975321723148963175334731787580079483360064707036787218902152249472 (-1818237369254248275311931/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280615019060144138677767007888294998069425200907494662840639892456392424908088062879898604687699780511824056641615419076051306944715514299413008455886088780721893940882071446135179307704864702142877046253791371560129735789337777253619289645113472 (-181923196576474857438807/48146875000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3272361397679601551960315440825543372634635506400087795589431165387976177031019816049960913682228499673506680662112157383773839137671112833188334364330399959491606955663938315110296465648185990617425663943082575442625030187419759995277571068534914 (-7258620120272788861407531/1925875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280607673825495403577885236891375368142906470773864712763052342421922780260728298414441428588472104135889466594145441179700299680370809253886215048910597620364330052872329591885503458023212508089190709243127816848928125462740770360352101533307010 (-7276911561099770108281011/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280055817490379975373131726163490046511737719510475787055532987261451533268542586511309357859437387013309757539848081492215968730033044557005263680426573704856397452611018982566731943694708916546418415884124839311018080315882953336563835570671746 (-909460936843355429416713/240734375000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280270157688693269115758503847277845151995803710707421346891895041153863338548498003619820171536566385396496373382484837539254225408756022556083101362518397193881475252528352651639456943770549778728907676250328048302771144394441876903610901356674 (-1455232570564336696045443/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279833168320957144558928988069534880086035927911320919930796964696608638771620307024164545584510352590468356232072940290021319716303051089266355352310713916048317199503267850567985829444357054576523729212755352195154002283195288772318937566675074 (-7275193560873479571770031/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268659243135058882014019706919624587988208422086767649612809888917542136745784601673787800471015499243472775860879308328031855095939879081780278183999752421865961831780679070250459592480282802534496491997030083446649897574099068446462275883339906 (-3625204031268523562843511/962937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3280865642633867439617423564538302473319619577939369456031071793791478337970556195313540122284877123953072099642808084416874093626931225682611326238297099583507701089604316942415527446407679512657639806725796939894767834837712039579691036357247236 (-7277483703589765819407531/1925875000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤101) (j : Fin n) :
    Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough101 : ∀ j : Fin 37,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h101 : j.val<101
  · let offset : Fin 37 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough101 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 101 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280251482038894999379351874319709773235505834872028165721457556552218528369074474092618883875934121937670746532615188392923392390576764113322288649922970969607447683121186598578293357586092068178942348398953167313061173585645032685853655117152512 (-28422349386346980440727/7522949218750000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279364688213184957878058097620209156374479793810672232733670607818376991563776097391833345289379826117213772443745204603585460997127224922883850106627283069443155398304362904670703315881365737444659057823734275378071713646475527002048664638669056 (-454634655736631773055823/120367187500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279477653754573049255721377271159420709444635101870452172322870127724285773380781048104403136992836631811506067879198236041985598749135448775542847713434879108073602561518732829357541889353958305632972951708489456307171081724808895196666899546368 (-909300614159296792033521/240734375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278764254351049344501347813529618495427861167271574976382653784683899475155888414631403917251277942712335621352078055336725897228796696792221461856730816862851950109184603025575857672634185535545602026828634862890269121473993709181186009595461888 (-454551413344099321425639/120367187500000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 101 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279141622292859981709658214731257014911841257012632790364623249604671807351116312833539220988245844694354053407004922246643515469567521781993178234782891163661250353788557150952084210336289372553485672033790501892545416466485147579028762557051008 (-1818414901031931901007667/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278821505506219293228432745373515310620908269332692202196951856686198303294769077752194005805949759675268003840782032977716877003732516604222735939838060992309785092134489704548447975321723148963175334731787580079483360064707036787218902152249472 (-1818237369254248275311931/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280615019060144138677767007888294998069425200907494662840639892456392424908088062879898604687699780511824056641615419076051306944715514299413008455886088780721893940882071446135179307704864702142877046253791371560129735789337777253619289645113472 (-181923196576474857438807/48146875000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 101 5 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 101 5 1 :=
  .leaf (decodeClippedLeaf 16 3272361397679601551960315440825543372634635506400087795589431165387976177031019816049960913682228499673506680662112157383773839137671112833188334364330399959491606955663938315110296465648185990617425663943082575442625030187419759995277571068534914 (-7258620120272788861407531/1925875000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 101 5 1 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 101 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280607673825495403577885236891375368142906470773864712763052342421922780260728298414441428588472104135889466594145441179700299680370809253886215048910597620364330052872329591885503458023212508089190709243127816848928125462740770360352101533307010 (-7276911561099770108281011/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280055817490379975373131726163490046511737719510475787055532987261451533268542586511309357859437387013309757539848081492215968730033044557005263680426573704856397452611018982566731943694708916546418415884124839311018080315882953336563835570671746 (-909460936843355429416713/240734375000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280270157688693269115758503847277845151995803710707421346891895041153863338548498003619820171536566385396496373382484837539254225408756022556083101362518397193881475252528352651639456943770549778728907676250328048302771144394441876903610901356674 (-1455232570564336696045443/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279833168320957144558928988069534880086035927911320919930796964696608638771620307024164545584510352590468356232072940290021319716303051089266355352310713916048317199503267850567985829444357054576523729212755352195154002283195288772318937566675074 (-7275193560873479571770031/1925875000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 101 5 1 :=
  .leaf (decodeClippedLeaf 16 3268659243135058882014019706919624587988208422086767649612809888917542136745784601673787800471015499243472775860879308328031855095939879081780278183999752421865961831780679070250459592480282802534496491997030083446649897574099068446462275883339906 (-3625204031268523562843511/962937500000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 101 5 1 :=
  .split 1 true packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 101 5 1 :=
  .split 0 true packedTree4_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 101 5 1 :=
  .leaf (decodeClippedLeaf 16 3280865642633867439617423564538302473319619577939369456031071793791478337970556195313540122284877123953072099642808084416874093626931225682611326238297099583507701089604316942415527446407679512657639806725796939894767834837712039579691036357247236 (-7277483703589765819407531/1925875000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 101 5 1 :=
  .split 2 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree10_packet1 from rfl]
  exact packedTree10OK_packet1

private theorem numeric310Signed330BoxG4S1Grouped4Support16 (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG4S1Grouped4Support16 (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG4S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP251D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114883984392, 10114883984395), (10230185370998, 10230185371001), (10345902448039, 10345902448042),
  (10462033523797, 10462033523800), (10578576926225, 10578576926228), (10695531002572, 10695531002575), (10812894119018, 10812894119021),
  (10930664660319, 10930664660322), (11048841029462, 11048841029465), (11167421647322, 11167421647325), (11286404952338, 11286404952341),
  (11405789400193, 11405789400196), (11525573463497, 11525573463500), (11645755631488, 11645755631491), (11766334409730, 11766334409733),
  (11887308319827, 11887308319830), (12008675899138, 12008675899141), (12130435700504, 12130435700507), (12252586291977, 12252586291980),
  (12375126256557, 12375126256560), (12498054191940, 12498054191943), (12621368710262, 12621368710265), (12745068437859, 12745068437862),
  (12869152015026, 12869152015029), (12993618095787, 12993618095790), (13118465347665, 13118465347668), (13243692451460, 13243692451463),
  (13369298101033, 13369298101036), (13495281003092, 13495281003095), (13621639876986, 13621639876989), (13748373454501, 13748373454504),
  (13875480479663, 13875480479666), (14002959708542, 14002959708545), (14130809909064, 14130809909067), (14259029860824, 14259029860827),
  (14387618354906, 14387618354909), (14516574193705, 14516574193708), (14645896190752, 14645896190755), (14775583170545, 14775583170548),
  (14905633968381, 14905633968384), (15036047430196, 15036047430199), (15166822412403, 15166822412406), (15297957781735, 15297957781738),
  (15429452415095, 15429452415098), (15561305199402, 15561305199405), (15693515031449, 15693515031452), (15826080817755, 15826080817758),
  (15959001474425, 15959001474428), (16092275927015, 16092275927018), (16225903110392, 16225903110395), (16359881968605, 16359881968608),
  (16494211454751, 16494211454754), (16628890530854, 16628890530857), (16763918167731, 16763918167734), (16899293344879, 16899293344882),
  (17035015050348, 17035015050351), (17171082280625, 17171082280628), (17307494040521, 17307494040524), (17444249343051, 17444249343054),
  (17581347209332, 17581347209335), (17718786668465, 17718786668468), (17856566757433, 17856566757436), (17994686520996, 17994686520999),
  (18133145011583, 18133145011586), (18271941289197, 18271941289200), (18411074421310, 18411074421313), (18550543482770, 18550543482773),
  (18690347555702, 18690347555705), (18830485729415, 18830485729418), (18970957100309, 18970957100312), (19111760771784, 19111760771787),
  (19252895854154, 19252895854157), (19394361464554, 19394361464557), (19536156726859, 19536156726862), (19678280771595, 19678280771598),
  (19820732735859, 19820732735862), (19963511763237, 19963511763240), (20106617003723, 20106617003726), (20250047613640, 20250047613643),
  (20393802755563, 20393802755566), (20537881598243, 20537881598246), (20682283316530, 20682283316533), (20827007091304, 20827007091307),
  (20972052109397, 20972052109400), (21117417563526, 21117417563529), (21263102652221, 21263102652224), (21409106579757, 21409106579760),
  (21555428556084, 21555428556087), (21702067796766, 21702067796769), (21849023522907, 21849023522910), (21996294961095, 21996294961098),
  (22143881343333, 22143881343336), (22291781906979, 22291781906982), (22439995894684, 22439995894687), (22588522554330, 22588522554333),
  (22737361138974, 22737361138977), (22886510906787, 22886510906790), (23035971120996, 23035971120999), (23185741049830, 23185741049833),
  (23335819966460, 23335819966463), (23486207148948, 23486207148951), (23636901880191, 23636901880194), (23787903447866, 23787903447869),
  (23939211144384, 23939211144387), (24090824266829, 24090824266832), (24242742116914, 24242742116917), (24394964000930, 24394964000933),
  (24547489229692, 24547489229695), (24700317118498, 24700317118501), (24853446987074, 24853446987077), (25006878159531, 25006878159534),
  (25160609964316, 25160609964319), (25314641734168, 25314641734171), (25468972806074, 25468972806077), (25623602521220, 25623602521223),
  (25778530224952, 25778530224955), (25933755266730, 25933755266733), (26089277000086, 26089277000089), (26245094782583, 26245094782586),
  (26401207975772, 26401207975775), (26557615945153, 26557615945156), (26714318060134, 26714318060137), (26871313693990, 26871313693993),
  (27028602223826, 27028602223829), (27186183030540, 27186183030543), (27344055498778, 27344055498781), (27502219016907, 27502219016910),
  (27660672976967, 27660672976970)
]

private def supportGrid310SharedP251D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP251D80N128[i.val]!⟩

private theorem supportGridValid310SharedP251D80N128 : supportGrid310SharedP251D80N128.Valid (251/171:ℚ) (251/171:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[909513548730534128793101287602617348770016886534278463141094848083719592229635071141028036949936309198938544923325052893165394771165920029745999090557309678232112107745615110543155346282836744422923579116762992514765638452156242567912272923127525204566666326796802646792573006050311108376415599803712437464610539770108934508157517583381659703936712464310671390570372016010748184737059386851288843458249655003850848,
  920588269855860994579139674864135663104818035434033884338663782196621536535852142850805897439071387579158508872205559084595238940144001875188045542681794105885946030872105868921420646012994572398528476544106461896234928131741964783962213473328753250957367657249412902686297797966116612321300341100616034426279622682822008759833896372131440350835478676813751766941591384964014635107915627854796038904298689866757187,
  920004213415520391343094918618240625725548970680726385868837956879824665842281930313427201397554640436921904882506108870887010077393140083924437402102505666139298125566625210590902051491402089350250524085842187940125793087714438241227091152098680514434951304455430901900018673418172951781937132683318499481627376516735948149156386525903801172177148181291646293868434884504376007132083447332111686021847973935590596,
  864097900778302722382855259226460373598152116456118798973791605749618264383869747195689979976109228380457862573420016681700626989595983164566805990403778742450104082079155166803883305141417252134794391785287261638912107552296641108852827042811417342081002747885504716918796994198292398653403292737578112819948813369776349447204524254456331929835390046049021089030374103550753936033228485198834444386181846977816671,
  393419380917594447047395856276875845548824646176088996512585185486339598453907968866456272619181730805894270650192126844993205309248014160699465946517071433373181189636649235411180645584656059937098688964928550221712365869413800855619234959806538369637090487585561377553655053971130252403027688082893851588104147853478729986800631916642309215490452766841576966544946470143666278683451276044882031021426611412298012,
  343117710402047261379555522611752456869030878619145981406613224112544343589374517371852942801778512831675549799989232091920699611355480921347870237021340312109527543850083287728614920163468097499190133430319176550524579093993569111552439919570333066919232727391415190885893722763079060]

private def model_packet2 : ClippedChartReplay 128 91 9 1 where
  core := ⟨⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N128 (by decide) (251/171:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(379623/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(733411/25000000:ℚ),(379239/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(379239/100000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(379623/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(165497/10000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9936218249553/10000000000000:ℚ),(2930701/100000000:ℚ),(2930701/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(733411/25000000:ℚ),(165497/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 91 9 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324595288739565782379884698062951442787762800671624764806291272151242474724555628782378610709560879000391620995163463424153881612584464075837594180501211388981229059162680688824105573175690382154455068580666412844679469195732864893176934809071872 (-9911780005625490649249137/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323719955563662228008084938223109890554942287218011717558770199526139873619565199453622565868592488484423764780059460797763586580895268224580731105235009372377583143834755927839309748654432746362283266542651897859240246746233795004578040028983552 (-4954585309925930217953733/1294250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323869543090568524497226993522927920582113890522246059069216020209096135073324252953137609173252480759423738047866290330909814079325870197462182520585407758897886098701470038766881906040258027879837349513377769921849585253258016917642892101415168 (-6193510254821924793/1617812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323195865257396644247502151012694441699517881249339391143202308557518798682730496946635809100562451386769082052237166174872881719003911677079870640862538152860814385895415202363430932830591706513382312596060101613159609675296603460695667087634688 (-9907607932492468743098553/2588500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3324669418306269098113355449604326957282077256744843589258263873799341496704208742638281246050163432271601967748426921067274413599024416872677269644562340370866693420945694056233989723660319562570750396985338239941535007027470249422161926683627650 (-4956000625747414564928733/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324397670671197588741641851137670117847564974130042775579246158240226826956987130744819787978082782702794192147516864682509795096111432174193943114145554086284365047947185119112777562291772615041273871556360775260985419312134186721711419470520450 (-4955595485471595933216087/1294250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313968349112614961709339744486041003071090903197669947254614901560668442558680776279621020715606537497223316332608927978219350036689767017342192101379154310979352140094122589641339509929681125466791014818753708959186700968052399220645311033504004 (-9880097720461007848556217/2588500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323582323578258414630529504191482027666966306387194770495639728251099912204132248081161346345890403918824140121953577646171966858259758764196654080485529128047248097191339668507910673270009551803184901310587426040781625226571035349909999646560384 (-4954380000871036693928733/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323192687531768631626718536901279051313116415623887314874324524399768494927793541439489003645551065971919947061517461881045209811372940458714510176574683534837182878472448864327574096155652598498453935037408474111684808760709208262982186565497089 (-9907598565844072710998553/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324677623089653266240062030158157574866784615417077498055902305785732264659267311783386602452094606852833748765941722007837939374562473538210935541016082792978543654701712905324591754910217379738931713502270209457770452694402045019733469313069186 (-4956012850859726993097483/1294250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3325041238251696118039465386857449367219386008991874851564799281300530658058441947984033067739460230288282585580520932960829543049614808694985493361781897455794485941845634699969900029616128030094594565097443528028116684195847494259445357755338880 (-4956554837997203572266087/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324399259534012105060063817055697193334831815786211735050983155470940842588431124141413276290285981066385951185223180908487671663023492989964074376935380124746468835886478332900569036862034633708334854452106348819905104087306463003501081644257408 (-9911195750309975831713413/2588500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313115833048598378038793605866883444084898093640785796449485972584561043887177275684641725431468599768018198370415677247602471119416462440392415137079676993750131729741740919643625490955356443702933743047676044561781620807709578952603557338935559 (-9877555744343354155781217/2588500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3325125213558460146211532546646489363108620324059720459892533387523859925517814567662379766847026796216335219294770945950717766053746144791698499747464394801902056090423211964528298483517841132437337014853752163709153354671134839594939266579165448 (-24783400430038639383/6471250000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (501/160:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤91) (j : Fin n) :
    Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem supportThrough91 : ∀ j : Fin 27,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet2 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet2 offset
    rwa [atIndex] at valid
  by_cases h91 : j.val<91
  · let offset : Fin 27 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough91 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 91 9 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324595288739565782379884698062951442787762800671624764806291272151242474724555628782378610709560879000391620995163463424153881612584464075837594180501211388981229059162680688824105573175690382154455068580666412844679469195732864893176934809071872 (-9911780005625490649249137/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323719955563662228008084938223109890554942287218011717558770199526139873619565199453622565868592488484423764780059460797763586580895268224580731105235009372377583143834755927839309748654432746362283266542651897859240246746233795004578040028983552 (-4954585309925930217953733/1294250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323869543090568524497226993522927920582113890522246059069216020209096135073324252953137609173252480759423738047866290330909814079325870197462182520585407758897886098701470038766881906040258027879837349513377769921849585253258016917642892101415168 (-6193510254821924793/1617812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323195865257396644247502151012694441699517881249339391143202308557518798682730496946635809100562451386769082052237166174872881719003911677079870640862538152860814385895415202363430932830591706513382312596060101613159609675296603460695667087634688 (-9907607932492468743098553/2588500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 91 9 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3324669418306269098113355449604326957282077256744843589258263873799341496704208742638281246050163432271601967748426921067274413599024416872677269644562340370866693420945694056233989723660319562570750396985338239941535007027470249422161926683627650 (-4956000625747414564928733/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324397670671197588741641851137670117847564974130042775579246158240226826956987130744819787978082782702794192147516864682509795096111432174193943114145554086284365047947185119112777562291772615041273871556360775260985419312134186721711419470520450 (-4955595485471595933216087/1294250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 91 9 1 :=
  .split 0 true packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 91 9 1 :=
  .leaf (decodeClippedLeaf 16 3313968349112614961709339744486041003071090903197669947254614901560668442558680776279621020715606537497223316332608927978219350036689767017342192101379154310979352140094122589641339509929681125466791014818753708959186700968052399220645311033504004 (-9880097720461007848556217/2588500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 91 9 1 :=
  .split 1 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 91 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323582323578258414630529504191482027666966306387194770495639728251099912204132248081161346345890403918824140121953577646171966858259758764196654080485529128047248097191339668507910673270009551803184901310587426040781625226571035349909999646560384 (-4954380000871036693928733/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323192687531768631626718536901279051313116415623887314874324524399768494927793541439489003645551065971919947061517461881045209811372940458714510176574683534837182878472448864327574096155652598498453935037408474111684808760709208262982186565497089 (-9907598565844072710998553/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324677623089653266240062030158157574866784615417077498055902305785732264659267311783386602452094606852833748765941722007837939374562473538210935541016082792978543654701712905324591754910217379738931713502270209457770452694402045019733469313069186 (-4956012850859726993097483/1294250000000000000000000:ℚ) true))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 91 9 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3325041238251696118039465386857449367219386008991874851564799281300530658058441947984033067739460230288282585580520932960829543049614808694985493361781897455794485941845634699969900029616128030094594565097443528028116684195847494259445357755338880 (-4956554837997203572266087/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324399259534012105060063817055697193334831815786211735050983155470940842588431124141413276290285981066385951185223180908487671663023492989964074376935380124746468835886478332900569036862034633708334854452106348819905104087306463003501081644257408 (-9911195750309975831713413/2588500000000000000000000:ℚ) true))

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 91 9 1 :=
  .split 2 false packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 91 9 1 :=
  .leaf (decodeClippedLeaf 16 3313115833048598378038793605866883444084898093640785796449485972584561043887177275684641725431468599768018198370415677247602471119416462440392415137079676993750131729741740919643625490955356443702933743047676044561781620807709578952603557338935559 (-9877555744343354155781217/2588500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet2 : ClippedChartTree 91 9 1 :=
  .split 1 true packedTree7_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 91 9 1 :=
  .split 0 false packedTree4_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet1 : ClippedChartTree 91 9 1 :=
  .leaf (decodeClippedLeaf 16 3325125213558460146211532546646489363108620324059720459892533387523859925517814567662379766847026796216335219294770945950717766053746144791698499747464394801902056090423211964528298483517841132437337014853752163709153354671134839594939266579165448 (-24783400430038639383/6471250000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 91 9 1 :=
  .split 2 true packedTree10_packet2 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet1⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree12_packet1 from rfl]
  exact packedTree12OK_packet1

private theorem numeric310Signed330BoxG4S5Grouped4Support16 (p : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(501/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (501/160:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG4S5Grouped4Support16 (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6161053713/2588500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((589305113/517700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12477779994169/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)=(12477779994169/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14202802679391/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)+(((862511342611/5000000000000:ℚ):ℚ):ℝ)=(14202802679391/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (501/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12477779994169/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(501/160:ℚ)) ⟨12477779994169, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14202802679391/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(501/160:ℚ)) ⟨14202802679391, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG4S5Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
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

private def supportWords_packet3 : Array ℕ := #[868078712349708325367057105175397762491539915204508001861435882661514090502750731195426435742587216174727472470788820607683502537360100513251103212264131402797805157510146002735490687626151916411636980632232930458509978291272198687815319507114234260910441186045475986249678699826698396712299821473481319092396301882885160234093666256666899568926224819352921921604439380773978653378140262474084155855754157792797304,
  967004678678656934965064673159952456432820088266761965144168834940652216854464317752941220144742481173845134056749462772588035694470667984408764499573151340409910895390988673910010056439954460059520101148998789064741036573070960005436033623175036620248115941077949524663946719837405083805803161202262193622140822728251587093716700893312292715627315562188330356408058269327576138692204547501689361681927124713359819,
  918671220510069377907991204104373764035901962720490488567754047854192482568053186960973561099010757099386923478144638232186798828646901837441420210494370211568162119737711187547188770937585075966431870380864507098354729489915268480464199339489653751968940851067643742641187746155426614115568847003363718522420835590385970490687239656684636070995165284701109461559206523581486127373498730181306330722621467344391941,
  916418820234912398089574162977576824820584113086174347935071418872215243063898188053253878465086791783124568071412972904700231116501586324113350258540321035628373522045570619487574849665070677101346942407671328635501448611594447595093002063415895375432322284682851562832983006870485030568734349769747848344874725853852365163289175956193858746406473385042092972080838246033724157013851103671187797167020641497999184,
  397304853679693344443553186744121214136052104496317578611191021585669972622638568227390412727110428768231372934848275812593368158700419498910750106562825647247706073197483085256427964633664683142907379867317416747988468579901675598179716923112999796301111683351318942332384381367477045484724113170683519909151127147711697839079870065149494707936768486846793990333819594796706156780572132602679048525325693317631867,
  855790869309857256095612333258436106352063883645225727983331580822692356673216578455226264247734836640809170527040542237460393964727521972194636157003065533960776346381198606749147659288796386873084702199910792227487931313597720197531665713357777055777739541978562498900726147650783623461502118165118815166789324220119370464968977360932676192136275272849367103242634144251921347767582187189440358436220019884241568,
  104279949693660057610240655493254434820499344304645346842223597410425466499328]

private def model_packet3 : ClippedChartReplay 128 99 9 1 where
  core := ⟨⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N128 (by decide) (253/173:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178773/50000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969245146363/10000000000000:ℚ),(1408967/50000000:ℚ),(178601/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969245146363/10000000000000:ℚ),(178601/50000000:ℚ),(1408967/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(79387/5000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178773/50000000:ℚ),(79387/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993849030861/2000000000000:ℚ),(79311/5000000:ℚ),(1408967/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987710673361/2000000000000:ℚ),(2815239/100000000:ℚ),(2815239/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1993849030861/2000000000000:ℚ),(1408967/50000000:ℚ),(79311/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(79387/5000000:ℚ),(79387/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 99 9 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368237312968107684695457340343719714230666759242388106188120360405098681979451447881070579251762861552312602751171324386128963572000883539343345093170709780530650325409300481521121781382579558549235659567878330841158191687955855875231124862718208 (-6073240161335643073461897/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367535947246880607323859890008893479757813038392759920453951403903556096798471579621171107002374473945172251850135204034876296287593001873132806838915158186166627465324868877724039631714590265902155299373555945971828708905705216803215548906918144 (-1214395133203499454753627/313100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367699730351388411289847203450617410791523400110678500501763603836805271448155187056892074855650669660870055034016891457832819548534984074326133890600556666524533351829220239879061522624198749217616463605301732919510257772639668961313109142327552 (-1214454195475795713033627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367070931380981673686362379565322249136503755333232190651663412839183451970447217802879912284352724688800181951322147493216766598519067811040404663599443169156886173272051427049243514088812926985369236311318900382424672134539114979770859323576576 (-6071137139257608733724373/1565500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3368574594682527189099591644770706693469011750996088152435526069890271707034202741955065243331125991972594728095326054309313902484281671326166032209333922155734905974346116026852932620781831791800619192456321189781715901479054111000872272739680386 (-1518462107221964952970209/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368292766885012748936722435341372559837991666215724824380999475098343067939401767955361083191160376276511235386624819574076963248791767433421204728185256340708231557117326632967417278448320659978900861936155421565050586821114735840261040529428610 (-3036670137532177317168537/782750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354758885528502286840589721289449524991213907785081582887179756008986633478437480926738107705348861147226157520965216433356340717795473362158757497908311805382168717084505408781004985540622675097574527820810806136736676826914612139165571180494977 (-3024468725899808382129747/782750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367423424503325523422788594522568620671873588425380935301648973115756230072089455642123969984120382545697614125118283349324405001509902191939680064738113935459966244440971498267417140712418393908975602743168364144570896464977917808746334462742656 (-1214354544898779859443627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367100885352067026201871612390488080135319928923907936609495461465786355856130377397829654206095853164098441238280140237598544548915247893862636748367588612838369903083655784872569017228352972050480711428410450500068323890422941289080957118333056 (-6071191144757708781374373/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368574594682527345813822024870743994532244918612943665634631944807083093175868560749853816929519254109181865682196486237305088458452870679377628166301488648526691425785369471170604523307739556437984632010583705257559539013950301335819522891006080 (-6073848331840032891184293/1565500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3366866593204317525608301719803466802052505599246656341292279873365185732138482469886911147588395952927654310287316417405972248975755582488722347849176617359685207035169134036080026486010702844075144988820489359894596620409252225540561642098827392 (-6070768708354513569224373/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366616933367054942981493953065304194216793511215688793745556276249106524100215217373485699642598006708702299638869717786972875426867575047177105083607800725644891002417351131727466472562298397750590027922148232554830792863462315619652568424022144 (-3035159302455132853068537/782750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368293782715336524437722815148602657646366436153074244559725004459334683844785291192259065558263220238588591308436145834176414759926481368219737486954225244008948365593516908082462595887897194793460985336110524935554412504533404102188018119835778 (-3036671045549328986473497/782750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356026537584828130501302929851308439266885742475883118645686797743410310847934756102669395283516778755482816599936723796420465350848411199637074126647940738229338153142973355544055206190078736327915876122083449872204300894406803854987479252390151 (-6051223035241540411531689/1565500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3368328164664755637640200354054780062226342451565497063692010886196631586866034687373435949983928612021585582954002919302494340735996461274154453103355670535772723789384253166954318586664796700636480525834154865867177763170000773923467430686544136 (-3036702097067996707929747/782750000000000000000000:ℚ) true))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (101/32:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤99) (j : Fin n) :
    Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough99 : ∀ j : Fin 35,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet3 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet3 offset
    rwa [atIndex] at valid
  by_cases h99 : j.val<99
  · let offset : Fin 35 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough99 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet3 : ClippedChartTree 99 9 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368237312968107684695457340343719714230666759242388106188120360405098681979451447881070579251762861552312602751171324386128963572000883539343345093170709780530650325409300481521121781382579558549235659567878330841158191687955855875231124862718208 (-6073240161335643073461897/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367535947246880607323859890008893479757813038392759920453951403903556096798471579621171107002374473945172251850135204034876296287593001873132806838915158186166627465324868877724039631714590265902155299373555945971828708905705216803215548906918144 (-1214395133203499454753627/313100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367699730351388411289847203450617410791523400110678500501763603836805271448155187056892074855650669660870055034016891457832819548534984074326133890600556666524533351829220239879061522624198749217616463605301732919510257772639668961313109142327552 (-1214454195475795713033627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367070931380981673686362379565322249136503755333232190651663412839183451970447217802879912284352724688800181951322147493216766598519067811040404663599443169156886173272051427049243514088812926985369236311318900382424672134539114979770859323576576 (-6071137139257608733724373/1565500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet3 : packedTree0_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet3 : ClippedChartTree 99 9 1 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3368574594682527189099591644770706693469011750996088152435526069890271707034202741955065243331125991972594728095326054309313902484281671326166032209333922155734905974346116026852932620781831791800619192456321189781715901479054111000872272739680386 (-1518462107221964952970209/391375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368292766885012748936722435341372559837991666215724824380999475098343067939401767955361083191160376276511235386624819574076963248791767433421204728185256340708231557117326632967417278448320659978900861936155421565050586821114735840261040529428610 (-3036670137532177317168537/782750000000000000000000:ℚ) true))

private theorem packedTree1OK_packet3 : packedTree1_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet3 : ClippedChartTree 99 9 1 :=
  .split 0 true packedTree0_packet3 packedTree1_packet3

private theorem packedTree2OK_packet3 : packedTree2_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet3,packedTree1OK_packet3⟩

private def packedTree3_packet3 : ClippedChartTree 99 9 1 :=
  .leaf (decodeClippedLeaf 16 3354758885528502286840589721289449524991213907785081582887179756008986633478437480926738107705348861147226157520965216433356340717795473362158757497908311805382168717084505408781004985540622675097574527820810806136736676826914612139165571180494977 (-3024468725899808382129747/782750000000000000000000:ℚ) true)

private theorem packedTree3OK_packet3 : packedTree3_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet3 : ClippedChartTree 99 9 1 :=
  .split 1 true packedTree2_packet3 packedTree3_packet3

private theorem packedTree4OK_packet3 : packedTree4_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet3,packedTree3OK_packet3⟩

private def packedTree5_packet3 : ClippedChartTree 99 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367423424503325523422788594522568620671873588425380935301648973115756230072089455642123969984120382545697614125118283349324405001509902191939680064738113935459966244440971498267417140712418393908975602743168364144570896464977917808746334462742656 (-1214354544898779859443627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367100885352067026201871612390488080135319928923907936609495461465786355856130377397829654206095853164098441238280140237598544548915247893862636748367588612838369903083655784872569017228352972050480711428410450500068323890422941289080957118333056 (-6071191144757708781374373/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368574594682527345813822024870743994532244918612943665634631944807083093175868560749853816929519254109181865682196486237305088458452870679377628166301488648526691425785369471170604523307739556437984632010583705257559539013950301335819522891006080 (-6073848331840032891184293/1565500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet3 : packedTree5_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet3 : ClippedChartTree 99 9 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3366866593204317525608301719803466802052505599246656341292279873365185732138482469886911147588395952927654310287316417405972248975755582488722347849176617359685207035169134036080026486010702844075144988820489359894596620409252225540561642098827392 (-6070768708354513569224373/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366616933367054942981493953065304194216793511215688793745556276249106524100215217373485699642598006708702299638869717786972875426867575047177105083607800725644891002417351131727466472562298397750590027922148232554830792863462315619652568424022144 (-3035159302455132853068537/782750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368293782715336524437722815148602657646366436153074244559725004459334683844785291192259065558263220238588591308436145834176414759926481368219737486954225244008948365593516908082462595887897194793460985336110524935554412504533404102188018119835778 (-3036671045549328986473497/782750000000000000000000:ℚ) true))

private theorem packedTree6OK_packet3 : packedTree6_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet3 : ClippedChartTree 99 9 1 :=
  .split 2 false packedTree5_packet3 packedTree6_packet3

private theorem packedTree7OK_packet3 : packedTree7_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet3,packedTree6OK_packet3⟩

private def packedTree8_packet3 : ClippedChartTree 99 9 1 :=
  .leaf (decodeClippedLeaf 16 3356026537584828130501302929851308439266885742475883118645686797743410310847934756102669395283516778755482816599936723796420465350848411199637074126647940738229338153142973355544055206190078736327915876122083449872204300894406803854987479252390151 (-6051223035241540411531689/1565500000000000000000000:ℚ) true)

private theorem packedTree8OK_packet3 : packedTree8_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet3 : ClippedChartTree 99 9 1 :=
  .split 1 true packedTree7_packet3 packedTree8_packet3

private theorem packedTree9OK_packet3 : packedTree9_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet3,packedTree8OK_packet3⟩

private def packedTree10_packet3 : ClippedChartTree 99 9 1 :=
  .split 0 false packedTree4_packet3 packedTree9_packet3

private theorem packedTree10OK_packet3 : packedTree10_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet3,packedTree9OK_packet3⟩

private def packedTree11_packet2 : ClippedChartTree 99 9 1 :=
  .leaf (decodeClippedLeaf 16 3368328164664755637640200354054780062226342451565497063692010886196631586866034687373435949983928612021585582954002919302494340735996461274154453103355670535772723789384253166954318586664796700636480525834154865867177763170000773923467430686544136 (-3036702097067996707929747/782750000000000000000000:ℚ) true)

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 99 9 1 :=
  .split 2 true packedTree10_packet3 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet3,packedTree11OK_packet2⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree12_packet2 from rfl]
  exact packedTree12OK_packet2

private theorem numeric310Signed330BoxG4S9Grouped4Support16 (p : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101/32 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (101/32:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N128,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed330BoxG4S9Grouped4Support16 (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3690505539/1565500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(778495053709/625000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)=(778495053709/625000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14163387268877/10000000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)+(((1707466409533/10000000000000:ℚ):ℚ):ℝ)=(14163387268877/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101/32 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(778495053709/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(101/32:ℚ)) ⟨778495053709, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14163387268877/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101/32:ℚ)) ⟨14163387268877, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG4S9Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1740731983/1540700000:ℚ):ℝ) ((18513794583/7703500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((589305113/517700000:ℚ):ℝ) ((6161053713/2588500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((359019739/313100000:ℚ):ℝ) ((3690505539/1565500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG4S0Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG4S1Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG4S5Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG4S9Grouped4Support16⟩

#print axioms solution
