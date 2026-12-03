-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag0MinS3_Box330Diag0MinS7_Box330Diag0MinS8_Box330Diag0MinS13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T19:02:13.350679+00:00
-- url     : https://prove2.me/submissions/7534bb3b-bb40-4cb9-b2b9-a069422c5ca4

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

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩

private theorem supportGridValid310SharedP25D8N128 : supportGrid310SharedP25D8N128.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def model_packet1 : ClippedChartReplay 128 32 8 1 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) 1473633579225459799314414990312975717681243426149204391726423412810515842741024220920093842799655439407636664725070123703232113087063088179704290790444446968670337704653617830185855871537856065380738314225232564637934399908140441780689553113446432795847776997092976825650662302464670054935018114260819601524293214196307623245858169911556111835108165188265719340057110429433867743354659835256015191018880154079724420375601345731109473137179865822585825465905664698550274097327738451294560824010909196350475175723807526941142218504887946292607778629479728342877483018629326193366556544002374040607214077560167672728890148533397551642791258043319853958816022427053998246946412718071021434178983571829844892090355982206526604477480796787682147728190244865697051867157722857659293954268989320625784059489395549659921326131455772944784 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002123/5000000000000:ℚ),(48897/12500000:ℚ),(48897/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003293/5000000000000:ℚ),(1692231/100000000:ℚ),(48897/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4983736815793/5000000000000:ℚ),(97693/25000000:ℚ),(1496643/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4983736815793/5000000000000:ℚ),(1690491/100000000:ℚ),(1496643/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003293/5000000000000:ℚ),(48897/12500000:ℚ),(1692231/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983736815793/5000000000000:ℚ),(1496643/50000000:ℚ),(97693/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003293/5000000000000:ℚ),(1692231/100000000:ℚ),(1692231/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4983736815793/5000000000000:ℚ),(1496643/50000000:ℚ),(1690491/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 32 8 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3302750039955647411728382459862826186240040306188754698395653958538901335845070084418983825174618477101425707357726830248180112653226335433397476378022260035934227241710475732416408867551914562768139263484799983422881250574733648050168800900669696 (-1471101548658826280853327/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3297019715052391575882029012198355044506923356199183834804173538973068260640732671311652588685555676991668361910044705883506044172387926626248376665195022297072361537464130506815665743440714421075829324995689542224982105927077184278442116604879104 (-734274597461928473770149/193362500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285408279560129849551520837740445454658136328170041954052448318888119023280359674052385503741290347298332517536222713591959061706040232022641575076133048212043650158229048923726196806998654386552603660023121057756251974165853254559380615233757440 (-1463377258914202663984053/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301398204217106418526448915770938178531321270426558029140851354463136360857551640850966493395691352349033679630335610785760419677386967462811244951061203101276138952121995749650120533050341554271870909472107221754829616267730593420640040060162176 (-735249736946709195077649/193362500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301733402177015978507232578920783752058892010277580619343739507039548515006921983436478211406765121080612534497323166901267181001805755167577490990634853404410014772095379241096656450711144658933542033881638707505786735318973119500932737115480321 (-735324372343816262777649/193362500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3300886512250177687320113944987576169956747496239837932295225784152684847462640440970050453838256246056574629404573574293485203323171572247763188691479177971476011007905816836184317686094883626433331098853488342361076240310975587152984519111082114 (-735135772111593018043899/193362500000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (499/160:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG0S3 (p : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(499/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (499/160:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG0S3 (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18498477861/7734500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1754323661/1546900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(6244427795853/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)=(6244427795853/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(2844557825381/2000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)+(((1733933535199/10000000000000:ℚ):ℚ):ℝ)=(2844557825381/2000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (499/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6244427795853/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(499/160:ℚ)) ⟨6244427795853, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2844557825381/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(499/160:ℚ)) ⟨2844557825381, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S3 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def model_packet2 : ClippedChartReplay 128 30 8 1 where
  core := ⟨⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) 247661574771183903545138413841959925445976783400470076265636887812094747005246144878645774348195552332619429492369835853613413049015471518230703850679208024440473447275484164268853726325718037508591522076754333981822989594127326392674907674312685957952309050312507014260917397615833927903095359062375303581364188244798757872930162669245743227713514079961948744068306855930121110201133010807143036298316819679341881923546481693842073631343650706320660669996827804529221827036215538515536738403469104123680484625049262236935320547200923218348807627787809275349830038079682519301546870624325811593256248312502724344090558181808401311122354092985034833314672500514161662978782486685566146161351451368715982018499317316616727353828667462427577225147699400724519872232585176984741764 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11513/3125000:ℚ),(11513/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1621809/100000000:ℚ),(11513/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(368053/100000000:ℚ),(1437601/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(1620219/100000000:ℚ),(1437601/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11513/3125000:ℚ),(1621809/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(1437601/50000000:ℚ),(368053/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1621809/100000000:ℚ),(1621809/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1246083146867/1250000000000:ℚ),(1437601/50000000:ℚ),(1620219/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 30 8 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3346498804508977866138190362840562337062442568628726362352235626286255063131179943167323289448036237741308383454660225045475148993754145956608150454387545812830702222015920394278462716091722279466316159481017897392282625571031935658980936579293440 (-7512682969761279677613543/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336333182083670648862954383534722207701512639371363955485516087514431581164316951672804294857011614808681071785785518469748750497137759251110321067689790214866382759786550666060527790170259584224022968790138592277737394423491953579866534634594560 (-14979723813492196177848957/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323263014246490147107216108669688900475702643514861704285382034009225503104566713176761190423806664642786655787773869865972967523297814891351299699782077044657036415612945456440137704449402186347437211799430482247660906362672676729386708551606528 (-2984208079313427308003559/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344831358102924477875713550994837645676350599719227100530095648815583747879561446918255295019410681225075105952824215022663084276963552068192929001005816384660575413671350524177667288402533219573128222844160545416833220245734853309184613427957888 (-1877234930745743182957281/487281250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3343711652616828634925474667140384729909738640826188009086812629670193301359082678845810781122603520044851544913947111125739084456775696204889214242526118286552512952758074174536633936702787334262311331580406492158609665893920502869698008643805441 (-15012852004527216115826043/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344693882399109150642681217282927705150072499180891281467844333414724062157789116178366036694581474027815550526562320787015162947015956989387078751599901432341745612037078829694371527933108245645347395480549598142185822876586474991093235096830082 (-7508631311973081137080167/1949125000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (503/160:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG0S7 (p : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(503/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (503/160:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG0S7 (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18467844417/7796500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12466802178389/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)=(12466802178389/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14183002921579/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)+(((171620074319/1000000000000:ℚ):ℚ):ℝ)=(14183002921579/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (503/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12466802178389/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(503/160:ℚ)) ⟨12466802178389, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14183002921579/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(503/160:ℚ)) ⟨14183002921579, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S7 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP253D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229327559133, 10229327559136), (10460292484219, 10460292484222), (10692881390989, 10692881390992),
  (10927081203429, 10927081203432), (11162879142236, 11162879142239), (11400262713863, 11400262713866), (11639219700130, 11639219700133),
  (11879738148344, 11879738148347), (12121806361913, 12121806361916), (12365412891412, 12365412891415), (12610546526083, 12610546526086),
  (12857196285730, 12857196285733), (13105351412999, 13105351413002), (13355001366009, 13355001366012), (13606135811323, 13606135811326),
  (13858744617229, 13858744617232), (14112817847325, 14112817847328), (14368345754380, 14368345754383), (14625318774463, 14625318774466),
  (14883727521323, 14883727521326), (15143562781007, 15143562781010), (15404815506700, 15404815506703), (15667476813782, 15667476813785),
  (15931537975079, 15931537975082), (16196990416318, 16196990416321), (16463825711748, 16463825711751), (16732035579948, 16732035579951),
  (17001611879787, 17001611879790), (17272546606545, 17272546606548), (17544831888184, 17544831888187), (17818459981754, 17818459981757),
  (18093423269939, 18093423269942), (18369714257726, 18369714257729), (18647325569196, 18647325569199), (18926249944437, 18926249944440),
  (19206480236560, 19206480236563), (19488009408825, 19488009408828), (19770830531867, 19770830531870), (20054936781019, 20054936781022),
  (20340321433725, 20340321433728), (20626977867046, 20626977867049), (20914899555243, 20914899555246), (21204080067448, 21204080067451),
  (21494513065407, 21494513065410), (21786192301301, 21786192301304), (22079111615633, 22079111615636), (22373264935192, 22373264935195),
  (22668646271068, 22668646271071), (22965249716745, 22965249716748), (23263069446244, 23263069446247), (23562099712324, 23562099712327),
  (23862334844747, 23862334844750), (24163769248585, 24163769248588), (24466397402584, 24466397402587), (24770213857581, 24770213857584),
  (25075213234955, 25075213234958), (25381390225142, 25381390225145), (25688739586176, 25688739586179), (25997256142286, 25997256142289),
  (26306934782524, 26306934782527), (26617770459437, 26617770459440), (26929758187777, 26929758187780), (27242893043243, 27242893043246),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP253D80N64[i.val]!⟩

private theorem supportGridValid310SharedP253D80N64 : supportGrid310SharedP253D80N64.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def supportWords : Array ℕ := #[882650110856095715831125907132855378653472787367156233936161947934086640629860562929338693039438357834729076251593301625702406163299864627366324663821701332993115428882612595100514024058942551625494655511423662871936688326879261670070833884311819740267808053205356767119753690620056648053392411686133911624067491491696203175334226975497540712709696672490370833847938717778924724495280245446232898033839388836637053,
  359625850690108911479629420976003360358006717574703267725879744567172638743807057963284731342332836740319318707927805644304119639883338159591592417737028349696082224044334837337820561351444669869465962992948963656297681179421424603651658192142557536642277361009074979155882772995676209542354433822767797976766097171371971392989968969351812514428442966406486416770178830421388430921276106136179216539528288346098607,
  360308926079399711137955769390145215811827384730257257426046303878231759664166828329424012790658442766834908536401537731075951562378854010224844322310584805070288343262296165159485915126889730144088124961412184209735688404000162000245027327257380112288601702888522951423431168579898134393200855010883329125276361057151871655564940597893675205737368108766323679594803117978096539670838772842414913303115035067617121,
  358081014848386619996004414549269818177032245235352713298965604035506715941622813712949099034274890427796382738473079597767592003341739065168929240369407574294100955892494065613452499640015555812465081037098963570123274663123451439294318910181134460852920995915356142301165523347607529919792085191835612812662953172659897385807927233681266013630416340690982450656124382761406754934312058756294407731823466850843806,
  942980554417708106155578655738768688948287977012946291027079897423723141188186977951356680364740350482168350007797061670994667437064944134750242126597778780080030359612443305513462637015582984344972537124509006284136682906532090342057664471146860155787761108695739285046373205108269328715984053256887814501435377566978987377690706746378661445341990997380292115203020165480079219450288603547900024800411100478434944,
  362998712828728164370338878008863376253606972734244366353468716719959096861860173689341169779490943960524421811419382178604298306683182530195280034770149338347052563496915727513564984161905401230860069388837399306748116338775841013079448579072411573511266309820049944516406064501250563326301308340145533060058899538692838744663004250936007462875369709570305201536972802944811699407932725485601615383509029666952608,
  898650695042694524185145123889562316897669526690458892721271857267538539709001846922444664503029110731891228285537533582350162048081439482355687564155759901143942058494599702941553728814801956603666718205380124935365498278954284784229224512254157158023801849360318355162031374684333410746255050834221494064088559070564609203085726073770396977846380726599563717442961119521159871333996663582968798794271685121510550,
  883233958369430308304368696867405832361965120330407355342520821702953121602579558624722489855304100368711738980647144237295170873717211766637542047032121922557082668960045112510764670186312701876465980809809513464714241418859974794525970870465331354954857404194961684528390197760889777755858796689206392300092193159536438582273716812658836426059670360132060223092115036716750479821272130790260280306612235811069992,
  361707601913553259053435118486276405837657382751466087352234829768640597136155781959532767270732224807249050680889017001343133577100615748834587092676375840960869852663372653307614502418214326434570242244890833572082711844093918873532543463885349287182896845683180526348375465545253017059711595556769091767279545963411604836843158477620656743729856536408853166506959323577621515262256861215400006057837258100019536,
  366664306623167356479130231461796744705623508421711461075857348158681104803766751596698213160626318825665930604562333941848370646825992513591693379696863827211487261313437481613374340874700997786711873706644933034313915530578476162011957852773213811027903502128675138722487767646495472984510668846927500696672264448539800939391963065432846718571355661644736615280280450801487596353191952681277525775235790926791047,
  362311441249847356413326373957911856886069284539199686750235297775946243683032369470791950967896661697307777299243241918789571068396191166921837019111379250291313808081616033762259996417649987834339812015518750156777439318409055079442700175582212479084453111535225166016353354629351101337695593447210203966108283867720894037477962528003017961605861626454214869747389386976240666913119809209012392099445217294830904,
  380439738149563619019963418173273974940973103454894229321145319317538488942411563034720030055134131700637237709033488716613555231605257926826079097292560751949369471780170564282834636011758667599042040551075879354912042224606424001400957968988871396174273150962707256502990139726658634781915007455010160310032052022920781396963235487623548852313096163933617285102243436047558738326198254853105560634697876094365885,
  942289313953525023600347683642063604144665740712463708872240748874259649475093102142093672248934108540262447376145316986316068753002488792471848628451677065657373651921789278877557427804642839455641924348496700311395199845992485425890487574398932271887991361014670908090101279080261516609642396281949894817776086529903022524062129083093708911649679990199539333596921115833371097586436177674335520811064381599293258,
  971285262784822696384653404398901673797425766774927845811797658557099979359147758905621450871940153533633712175813444575909123572587751447937060716923586245168435180505776759496288761138453770033586752777803048573806117258426361809017242662274844364332549416141942382874445084877195017191019728302652533524102219029621691347476650544320472614574822209188172179703277844358738801443522188521912633163793409714643352,
  10710399306029341424810286530140897132272070175240747375884784842807333531033658444774131487408858832895447427354692088275217324873230753415494973984078473373298392030603398933502013724040466837619427259912553080189432296070344920610362170980259198350244569280647812917634738917092286114662774579969834943419906]

private def model_packet3 : ClippedChartReplay 64 236 46 1 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N64 (by decide) (253/173:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001437/10000000000000:ℚ),(8181/10000000:ℚ),(8181/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001437/10000000000000:ℚ),(9217/50000000:ℚ),(8181/10000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(624975243511/625000000000:ℚ),(145187/100000000:ℚ),(9217/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9217/50000000:ℚ),(9217/50000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999207804137/10000000000000:ℚ),(29037/20000000:ℚ),(29037/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(999960389753/1000000000000:ℚ),(81809/100000000:ℚ),(145187/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499121471043/2500000000000:ℚ),(81801/100000000:ℚ),(644069/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(8181/10000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471043/2500000000000:ℚ),(644069/100000000:ℚ),(81801/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996485882687/10000000000000:ℚ),(3629/1000000:ℚ),(644069/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(8181/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996485882687/10000000000000:ℚ),(644069/100000000:ℚ),(72/390625:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(999608987253/1000000000000:ℚ),(644061/100000000:ℚ),(145171/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997470641719/10000000000000:ℚ),(211569/50000000:ℚ),(145171/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(2499406583127/2500000000000:ℚ),(211569/50000000:ℚ),(1907/2000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(624857427917/625000000000:ℚ),(66721/20000000:ℚ),(194991/100000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(3999841558679/4000000000000:ℚ),(145187/100000000:ℚ),(4153/100000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(3/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9999519210387/10000000000000:ℚ),(149/156250:ℚ),(149/156250:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(3/64:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(3999903841179/4000000000000:ℚ),(95361/100000000:ℚ),(4153/100000000:ℚ)⟩⟩,⟨⟨(3/64:ℚ),(1/16:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(999905211003/1000000000000:ℚ),(19501/10000000:ℚ),(95357/100000000:ℚ)⟩⟩,⟨⟨(3/64:ℚ),(1/16:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9999292488937/10000000000000:ℚ),(48753/25000000:ℚ),(4153/100000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(9999559274763/10000000000000:ℚ),(72593/50000000:ℚ),(16357/50000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(4999681753631/5000000000000:ℚ),(29037/20000000:ℚ),(149/156250:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(19992640415583/20000000000000:ℚ),(128161/25000000:ℚ),(194969/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(624822459167/625000000000:ℚ),(677/160000:ℚ),(194991/100000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(4999448206879/5000000000000:ℚ),(7259/5000000:ℚ),(19501/10000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2498332119389/2500000000000:ℚ),(864983/100000000:ℚ),(145129/100000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999960389753/1000000000000:ℚ),(145187/100000000:ℚ),(81809/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4997176613961/5000000000000:ℚ),(321999/50000000:ℚ),(423097/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2498933464793/2500000000000:ℚ),(423097/100000000:ℚ),(423097/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(2499213196043/2500000000000:ℚ),(333583/100000000:ℚ),(333583/100000000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(19990908718149/20000000000000:ℚ),(512611/100000000:ℚ),(166773/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(1249536665209/1250000000000:ℚ),(423097/100000000:ℚ),(333583/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(19989789933701/20000000000000:ℚ),(423049/100000000:ℚ),(512611/100000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(624474544691/625000000000:ℚ),(864899/100000000:ℚ),(422977/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(1248776559729/1250000000000:ℚ),(128763/20000000:ℚ),(864899/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156140196823/156250000000:ℚ),(321999/50000000:ℚ),(321999/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996485882687/10000000000000:ℚ),(644069/100000000:ℚ),(3629/1000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(181293/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(1604681/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(181293/50000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1603127/100000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(1604681/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1604681/100000000:ℚ),(1604681/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(1603127/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(20442457/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(20442457/10000000000000:ℚ)⟩],![⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(65082621/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(20442457/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(20442457/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(3253033949/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(361068447/625000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩],![⟨(3253033949/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(3253033949/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(3253033949/10000000000000:ℚ)⟩],![⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(3253033949/10000000000000:ℚ),(3253033949/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(361068447/625000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(361068447/625000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 236 46 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357409811969542565664196202044441128124145059867273592137047573912345546456540564808343385682663559744780284462670809449116096337085493516821060262521625378688799229494350043232251380559588208058774359459835813645724024659056979127523859054616705 (-104891141926388885865597/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357853964243407848250781685528840373735068475536706600715145645143772395702684361088976499269128752511908531134376715360428313229233267045312641727101123767289545583239982475895662958037798030220110629366197996508251147695599867286603332192129153 (-26226253926760328103387/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357585055723856519796161703373797349336119369345412545239053212945564586684613129890378995019882573081531570731179877582432788010364039814137494656517274175086094619512929801344790786799952074963046641059667076149615225468403252185476972698484992 (-104896615708589802506901/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357901942691006497542486448831258198676137801028383052558313699410585000182765031482622369124577854378574584214945146689279089173484265692469151543621731726674893451025955022432202652717557897396168436971280636860912485442286048609491983598882945 (-419626061461643507211/108500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353508033742915936973484796076605228727776971675402205007963447012661257220131058180367295576187333327155630521327926027926090803978956453746685785572747474806219967132560544086794910997830051335549954416678212473095848991340124200569499370446977 (-52384620108394916275851/13562500000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357302342330675159596686290319631275503813277019094645850157320220904611692251347087562845464598793200788295712873452789828193498791908245329631984668665253758009065849075979744470690974908860575978685962080854073624221167536589072051620369207425 (-104887782912028445067699/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357852896319220896182089330938546278258838345795561457067894358108560827394622624994206847486356529678488825098629534968850583572321660134469797319970502160196639769787678565190965055960690225095335688560514579980400992567439148515702858084458625 (-104904983896237488332301/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357534029785286798943926550836293559297039198421990386404311779485153543171167712933410980322474838401177252365187747730491905349251817260597832938638284955738597572457466426720025967718848163081154778310515919205101069197959718334451920601436290 (-104895019284388326757773/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357897618900398400141112222345872292485587454430328302137971844311255527520167714122379324725118241766403104211156901174624290290301643372540751888420729757811128677930459056015752440194634898224240006677828193103119460262055279104645010103632001 (-20981275930061324437881/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353508007695984558536548254371596736793429949803781190207582829373809600846019817974143994870467483533496833454511261502694981822765119197220758822547391150766315738186434484556328297029042835490100442496435993367105308489963750769343880113475713 (-104769240727121159268711/27125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3357888736896798204522912309975268960053595317837446261222312185850021846106033940513378305504605583306666189733087023984288976499560422343514786699020124489737603387925499964473307962537640549526965768888770927020631134760656739452393953966526593 (-20981220709919456894571/5425000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357715420615406173053869901418425885074699588650973974480368895800789694849495947766604232409539894529868938570860780541333478688622358309860004887553778773482908958418070839301588590871239106744730099663836839394448420965570409904016225769943171 (-13112585991101044088307/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357715394568474844317508516775786641013707047853939999071218031028706679681958798387637728343461765362090230329525849740407328563244148409691591809054314865955451807706792537611610331069398197220942202388082416712723431016476606847963198827995265 (-26225172089362317292239/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357060027728062003572740642627919363951593029920293820042228666211507075794297473538196049018965501002658690695199053045860674108590474744508061722669268173482203115739093644186829148637982976231620853790436322904718473164154712895719466308636801 (-10488021243410346555951/2712500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3348968131744448514245075238211366440056638421260176193159684156301219879059259703921571844643595752258070638176522914060503387542455736388949168904299149674142281928458387491425549996220172153675758778965652058922890958102895055958316751157665921 (-52313703257466512139027/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357898452402201825366000301913468212026434511384333854424964300831655729534490019438498895078002326180260998175961613156487224543784561976889969774343721048945255835016486066886949073804457848736172544803532536881667896368448086235863241537142913 (-104906405648455284019659/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357553356608369109804886305434152445797366883962143235313606538163979301297243090307324087667083793507492638353918354803590539566857412753159604277930662341888928263063825975811978090116236165246624356020850993145188424949025400000477680596193411 (-26223905623051277280213/6781250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357716644821180459117347790571300921877065910091594004900631229372301884298468206091659210179011185432256562230185805670421331810430568574234309708059298766409338751691480828030193477439545372216441173913618065937676458883652609310352844586828045 (-52450363064712008244801/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357874723647716014127513582370606680634799564971253545249663112892467892484362715659635206663691490352449565578586199657222085135121321435310850913204204590802779359468845486988790273881659481529054350017939997611625165693515439631049510191710478 (-8392453168467501321/2170000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357534498630051252058664975083644868262907009435747110387876560272044753208908232041690278094378956414855495568508281356227491111430965151821357477837455582217428296498971507408497446354738691023660738779242828870307909889252731825640995713958016 (-13111879480217577556359/3390625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357818826932978032425275997807649471257109618110541262895160880187942769969839768260447659451255490192564643521303434979420545296069183343269828421145325146787909714066117216410581811171638863116420779546735924156568120408635955310666620032962691 (-26225979385169610434637/6781250000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357898921246966592204792546140440636350720984119604564831150476535183886081760271074733324108300110643333624408731848776590507212091523006837634756450095900206153069148629741155978591194112072694438001024206247537197308015808326209262620080685328 (-209812841108350817184747/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357884777763228128839891675032233048693846780163391034226381536103611246114928364310497479189511380791307731858074522648857113775207453709531114555964522536209629943765810009032248802304705013968618387575301855268158166052890881156010269596795152 (-41962391350730692836867/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357899598467182996581371655528863992360576302253809530358233141853135937151053712063000354100114736835573072295953394927135791810744197504648566721646624517846635458217267840746837203642176092793936987088689222841288663032836306616340387337683216 (-104906439594113937785553/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3355918703288921463120253604718657732639650718387295253297964653512317504356789928716816041171865274322786806696365939752567724934238958460378840907743457188284408034696988818425188561619294192343492940391581203538572120740926956930718724302127376 (-104844553628028192911781/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357828672673039632459031129996875206234423114569784827911298918821180887299212234220425712966388678422136335035794435885460246706688804543226421982656544215876288144598169857066801290272304270970597016531941225900772854869264339202445492548755584 (-3278257061446714008561/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357888997366111447250083203856494248402276017195743858824332055242148736378527253903939590004058007708272026540254529861630461158041172652868561240466990250162879407947735240739018041097110690512387782775474809816129055529836445649374171787247897 (-52453054420950107499219/13562500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3353589143887227768446291068063219217845751429125555700639206609117986480725020077709442326149162117984100887496376124298858939587117164114793077833147986996154220342420316131170165440213054770838085253183909309565596710976666802464584023960535310 (-52385888302865940449061/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357522751463999652560000646167619400388883160614860665485008859764671194527638347226205926720580630229045255777345489896559592214160836304943267591543554720233803826873157256878569597331904653924499062098747791335567710485810225037633061970161792 (-104894667428973870438279/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357861049008742730179921700697742322846021686215772818607115509678310144366879823110524686763867415915862827622536078656301562292693467042289486185950163039795208185985522920340313727067114650230572019433837805787719934527279222715751419720581384 (-13113154562826770944557/3390625000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357667051463836118496274357264274390862703484954912904953272216276024256393199990378293387735141275859670442185398119210128312399350748069854861532225291035214971322013618880358325396731316215187840226705299379611619239639047432150119663153557634 (-52449587884368701469801/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357864721626066762520480942847703332960969317505109937827384994224890727681588781806556516825008142733854536713377479255860063715925191747615071682911592610647194160216277776054453775562752656228939398811940589267804533442942178880997944527671426 (-6556584530504695918281/1695312500000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357534238160737465330275357289044710295481016258927223081872054255948601261322574256272758498964968777817186328245095732795929052890211694242425341871191644446964314707078745832443232943208487045234480240511646627277175149935076456254670365102208 (-104895026887013896188357/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357886158250591285646684479408510953634007378576674053230799768844097774019234413064795200392837389810124554514952831015414486552874158865876162679262949556311956882144387687997825206394597768178493931530529800083097796890752368719826616445182082 (-209812041754079057259747/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357884986138679624834040153800112838582572961878979864838394559517969625088807164431985455542246106725292494675366943159634900778455737091784036381247296170599125098975448336805016392077395493524766973792046869807142429014814081692879887704342815 (-33569915612025237/8680000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357895430958162202071704443503000501769444060113970223688345257735706021955876236110381206683572938499808244776446532981963626273584012432747136123866010849165604869094901943325890928604833420869614105211015222208714846294251883549221796483022978 (-104906311908557064556611/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357826015886038583824161479964312316451572893851583678421416117132878500061963880849792769526287748494546831747534184962864224706282135240999877794842368238865618990205410367354540552431474239536302493870530907830870951306559179038324388288077952 (-10490414382669523830573/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355910550599399886178414494481177494834010146016543884920669055425137664225615059460861039507225992661525626315066981476586690192466425190491564338720567783546498791120249075225439930823800880712739402371356893466639970075339170474631193953665154 (-104844298805469757099281/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357667832871777553385860168982704727908314702915460301541216301720950218066315178301598405327150127311249481416053843870049576028900268772844569388127482896796646663418210298056648412793640856574338491105228127783397886559541507823000490303565954 (-209798399898895807247469/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357882329351678643326917693345444314282897330767979346842924283320113784845377301575091694520482165562655693536249336184644488941052484647001824434740463725990199923530596104347341637764779039598928718635862006537761852788453860760167691054194818 (-52452950450651304069531/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3353599119861945802656174922553664613122846081745465851934749757280784004222161333064480074351224478074274031734055226946893565918971768019098593023483705566506059968242343548198288318813674716234222455894442412953725684124598936857529064274346270 (-104772088406109617576547/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357508503792535380519873106275649019562807006710643393916561608559325332625503564037298145022759466915005622710843925725722394079456243402258367817765121661852164134802367442954776960579222706950294326488127945002242261063715353325522497233469568 (-52447110722521929090489/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356541250995797363600125799539855985010310696927218751893767857773345114747896237359322585049896329713971286445487167829400886951711900658117392890828226563712217449314667586991802666787466827470471065943835040450917686075351286476320013462548610 (-13108000315302665920233/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357802182943827360838312678205159083085931986936432840824154471115232112854568933556656454805736789603143212277880947652124229860884194409895022050069006415073933352632756181597537624323280572164984146345864134153857246257592597105988352549224578 (-26225849071345538262603/6781250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357899233810143710629721153264865892708363888057677409569666184185157418886514858348352648705243341076350596775180149009324084718975574564887493429750076638718697126040260000118717059381045000182995991382423815324147522228959389533862745807544451 (-10490643040558001809701/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357769311716427699325064254936598824003491393913538878848824098928073299117408608275823778489201769012352849546889471152938071503843316496190232305982744565329037103834784383337870923057336430871332056984583690991699005458111546071979740430156069 (-104902371876720496832301/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356833914316765512045334688388459075244052511066731161192528512540265719671460627635848313246662865272891645843335094235251858058677972279021032766553291440695584927178796932454467007820495632079013961943750890616637316822020776608084501048148261 (-26218286926329268642239/6781250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3349203543910246610258174263925720978534013181718443993497748003704232236097710452126033558707111400039745658294873228809995444202275152695729235795532944775249489345510316749822838875113724579078273670494009335208504004631952974775820528178774310 (-204364767755885153013/52978515625000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357653923810421146954449223617228378575457266699823698706499488383484945832341336628340677138300957344944546922165542409246744506425124191666132213653525479181064151662071578778970028447979368719790101082180535583548303313945022974322185801064579 (-10489876513681616121549/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357695312384382080454993025466017409849607225624646617816094147260809756161888924794241361346270283774627550076791289836432488510985412572213241667389936768446169323797581356231130387987088412141195720099004144690974773202561675076554050542846245 (-104900058891107191148061/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346791285501426947222561407620197413660255936095739170766797136920268447668756186582665825745266364664752019263779641109213164893831877009795072417350064563197663133746110656789115083661530749780106464450206831875733918996190383485103451779973414 (-104559398434204030765653/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3353125482461760137647396419345041130775738581140914579137928603236449402475518196571964377952948852376496156578729796071653824095233864888967370430559617234607336301398863447231796147893601957095494708461177558433337985922124444504884917215510795 (-104757290072338897952583/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3348998528513366680206775020209828571483835268126700535900772054532648784720631826410632572571309839748680197319494861720221565455944394795405438672210510338392405751499325776228260982443959021760542725829191502687914661509204205335520474617430283 (-104628358380497131574529/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334063791093461771040497966617098233858976108412309006772913915286245689911016102225083549272875378768345806656464064828555202128831951860169004660077003892738938913013997502104656136307868928395537596034536262306456073794353162315622422329770251 (-52080885284637819095277/13562500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356852798342014680575139565285713651180907216001072460817992912605762917263873653667712343888396276179224443993986765883931800370035796804285318108172916139313338290456937803161838025695742014368845822120832630940741984188327415828751702742028416 (-104873738880160455193137/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352427971686377670962846754127905104140358537422165610009717710992914984615457541617659985460628872261473879303270382252281943950950492508502183266896815494929454527136962476682359819373742101808588885801274052172628868047905088885588907809653031 (-104735498650970120140083/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334936623763952889872048108300357245478493748533168493774825039927504522535918970938224133017842415207347287056160531829529767587087902391879692528951221937823271818695065266489372677908336388042113813134854310430752454664120713804822353363157287 (-52094520410420234848473/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3354857108506730386222164731378128195396542738052944996516149873326669950973511753186955484665295823484879347580428097040382300412291927107677455661396559773365840990654977057235255922414113242461322999119793900646230020431596299341715744192020776 (-104811388570113849982773/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357368501536376832212204265432560505769275233330135409022649596305243488031432120111966890018587754862675252104139152944303933741296260803376873679735762459192439252042610749926627248155096773981323594962839114230695671540501763654131244846276738 (-10488984844725162659481/2712500000000000000000:ℚ) true))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤236) (j : Fin n) :
    Fin 236 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough236 : ∀ j : Fin 44,((model_packet3.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP253D80N64 (253/173:ℚ) := by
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
  by_cases h236 : j.val<236
  · let offset : Fin 44 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough236 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357409811969542565664196202044441128124145059867273592137047573912345546456540564808343385682663559744780284462670809449116096337085493516821060262521625378688799229494350043232251380559588208058774359459835813645724024659056979127523859054616705 (-104891141926388885865597/27125000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 236 46 1 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3357853964243407848250781685528840373735068475536706600715145645143772395702684361088976499269128752511908531134376715360428313229233267045312641727101123767289545583239982475895662958037798030220110629366197996508251147695599867286603332192129153 (-26226253926760328103387/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357585055723856519796161703373797349336119369345412545239053212945564586684613129890378995019882573081531570731179877582432788010364039814137494656517274175086094619512929801344790786799952074963046641059667076149615225468403252185476972698484992 (-104896615708589802506901/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357901942691006497542486448831258198676137801028383052558313699410585000182765031482622369124577854378574584214945146689279089173484265692469151543621731726674893451025955022432202652717557897396168436971280636860912485442286048609491983598882945 (-419626061461643507211/108500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353508033742915936973484796076605228727776971675402205007963447012661257220131058180367295576187333327155630521327926027926090803978956453746685785572747474806219967132560544086794910997830051335549954416678212473095848991340124200569499370446977 (-52384620108394916275851/13562500000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model_packet3 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357302342330675159596686290319631275503813277019094645850157320220904611692251347087562845464598793200788295712873452789828193498791908245329631984668665253758009065849075979744470690974908860575978685962080854073624221167536589072051620369207425 (-104887782912028445067699/27125000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 236 46 1 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3357852896319220896182089330938546278258838345795561457067894358108560827394622624994206847486356529678488825098629534968850583572321660134469797319970502160196639769787678565190965055960690225095335688560514579980400992567439148515702858084458625 (-104904983896237488332301/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357534029785286798943926550836293559297039198421990386404311779485153543171167712933410980322474838401177252365187747730491905349251817260597832938638284955738597572457466426720025967718848163081154778310515919205101069197959718334451920601436290 (-104895019284388326757773/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357897618900398400141112222345872292485587454430328302137971844311255527520167714122379324725118241766403104211156901174624290290301643372540751888420729757811128677930459056015752440194634898224240006677828193103119460262055279104645010103632001 (-20981275930061324437881/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353508007695984558536548254371596736793429949803781190207582829373809600846019817974143994870467483533496833454511261502694981822765119197220758822547391150766315738186434484556328297029042835490100442496435993367105308489963750769343880113475713 (-104769240727121159268711/27125000000000000000000:ℚ) true)))

private theorem packedTree4OK : packedTree4.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model_packet3 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree2 packedTree5

private theorem packedTree6OK : packedTree6.check model_packet3 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357888736896798204522912309975268960053595317837446261222312185850021846106033940513378305504605583306666189733087023984288976499560422343514786699020124489737603387925499964473307962537640549526965768888770927020631134760656739452393953966526593 (-20981220709919456894571/5425000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model_packet3 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 236 46 1 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 236 46 1 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357715420615406173053869901418425885074699588650973974480368895800789694849495947766604232409539894529868938570860780541333478688622358309860004887553778773482908958418070839301588590871239106744730099663836839394448420965570409904016225769943171 (-13112585991101044088307/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357715394568474844317508516775786641013707047853939999071218031028706679681958798387637728343461765362090230329525849740407328563244148409691591809054314865955451807706792537611610331069398197220942202388082416712723431016476606847963198827995265 (-26225172089362317292239/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357060027728062003572740642627919363951593029920293820042228666211507075794297473538196049018965501002658690695199053045860674108590474744508061722669268173482203115739093644186829148637982976231620853790436322904718473164154712895719466308636801 (-10488021243410346555951/2712500000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3348968131744448514245075238211366440056638421260176193159684156301219879059259703921571844643595752258070638176522914060503387542455736388949168904299149674142281928458387491425549996220172153675758778965652058922890958102895055958316751157665921 (-52313703257466512139027/13562500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 236 46 1 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357898452402201825366000301913468212026434511384333854424964300831655729534490019438498895078002326180260998175961613156487224543784561976889969774343721048945255835016486066886949073804457848736172544803532536881667896368448086235863241537142913 (-104906405648455284019659/27125000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357553356608369109804886305434152445797366883962143235313606538163979301297243090307324087667083793507492638353918354803590539566857412753159604277930662341888928263063825975811978090116236165246624356020850993145188424949025400000477680596193411 (-26223905623051277280213/6781250000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357716644821180459117347790571300921877065910091594004900631229372301884298468206091659210179011185432256562230185805670421331810430568574234309708059298766409338751691480828030193477439545372216441173913618065937676458883652609310352844586828045 (-52450363064712008244801/13562500000000000000000:ℚ) true)

private theorem packedTree16OK : packedTree16.check model_packet3 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357874723647716014127513582370606680634799564971253545249663112892467892484362715659635206663691490352449565578586199657222085135121321435310850913204204590802779359468845486988790273881659481529054350017939997611625165693515439631049510191710478 (-8392453168467501321/2170000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model_packet3 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357534498630051252058664975083644868262907009435747110387876560272044753208908232041690278094378956414855495568508281356227491111430965151821357477837455582217428296498971507408497446354738691023660738779242828870307909889252731825640995713958016 (-13111879480217577556359/3390625000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.check model_packet3 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357818826932978032425275997807649471257109618110541262895160880187942769969839768260447659451255490192564643521303434979420545296069183343269828421145325146787909714066117216410581811171638863116420779546735924156568120408635955310666620032962691 (-26225979385169610434637/6781250000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model_packet3 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 236 46 1 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357898921246966592204792546140440636350720984119604564831150476535183886081760271074733324108300110643333624408731848776590507212091523006837634756450095900206153069148629741155978591194112072694438001024206247537197308015808326209262620080685328 (-209812841108350817184747/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357884777763228128839891675032233048693846780163391034226381536103611246114928364310497479189511380791307731858074522648857113775207453709531114555964522536209629943765810009032248802304705013968618387575301855268158166052890881156010269596795152 (-41962391350730692836867/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357899598467182996581371655528863992360576302253809530358233141853135937151053712063000354100114736835573072295953394927135791810744197504648566721646624517846635458217267840746837203642176092793936987088689222841288663032836306616340387337683216 (-104906439594113937785553/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3355918703288921463120253604718657732639650718387295253297964653512317504356789928716816041171865274322786806696365939752567724934238958460378840907743457188284408034696988818425188561619294192343492940391581203538572120740926956930718724302127376 (-104844553628028192911781/27125000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model_packet3 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357828672673039632459031129996875206234423114569784827911298918821180887299212234220425712966388678422136335035794435885460246706688804543226421982656544215876288144598169857066801290272304270970597016531941225900772854869264339202445492548755584 (-3278257061446714008561/847656250000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model_packet3 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 236 46 1 :=
  .split 0 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet3 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357888997366111447250083203856494248402276017195743858824332055242148736378527253903939590004058007708272026540254529861630461158041172652868561240466990250162879407947735240739018041097110690512387782775474809816129055529836445649374171787247897 (-52453054420950107499219/13562500000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model_packet3 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet3 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.check model_packet3 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 236 46 1 :=
  .split 1 false packedTree18 packedTree25

private theorem packedTree26OK : packedTree26.check model_packet3 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3353589143887227768446291068063219217845751429125555700639206609117986480725020077709442326149162117984100887496376124298858939587117164114793077833147986996154220342420316131170165440213054770838085253183909309565596710976666802464584023960535310 (-52385888302865940449061/13562500000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model_packet3 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 236 46 1 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model_packet3 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree17 packedTree28

private theorem packedTree29OK : packedTree29.check model_packet3 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357522751463999652560000646167619400388883160614860665485008859764671194527638347226205926720580630229045255777345489896559592214160836304943267591543554720233803826873157256878569597331904653924499062098747791335567710485810225037633061970161792 (-104894667428973870438279/27125000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model_packet3 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 236 46 1 :=
  .split 0 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model_packet3 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree16 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree15 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet3 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357861049008742730179921700697742322846021686215772818607115509678310144366879823110524686763867415915862827622536078656301562292693467042289486185950163039795208185985522920340313727067114650230572019433837805787719934527279222715751419720581384 (-13113154562826770944557/3390625000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model_packet3 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 236 46 1 :=
  .split 1 false packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model_packet3 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357667051463836118496274357264274390862703484954912904953272216276024256393199990378293387735141275859670442185398119210128312399350748069854861532225291035214971322013618880358325396731316215187840226705299379611619239639047432150119663153557634 (-52449587884368701469801/13562500000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model_packet3 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357864721626066762520480942847703332960969317505109937827384994224890727681588781806556516825008142733854536713377479255860063715925191747615071682911592610647194160216277776054453775562752656228939398811940589267804533442942178880997944527671426 (-6556584530504695918281/1695312500000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model_packet3 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357534238160737465330275357289044710295481016258927223081872054255948601261322574256272758498964968777817186328245095732795929052890211694242425341871191644446964314707078745832443232943208487045234480240511646627277175149935076456254670365102208 (-104895026887013896188357/27125000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model_packet3 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 236 46 1 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357886158250591285646684479408510953634007378576674053230799768844097774019234413064795200392837389810124554514952831015414486552874158865876162679262949556311956882144387687997825206394597768178493931530529800083097796890752368719826616445182082 (-209812041754079057259747/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357884986138679624834040153800112838582572961878979864838394559517969625088807164431985455542246106725292494675366943159634900778455737091784036381247296170599125098975448336805016392077395493524766973792046869807142429014814081692879887704342815 (-33569915612025237/8680000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357895430958162202071704443503000501769444060113970223688345257735706021955876236110381206683572938499808244776446532981963626273584012432747136123866010849165604869094901943325890928604833420869614105211015222208714846294251883549221796483022978 (-104906311908557064556611/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357826015886038583824161479964312316451572893851583678421416117132878500061963880849792769526287748494546831747534184962864224706282135240999877794842368238865618990205410367354540552431474239536302493870530907830870951306559179038324388288077952 (-10490414382669523830573/2712500000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model_packet3 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3355910550599399886178414494481177494834010146016543884920669055425137664225615059460861039507225992661525626315066981476586690192466425190491564338720567783546498791120249075225439930823800880712739402371356893466639970075339170474631193953665154 (-104844298805469757099281/27125000000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model_packet3 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 236 46 1 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model_packet3 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357667832871777553385860168982704727908314702915460301541216301720950218066315178301598405327150127311249481416053843870049576028900268772844569388127482896796646663418210298056648412793640856574338491105228127783397886559541507823000490303565954 (-209798399898895807247469/54250000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model_packet3 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model_packet3 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357882329351678643326917693345444314282897330767979346842924283320113784845377301575091694520482165562655693536249336184644488941052484647001824434740463725990199923530596104347341637764779039598928718635862006537761852788453860760167691054194818 (-52452950450651304069531/13562500000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model_packet3 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model_packet3 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 236 46 1 :=
  .split 1 false packedTree38 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet3 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3353599119861945802656174922553664613122846081745465851934749757280784004222161333064480074351224478074274031734055226946893565918971768019098593023483705566506059968242343548198288318813674716234222455894442412953725684124598936857529064274346270 (-104772088406109617576547/27125000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model_packet3 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 236 46 1 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model_packet3 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree37 packedTree48

private theorem packedTree49OK : packedTree49.check model_packet3 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357508503792535380519873106275649019562807006710643393916561608559325332625503564037298145022759466915005622710843925725722394079456243402258367817765121661852164134802367442954776960579222706950294326488127945002242261063715353325522497233469568 (-52447110722521929090489/13562500000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model_packet3 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 236 46 1 :=
  .split 0 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model_packet3 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree36 packedTree51

private theorem packedTree52OK : packedTree52.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3356541250995797363600125799539855985010310696927218751893767857773345114747896237359322585049896329713971286445487167829400886951711900658117392890828226563712217449314667586991802666787466827470471065943835040450917686075351286476320013462548610 (-13108000315302665920233/3390625000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model_packet3 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model_packet3 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357802182943827360838312678205159083085931986936432840824154471115232112854568933556656454805736789603143212277880947652124229860884194409895022050069006415073933352632756181597537624323280572164984146345864134153857246257592597105988352549224578 (-26225849071345538262603/6781250000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model_packet3 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 236 46 1 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model_packet3 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree35 packedTree56

private theorem packedTree57OK : packedTree57.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 236 46 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357899233810143710629721153264865892708363888057677409569666184185157418886514858348352648705243341076350596775180149009324084718975574564887493429750076638718697126040260000118717059381045000182995991382423815324147522228959389533862745807544451 (-10490643040558001809701/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357769311716427699325064254936598824003491393913538878848824098928073299117408608275823778489201769012352849546889471152938071503843316496190232305982744565329037103834784383337870923057336430871332056984583690991699005458111546071979740430156069 (-104902371876720496832301/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356833914316765512045334688388459075244052511066731161192528512540265719671460627635848313246662865272891645843335094235251858058677972279021032766553291440695584927178796932454467007820495632079013961943750890616637316822020776608084501048148261 (-26218286926329268642239/6781250000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3349203543910246610258174263925720978534013181718443993497748003704232236097710452126033558707111400039745658294873228809995444202275152695729235795532944775249489345510316749822838875113724579078273670494009335208504004631952974775820528178774310 (-204364767755885153013/52978515625000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 236 46 1 :=
  .split 1 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 236 46 1 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357653923810421146954449223617228378575457266699823698706499488383484945832341336628340677138300957344944546922165542409246744506425124191666132213653525479181064151662071578778970028447979368719790101082180535583548303313945022974322185801064579 (-10489876513681616121549/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357695312384382080454993025466017409849607225624646617816094147260809756161888924794241361346270283774627550076791289836432488510985412572213241667389936768446169323797581356231130387987088412141195720099004144690974773202561675076554050542846245 (-104900058891107191148061/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346791285501426947222561407620197413660255936095739170766797136920268447668756186582665825745266364664752019263779641109213164893831877009795072417350064563197663133746110656789115083661530749780106464450206831875733918996190383485103451779973414 (-104559398434204030765653/27125000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 236 46 1 :=
  .split 0 false packedTree14 packedTree63

private theorem packedTree64OK : packedTree64.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3353125482461760137647396419345041130775738581140914579137928603236449402475518196571964377952948852376496156578729796071653824095233864888967370430559617234607336301398863447231796147893601957095494708461177558433337985922124444504884917215510795 (-104757290072338897952583/27125000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 236 46 1 :=
  .split 1 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3348998528513366680206775020209828571483835268126700535900772054532648784720631826410632572571309839748680197319494861720221565455944394795405438672210510338392405751499325776228260982443959021760542725829191502687914661509204205335520474617430283 (-104628358380497131574529/27125000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 236 46 1 :=
  .split 2 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3334063791093461771040497966617098233858976108412309006772913915286245689911016102225083549272875378768345806656464064828555202128831951860169004660077003892738938913013997502104656136307868928395537596034536262306456073794353162315622422329770251 (-52080885284637819095277/13562500000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 236 46 1 :=
  .split 1 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 236 46 1 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356852798342014680575139565285713651180907216001072460817992912605762917263873653667712343888396276179224443993986765883931800370035796804285318108172916139313338290456937803161838025695742014368845822120832630940741984188327415828751702742028416 (-104873738880160455193137/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352427971686377670962846754127905104140358537422165610009717710992914984615457541617659985460628872261473879303270382252281943950950492508502183266896815494929454527136962476682359819373742101808588885801274052172628868047905088885588907809653031 (-104735498650970120140083/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334936623763952889872048108300357245478493748533168493774825039927504522535918970938224133017842415207347287056160531829529767587087902391879692528951221937823271818695065266489372677908336388042113813134854310430752454664120713804822353363157287 (-52094520410420234848473/13562500000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 236 46 1 :=
  .split 0 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3354857108506730386222164731378128195396542738052944996516149873326669950973511753186955484665295823484879347580428097040382300412291927107677455661396559773365840990654977057235255922414113242461322999119793900646230020431596299341715744192020776 (-104811388570113849982773/27125000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 236 46 1 :=
  .split 2 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 236 46 1 :=
  .leaf (decodeClippedLeaf 16 3357368501536376832212204265432560505769275233330135409022649596305243488031432120111966890018587754862675252104139152944303933741296260803376873679735762459192439252042610749926627248155096773981323594962839114230695671540501763654131244846276738 (-10488984844725162659481/2712500000000000000000:ℚ) true)

private theorem packedTree75OK : packedTree75.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 236 46 1 :=
  .split 0 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree76 from rfl]
  exact packedTree76OK

private theorem numeric310Signed330BoxG0S8Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (63/20:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed330BoxG0S8Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S8Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def model_packet0 : ClippedChartReplay 128 35 8 1 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) 670052423894447116926197239114225106814985680379655761338443287918103112952083774932584720998543410799466876092443887263412609644444535785012769104251939373421327953609549887740014162476800997641423586023223137541134781892707430656507397781792660827948290006654193122541492073771065080114353996539947889853194543236069368463167979575863141907439767340496300842797932634313575242074112748900720104250697003101082937257191495343956104739173482639314131573755871910397763897805470516539351332397896552406777073840302682471950774585448081938810799339094240882552403183616089535315369033699212889287111695740562126253748985026451958098741282481923514860737875413045048714257963797814120631787296943318634467320468153929912950296124944497030989119857159445934622993083706603234796546084498139682359784494538919130528027284356382476861103466573292622377709578836218353480155451344682446522730752247474240853468104 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(81713/25000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(326559/100000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970923834323/10000000000000:ℚ),(372143/25000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(81713/25000000:ℚ),(744949/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(530589/20000000:ℚ),(326559/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(744949/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970923834323/10000000000000:ℚ),(530589/20000000:ℚ),(372143/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 35 8 1 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3431921565296689790515389650253478758522790874304407314459547125374858439626864994284925525624013987303163510724552673911162694689865894613988668299718137702128027866169901560735335169054618778202324803109037336647612142201613511976745529061323008 (-7826988042358472364815511/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3424941065828063213947133740167385890555858884896812431882099864350707047478219055988043858130260332919047607075252162090914022272558210988298246509627359339898204029939627986872225400701185138620499976994246062955569463599050297382052074742083840 (-15622135860940617041245263/3960250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3413392012736452364784950273609930498297254403192896256312653284072912826747142448108177886636341623339144802968957197649045885265185047915264828127060953226248138899728679504072401069224474898012552392793330246794201576164256382006192969350885506 (-31138914541181190025262013/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3430729813998401104787317125783467451684986629897522559315244516299049944328535255600829955045802536808770353772643635170333363910105421741409914296469403031146977002750346151250538043972123544353203824683031786279971061516417138088966258188497024 (-3912134965475934194861589/990062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3428292863098634380934652322622241326123329350176017362458369377506366939968604064922467635136711287527930751462525622939139819893093484483157477819420808857071398407168949257046524807504000182863539596171465179358971236913851670549790644190228737 (-3909356062717496855821761/990062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3430188402482768982706873238488440123582333074004501596311450450800050444666098630579735137053546410419636951154223973174581917569619664455787599326269741544328950279137492951602504094619042133557728817700283846727609362077567994329859646623854722 (-31292140695829959312848031/7920500000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (511/160:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG0S13 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (511/160:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG0S13 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG0S13 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1754323661/1546900000:ℚ):ℝ) ((18498477861/7734500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1781507017/1559300000:ℚ):ℝ) ((18467844417/7796500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S3, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S7, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S8Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG0S13⟩

#print axioms solution
