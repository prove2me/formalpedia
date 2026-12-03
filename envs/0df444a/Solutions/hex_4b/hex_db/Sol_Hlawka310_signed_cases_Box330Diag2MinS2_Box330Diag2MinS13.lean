-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag2MinS2_Box330Diag2MinS13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:45:48.315536+00:00
-- url     : https://prove2.me/submissions/62c7f2f1-a26a-4de0-9916-74091ab4fc21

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

private def gridExponents310SharedP499D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230842063201, 10230842063204), (10463366462295, 10463366462298), (10697559688709, 10697559688712),
  (10933408543075, 10933408543078), (11170900123696, 11170900123699), (11410021815598, 11410021815601), (11650761280139, 11650761280142),
  (11893106445138, 11893106445141), (12137045495483, 12137045495486), (12382566864203, 12382566864206), (12629659223958, 12629659223961),
  (12878311478939, 12878311478942), (13128512757140, 13128512757143), (13380252402987, 13380252402990), (13633519970298, 13633519970301),
  (13888305215568, 13888305215571), (14144598091540, 14144598091543), (14402388741060, 14402388741063), (14661667491206, 14661667491209),
  (14922424847650, 14922424847653), (15184651489276, 15184651489279), (15448338263008, 15448338263011), (15713476178862, 15713476178865),
  (15980056405185, 15980056405188), (16248070264103, 16248070264106), (16517509227134, 16517509227137), (16788364910984, 16788364910987),
  (17060629073503, 17060629073506), (17334293609794, 17334293609797), (17609350548473, 17609350548476), (17885792048069, 17885792048072),
  (18163610393560, 18163610393563), (18442797993031, 18442797993034), (18723347374461, 18723347374464), (19005251182620, 19005251182623),
  (19288502176081, 19288502176084), (19573093224334, 19573093224337), (19859017305007, 19859017305010), (20146267501173, 20146267501176),
  (20434836998764, 20434836998767), (20724719084056, 20724719084059), (21015907141256, 21015907141259), (21308394650154, 21308394650157),
  (21602175183864, 21602175183867), (21897242406634, 21897242406637), (22193590071724, 22193590071727), (22491212019361, 22491212019364),
  (22790102174751, 22790102174754), (23090254546158, 23090254546161), (23391663223039, 23391663223042), (23694322374244, 23694322374247),
  (23998226246265, 23998226246268), (24303369161537, 24303369161540), (24609745516801, 24609745516804), (24917349781502, 24917349781505),
  (25226176496246, 25226176496249), (25536220271293, 25536220271296), (25847475785105, 25847475785108), (26159937782924, 26159937782927),
  (26473601075402, 26473601075405), (26788460537259, 26788460537262), (27104511105992, 27104511105995), (27421747780604, 27421747780607),
  (27740165620388, 27740165620391)
]

private def supportGrid310SharedP499D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP499D160N64[i.val]!⟩

private theorem supportGridValid310SharedP499D160N64 : supportGrid310SharedP499D160N64.Valid (499/339:ℚ) (499/339:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[917801509975763694918576753531581913937336145252547122030272489665493886544014915174894332310317068332468356272847204216849439623923597808258366284870673678220538726358904983651302006604341457892762928778756620507480548455998051877351610729798524808001875321963527815278796173043814030282444469992021216615823687280823693252524413746555590528260079060300803456367737672716522465540606976446280565182815369771664289,
  973139000585544600938675749319114299482775503399061756156998001963084607705273089063613195323244489305880259434220058771460591245553190161729844217648253397512771932184782164039717403040752877175806265516532796683000051363971836392490766395383698355022950111335925351625203995384038220918902198081047971388572801725487649449849898945595548945121704312669959400379293704545687880489494271015072974997935684004205703,
  371791568243853441364980334509882290187596896658961448013809001231650047889657080021049197992409494806995310666384849512382432199928082558454951258866571927782672962994719715775843105457788411997156429184394961204894808724626169755374410435725282920488751854132188661102681328081842673590038091589747387348217987475801892829136408701317768410213399806815511443583159213197596921960591261847757798833386001247456623,
  963057928021156819250065144191496811764652638495777499442976976551263832272907804348025604768568829622760904059590247778105165642729715646664626798977974055141184354499618195691625900655617419384471599036002413873874252411696876395527700339736940810669579314339826972852162150976107391351285925208094102174808463097918264556374194661310671838666897932197596609495311342669870632344682885755230552063149978266056147,
  931270662769446380728484667988165987681023206645049383985342710003975470165514070607466291038460176402034586889232383379996648278169804180584269060647896389289010336774918042615445953025959263038246637579414011093626067153230593333865532845635691828855018112472240209063641165722830828293146207536671286270528063914123607279640949853879927267242142721813554143644301069399276138332337609127853914140903700071820822,
  939337846141047236541972945834859205159255431177668601961970470422503899822183459484003848944956520512235043203556669328159808472392351672302007537549431892294699870451707462743203257833347252778891982011340346763298907904831906409398051698777967760955869641242212032258384065806403398104814409660238598045868222477789974692720240021750398169575823451423319170817751963534102774918344348899371567107388488932345169,
  369650265668483266238178351697289314821340240003374442842619035486772306630764730233388306828001768979839624132021592301048317886158525458421906104583777291824874392786493356281077344879305515010983372807416365791458041742691603092513400207840166331396532172798134810286086472119336975491675069045225070670679530597233591935609003265143999716609340670060969259844589844632924303399717786884808875656440639005718104,
  1694309980226565146487103479027090752634361160537598883961712733009981092936670551236946512037512678016272077315876576715213418624]

private def model_packet1 : ClippedChartReplay 64 117 11 1 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000069/400000000000:ℚ),(91867/100000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(397087/100000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996184759069/10000000000000:ℚ),(351153/50000000:ℚ),(5741/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(400000000069/400000000000:ℚ),(397087/100000000:ℚ),(91867/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9992370509261/10000000000000:ℚ),(702221/100000000:ℚ),(702221/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996184759069/10000000000000:ℚ),(351153/50000000:ℚ),(397039/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996184759069/10000000000000:ℚ),(397039/100000000:ℚ),(351153/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(604713/20000000:ℚ),(396671/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(855163/50000000:ℚ),(397087/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967169021569/10000000000000:ℚ),(854273/50000000:ℚ),(604713/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(855163/50000000:ℚ),(855163/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3292041208776442551468644074670708596662593884234551875925753645527056988210548131885312823159129072030036528009792084207114330939450595483599430749929888205977687397444799054136894636425986678007115418721147315262866454302396101124176500890087553 (-4877977188114518986776621/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3291960228866786991381998149281378501869035095479808636747331183756481592865326810353513982846604541336058590567901718221922160261335751525961739626993952849458528045333035052915303282483611284924508057939928751534576964780111781936654039553986691 (-4877857152197216727022887/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292101064624750532692156348095424011582043069728631552019854240756399056564356656444611053636180824379600190536456572462648286380264715924592816369909517625758647210013602667384432070369179107568655945266152332338416399250399200720137314166001924 (-4878065870056739758744053/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3284414172377139668842277477097913867059125293319098793213290397577939948558508920683953857881871443506676210149715208051256727800069964656013490573283269295378927400677402866317673036200911031369303220176062253816676654863962418344358909807841541 (-4866675806656842564242949/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291891386827153832495471910762974860240050248216396823295366161493219297288295911973468208949197074303615844726168329558732452200181472362759049237326422927708637908474756136488144001203832206528442434761147883215729973197127457543318223839973637 (-2438877565167899904847887/643250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3291659803560268222064717144151974638165770875289571697749718495006429149643397283209963633990067237226192469889648099212040093550062047579287225069488066195075566191010340892726456281511915181146639481973464838673905582510622744738294459170443521 (-4877411979044771555989833/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291171527784648090020542551561598395426884841471886131487572407919130059493348457058823174334649296451233059361667179248241531828664942535706951746698505805180767382353183974360296560053075718348827283458568407816332562155893410219636001051922689 (-2438344253831289110139723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290098290024130620663757355724261135346920018010934392213335937171887108066796744899717743118143078018281691928592692702919068251219210372997998581025802795442943167572214176528026204119038096069031918030459419667776200555718873956687534519898369 (-4875098187175885189885497/1286500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291387795455882801254902519532642660440124981573207680021241731019166813646166893278786862957129379976812061005877025947081287515368310398472100508995766529641169550190237297451256381298379083194598127514616962416448033804863784224117097987039360 (-2438504485244597761914723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290884490600857375387497350854640903614523253485555896266997998188379465505545381240937969941488707056522530584581967232836583696110215540503540441183423866163511202811612376908224866668338193221045171460848633856663125031108471103059210085519488 (-2438131612713292256385387/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291893314300075973965042492709053107685553958045651182851088585254074016022726248076743469737819613464683532835834454210633690660648602243702878355184007347202427848343483899318132160677074087945160278904826699928725843459418110423607483623723136 (-4877758052755627201135497/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3276874862042720000669157944950116514151457644983673693551909860002996168580874670807293661722536093968996300230171518212884340099497139193330271150024004958729551971113298825335500847163079614012762207516382909878192059297537465977518079608770824 (-4855504478407415217360387/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291275220618465832650989660358321972552306706086067101718626478609964469578614413904846344514280691421475210003734047795261534434991763170106196326004045781097429623466641025822387564468235708730814457334205952495473379639562967959695484377780488 (-4876842167925814693339833/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290473209554392148257165121367695103832568464183111802024650618574542578406077586502605056991308934223651032016882862251224727942813211401271540936636999036788124000554632744040979371315320078753501948664189031715426250936098034771674602059907202 (-4875653781193293423439833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290009105331091195916434155896225811318825394580310992654152350283348607237334189846514198743269017920715505747953443219786318992153203574849656891998654254272303403721321946677247921534792967527146994879164699394566430803628108836674685331812482 (-4874966125327254853735497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274655116503718661503319665805045720150885672755349360427603494473581543055566547744526753732878527517395249423706085341446625527016480878346184507906742873192031111850319545649063326905980880016439165698524228294097632069706936560062152162848898 (-485221536234234086492511/128650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3287966374737737032376688734404866192618439821402613716590487562051311809337002499098935647997882601266629978966278475775888533573209885957768604400074162237497462373201309840987622982656904574211227344784071642979708707216941712879262572193374338 (-487193927144623157057511/128650000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤117) (j : Fin n) :
    Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough117 : ∀ j : Fin 53,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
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
  by_cases h117 : j.val<117
  · let offset : Fin 53 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough117 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3292041208776442551468644074670708596662593884234551875925753645527056988210548131885312823159129072030036528009792084207114330939450595483599430749929888205977687397444799054136894636425986678007115418721147315262866454302396101124176500890087553 (-4877977188114518986776621/1286500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3291960228866786991381998149281378501869035095479808636747331183756481592865326810353513982846604541336058590567901718221922160261335751525961739626993952849458528045333035052915303282483611284924508057939928751534576964780111781936654039553986691 (-4877857152197216727022887/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292101064624750532692156348095424011582043069728631552019854240756399056564356656444611053636180824379600190536456572462648286380264715924592816369909517625758647210013602667384432070369179107568655945266152332338416399250399200720137314166001924 (-4878065870056739758744053/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3284414172377139668842277477097913867059125293319098793213290397577939948558508920683953857881871443506676210149715208051256727800069964656013490573283269295378927400677402866317673036200911031369303220176062253816676654863962418344358909807841541 (-4866675806656842564242949/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291891386827153832495471910762974860240050248216396823295366161493219297288295911973468208949197074303615844726168329558732452200181472362759049237326422927708637908474756136488144001203832206528442434761147883215729973197127457543318223839973637 (-2438877565167899904847887/643250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3291659803560268222064717144151974638165770875289571697749718495006429149643397283209963633990067237226192469889648099212040093550062047579287225069488066195075566191010340892726456281511915181146639481973464838673905582510622744738294459170443521 (-4877411979044771555989833/1286500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 117 11 1 :=
  .split 1 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 117 11 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3291171527784648090020542551561598395426884841471886131487572407919130059493348457058823174334649296451233059361667179248241531828664942535706951746698505805180767382353183974360296560053075718348827283458568407816332562155893410219636001051922689 (-2438344253831289110139723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290098290024130620663757355724261135346920018010934392213335937171887108066796744899717743118143078018281691928592692702919068251219210372997998581025802795442943167572214176528026204119038096069031918030459419667776200555718873956687534519898369 (-4875098187175885189885497/1286500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291387795455882801254902519532642660440124981573207680021241731019166813646166893278786862957129379976812061005877025947081287515368310398472100508995766529641169550190237297451256381298379083194598127514616962416448033804863784224117097987039360 (-2438504485244597761914723/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290884490600857375387497350854640903614523253485555896266997998188379465505545381240937969941488707056522530584581967232836583696110215540503540441183423866163511202811612376908224866668338193221045171460848633856663125031108471103059210085519488 (-2438131612713292256385387/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291893314300075973965042492709053107685553958045651182851088585254074016022726248076743469737819613464683532835834454210633690660648602243702878355184007347202427848343483899318132160677074087945160278904826699928725843459418110423607483623723136 (-4877758052755627201135497/1286500000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3276874862042720000669157944950116514151457644983673693551909860002996168580874670807293661722536093968996300230171518212884340099497139193330271150024004958729551971113298825335500847163079614012762207516382909878192059297537465977518079608770824 (-4855504478407415217360387/1286500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 117 11 1 :=
  .split 1 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3291275220618465832650989660358321972552306706086067101718626478609964469578614413904846344514280691421475210003734047795261534434991763170106196326004045781097429623466641025822387564468235708730814457334205952495473379639562967959695484377780488 (-4876842167925814693339833/1286500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290473209554392148257165121367695103832568464183111802024650618574542578406077586502605056991308934223651032016882862251224727942813211401271540936636999036788124000554632744040979371315320078753501948664189031715426250936098034771674602059907202 (-4875653781193293423439833/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290009105331091195916434155896225811318825394580310992654152350283348607237334189846514198743269017920715505747953443219786318992153203574849656891998654254272303403721321946677247921534792967527146994879164699394566430803628108836674685331812482 (-4874966125327254853735497/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274655116503718661503319665805045720150885672755349360427603494473581543055566547744526753732878527517395249423706085341446625527016480878346184507906742873192031111850319545649063326905980880016439165698524228294097632069706936560062152162848898 (-485221536234234086492511/128650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3287966374737737032376688734404866192618439821402613716590487562051311809337002499098935647997882601266629978966278475775888533573209885957768604400074162237497462373201309840987622982656904574211227344784071642979708707216941712879262572193374338 (-487193927144623157057511/128650000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree14_packet1 from rfl]
  exact packedTree14OK_packet1

private theorem numeric310Signed330BoxG16S2Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (249/80:ℚ) (499/160:ℚ) (499/339:ℚ) supportGrid310SharedP499D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP499D160N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG16S2Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114042283633, 10114042283636), (10228489423879, 10228489423882), (10343339727117, 10343339727120),
  (10458591519709, 10458591519712), (10574243147615, 10574243147618), (10690292976015, 10690292976018), (10806739388944, 10806739388947),
  (10923580788939, 10923580788942), (11040815596690, 11040815596693), (11158442250702, 11158442250705), (11276459206968, 11276459206971),
  (11394864938647, 11394864938650), (11513657935753, 11513657935756), (11632836704849, 11632836704852), (11752399768753, 11752399768756),
  (11872345666245, 11872345666248), (11992672951786, 11992672951789), (12113380195244, 12113380195247), (12234465981622, 12234465981625),
  (12355928910800, 12355928910803), (12477767597277, 12477767597280), (12599980669918, 12599980669921), (12722566771715, 12722566771718),
  (12845524559547, 12845524559550), (12968852703946, 12968852703949), (13092549888872, 13092549888875), (13216614811487, 13216614811490),
  (13341046181945, 13341046181948), (13465842723172, 13465842723175), (13591003170664, 13591003170667), (13716526272284, 13716526272287),
  (13842410788060, 13842410788063), (13968655489996, 13968655489999), (14095259161883, 14095259161886), (14222220599106, 14222220599109),
  (14349538608475, 14349538608478), (14477212008035, 14477212008038), (14605239626902, 14605239626905), (14733620305090, 14733620305093),
  (14862352893343, 14862352893346), (14991436252975, 14991436252978), (15120869255708, 15120869255711), (15250650783520, 15250650783523),
  (15380779728490, 15380779728493), (15511254992647, 15511254992650), (15642075487826, 15642075487829), (15773240135523, 15773240135526),
  (15904747866757, 15904747866760), (16036597621927, 16036597621930), (16168788350684, 16168788350687), (16301319011792, 16301319011795),
  (16434188573003, 16434188573006), (16567396010927, 16567396010930), (16700940310911, 16700940310914), (16834820466911, 16834820466914),
  (16969035481378, 16969035481381), (17103584365139, 17103584365142), (17238466137277, 17238466137280), (17373679825025, 17373679825028),
  (17509224463652, 17509224463655), (17645099096351, 17645099096354), (17781302774138, 17781302774141), (17917834555744, 17917834555747),
  (18054693507512, 18054693507515), (18191878703296, 18191878703299), (18329389224364, 18329389224367), (18467224159298, 18467224159301),
  (18605382603902, 18605382603905), (18743863661103, 18743863661106), (18882666440863, 18882666440866), (19021790060090, 19021790060093),
  (19161233642542, 19161233642545), (19300996318748, 19300996318751), (19441077225917, 19441077225920), (19581475507856, 19581475507859),
  (19722190314887, 19722190314890), (19863220803766, 19863220803769), (20004566137600, 20004566137603), (20146225485773, 20146225485776),
  (20288198023867, 20288198023870), (20430482933585, 20430482933588), (20573079402679, 20573079402682), (20715986624873, 20715986624876),
  (20859203799794, 20859203799797), (21002730132902, 21002730132905), (21146564835414, 21146564835417), (21290707124245, 21290707124248),
  (21435156221932, 21435156221935), (21579911356573, 21579911356576), (21724971761759, 21724971761762), (21870336676511, 21870336676514),
  (22016005345219, 22016005345222), (22161977017574, 22161977017577), (22308250948514, 22308250948517), (22454826398157, 22454826398160),
  (22601702631748, 22601702631751), (22748878919597, 22748878919600), (22896354537023, 22896354537026), (23044128764297, 23044128764300),
  (23192200886587, 23192200886590), (23340570193903, 23340570193906), (23489235981043, 23489235981046), (23638197547541, 23638197547544),
  (23787454197615, 23787454197618), (23937005240111, 23937005240114), (24086849988461, 24086849988464), (24236987760624, 24236987760627),
  (24387417879045, 24387417879048), (24538139670600, 24538139670603), (24689152466552, 24689152466555), (24840455602504, 24840455602507),
  (24992048418352, 24992048418355), (25143930258240, 25143930258243), (25296100470513, 25296100470516), (25448558407677, 25448558407680),
  (25601303426351, 25601303426354), (25754334887226, 25754334887229), (25907652155025, 25907652155028), (26061254598457, 26061254598460),
  (26215141590178, 26215141590181), (26369312506752, 26369312506755), (26523766728608, 26523766728611), (26678503640003, 26678503640006),
  (26833522628982, 26833522628985), (26988823087341, 26988823087344), (27144404410585, 27144404410588), (27300265997900, 27300265997903),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51D16N128[i.val]!⟩

private theorem supportGridValid310SharedP51D16N128 : supportGrid310SharedP51D16N128.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[962133421308805111692811526004335731596831488183383579614798848080273300955584482066621088226464144317506594902680133746265654818514633800849380339238527701304514870434476024568432733309592658063815499930839267686391288274168809378803055634640099562579315179790267609522760818195642730427309376842612538884902111450404096429154899412297941922619039649574263690526026375046785946014356193991880241267122999027196336,
  364747754995698973721943563978494638085927219573437028934838015859660828126009246364324699831725647849268690427501725799091631814470986304003358945745073760607137129969843371357327046857872796098083738663712664544758313579642107639373856926816783365814325574988281058980876162350602937142609358510404896509844123256414936826544003779590075703822760573944322835957861420189255704810158913506494281493656868442073179,
  864098263239061832128509407140727273342045574395537530608850814473400771718359945753185428482600981992931226699951840753810246160891012995596669460709776108694680795037784450685545612560561614985760260526652307505906726266957648146833868006628918331784061609811280905789562724032990151456663281993334806979684242936301904148149403483969396771438859950894160894832119505832733865473591870531931636336868646382808273,
  917484590326331914530680398447407430408384678808631982978065540446116492821482032293781481121486654723040865958813833767328128149471086367195041365408637018631608429265724864097626804742846705646282724977298174557148564321177365873527663134766404511857474800144770341032939541364116452931279787047032379659506582539763306863515078666490051452445501207042336803909062761827216477837519994952629668145766962679516712,
  919160306671751343395085989538680375134076087981504043207658703460318702891885881410202894561924861108214333120834441074405973018469476702184805761166969987785907022135036475235717703803308121323727534099287602178654319105160718842445088355428860341881361604714103407526747708074670860908048512678651903288218121378295330142382330019920610469754981031498767948279361803547341179291937836462498710719841339419830041,
  373189396264287423770545793290501610871412463493841741634330984491400972390918126281097238218555708255413556275394976110554183137411534894318617947200873625964920207412738529693328909467270564610314393881767674102636047784385785422630256016556645959670677597894545094561889393504577295972901346152759164805056870154416350845595843167289499608295676099207425066566133308746051578671045507057581819091524167368708721,
  872550606921285373827148174315505439498919150010293209809884741709337316987554752230936936914099409497669740264297845048905768049357533077061446363071959438361170834073782327144453569453620325210320581277398123033892751935009403419799766860744889781948662271669535798294525168585783000561522024731455310037494910450624585246693698992824293716110122755791127075494514805575855641916118055360528025424654519608135115,
  915998028041678747486032414980107605965190689529554629185797393086550950108230173416913234513116448449745751117410978260680780973448528148357914311281396607895621369247689152926452065129416301416261736464568042211991650685310737699837902795113323641838285583438973875635478097281024494405059506267306797539900909239347141623056916643408468129490140300440057582788748010738513311513627330499264541461530182367675973,
  962414123533065527914000824519006953740186999745421654952426680919796747039032141395957835712031992964613921845816706414436478383816519072123895594690872993357424630846409364622197927269895244353070239032996879938979152374562450338586240505962421154474132970009584415512131155803839392281268300986977566242571315792816917044654031851033661319490446814267293685482054326306788077219468076775555366097237377329346449,
  368759672466203988053649687769943294623507941387402669298514482107661073097285461338077637913610503074986105424193844792027621366910298475101487713462057792128838818837770636880457922003900675202243479046776022930865107567637842218024570036602742271709675350846511535681189048402745386158475577557636571947627001178378900607476534456772776352452429056063409507917785056671687154174601602687568195807650614037120346,
  964299858181721206943498182527075601236973485886219367271233281894126125357661892565068232858887895007400046101112611539236648417437154863865366401416150985952093732085994598329693769587173907240568941856060013981243750373436188074859712820555941801166488175536552272645245285686113202096123354687303098908189997062303819516807598612974755048365988852177319488076860361114489250767161260664788787926748959759920089,
  866769544946057399209124121512046100514799183016895419490641532546746590352088156016200217754303660540638207167102158281219088089366820461853864728824655201267034272300582770218861946831947814034282785212124033831747201410045160822818849300963810070826491798729586834352539631760995922682617606660306154527677150353672473289573254907627250989254804914086360687989617860952187969074004445886299543602687339064793945,
  873527194229277855281191000021395429037315369775514587431739716275562792824921590223638403382963640934458572662255878982229030934402127055551796377088749876630776221343768216886129451888843231005227572705112643512572534438889360544910931600955464288577536560141588628607203134095339452498034808294468868562604034706891582724834305593532691303145487782279705493011045594680099883424231856380834753547297686805284464,
  924772544254815443203077963966776525187880025678916724373539370301037624470718745939317655832229544955497785444957858927228391983579763564040675670078416022415520462078385166870492232369089517900787195626526960095789740658998282569264291697172736297024161728695348712137457450750958605815253375772861570599157778622634336230240088560901265991188533814696675610544119117542869705010236626539854644830200755811672458,
  386498006536214288781507207188742603593533785497335775811263295500479742877284081679726736297626581786244553134352274157960431027185148414252082728758553419365605876256588449979400010696752585351418566578869451585115528997985664030482099632225013313055972664828465469334557742924908944448256224379696510822593615559986223530258131101548170203307483751678557287857508679658165214150049647044092318623569685999942040,
  894101837787489808829201623252908933593872885902779717668441818991561263138336519918824531678658376439997883826317932577770145913215401958456525255812711908331133173728999872913428034356463886060357950663537251800377559839532881171286023727746011257573516449871948615799685420309479792995193057723375305823552986643330725726925313603783798830481066804703663060056527217608790435740193709985195216230594582178669108,
  905245338305737316402970801936683231003427762671163314021497582018592848372235268946643034675942830330187512532131229246321863766658669887856455205869661061308991417915185577199920757714310461328136090842406923036303077008987434457031253308047008873056926515147752016180402741561830227576902575698073382651836372320994986401361817649705951915669721345762487172921355033064697514531340377465165414170271692897677823,
  3556586608107238443249893693122086916253430411890961]

private def model_packet0 : ClippedChartReplay 128 274 22 1 where
  core := ⟨⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N128 (by decide) (51/35:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(18571/25000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(336773/100000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499179720107/2500000000000:ℚ),(599263/100000000:ℚ),(18569/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(336773/100000000:ℚ),(18571/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993438477153/10000000000000:ℚ),(299601/50000000:ℚ),(299601/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996718883403/10000000000000:ℚ),(599263/100000000:ℚ),(336739/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996718883403/10000000000000:ℚ),(336739/100000000:ℚ),(599263/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18571/25000000:ℚ),(18571/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(999604133713/1000000000000:ℚ),(390973/100000000:ℚ),(390973/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996718880883/10000000000000:ℚ),(599263/100000000:ℚ),(16377/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9998020443383/10000000000000:ℚ),(391013/100000000:ℚ),(16377/100000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4997057872257/5000000000000:ℚ),(403757/50000000:ℚ),(16373/100000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(1998427536801/2000000000000:ℚ),(100929/12500000:ℚ),(390869/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4998829303507/5000000000000:ℚ),(12219/3125000:ℚ),(5287/4000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9993754067933/10000000000000:ℚ),(50469/6250000:ℚ),(6607/5000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9994739908403/10000000000000:ℚ),(299601/50000000:ℚ),(390973/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4998178529279/5000000000000:ℚ),(74907/12500000:ℚ),(5287/4000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(1998167319301/2000000000000:ℚ),(599043/100000000:ℚ),(100929/12500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(2706829/100000000:ℚ),(67293/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001011/2000000000000:ℚ),(1521801/100000000:ℚ),(336773/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994074861011/2000000000000:ℚ),(1520413/100000000:ℚ),(2706829/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000589/10000000000000:ℚ),(1521801/100000000:ℚ),(1521801/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(214606867/400000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(214606867/400000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(214606867/400000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(162832703/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(214606867/400000000000:ℚ),(214606867/400000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 274 22 1 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411493868659179967112711287338860705008754553285355641057688308095698816444165015662180830675642139173704529899481712650842627427802462513409092478415273727055284294343419185844575884893890228615914512903430096895187263120984594218729780825010305 (-6199958388378785642766837/1577900000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3411326673406662154961705803528599009415627535395112144708483587810233923343190823529980566402528290645449420065001429423321326949238789107016002067600292805095326135523073840593277491449828340726573982032625019247273845030010752500585116165476483 (-15499136428918441148545641/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411364754020337121599592103006079885644636106697254650265891643117837743454592562794742385854257305046209619251882818335166123765319703838850216613341647777456319472442733357917244015463326882619234033998035337873438584213889024693602002311295236 (-30998619532797951613142307/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3402421435943825153934959073339018838737248194991722024856599078803387085466490153272920699766890411900760825538224303561049642797406315770941757470592051677073943028784410011954726833290264536933788123188543982634091012358037365227382975431422213 (-30917352022592843784412929/7889500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410924899490149495893976090623636110020728736978873245422545155550285555909134010167650485907575051553093838392871099481410679973252343692108333424020174231259665340718533268749627482126005096399750894064985648333321308046174464782975622385500291 (-30994622351665314580406373/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411460372305427590593923298784428538950552800810512823846289128265800507686028681095527908964047630977748765113286461047131226009447219085993215718713729832008026324099875047305655576434095777259779732864895916938662812676556110451718125906673795 (-7749871977422406810651369/1972375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411166771294929534366494918359817275488036688910511027917626772490872878709937042359480562522302871814708731925817839981327971257404712024414220873285315311181842028231492627396577896139416209631662025349238585905918093278164438768601260064792707 (-484325312265878612869233/123273437500000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411117490500761412049580985053658840519771707736984194702239165678695411111960819130079415378948365540787271022178477891442201339382251570242120017042117174926830279255713878283836647985093015399450122525292418342946745957967505357168580466290948 (-15498186205858396215003699/3944750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411494988677229604398361694574606222008888367019172397618596486941449639631621706719193748265448279759572994626039135254975123174373838070576690107427309410975356835804834060604090240279378175017679040000378712210783115488739534749154414141092104 (-30999802079392419151704057/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411484752233197542027477804396147564493996458118003810375732636864252821468411479580618499741178783896764525843771254178556486629346460912546313300102059033198865011966408513341705953833757220945923155217947580604811003584883158763321444312264968 (-30999709335430864121436003/7889500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411475297197107299421808139544747159607025703632784527797285356377835595347248538405840281263760856492286249439622313350324424907183998584578358731276914210003940246671743135136606107285653382355286939757602255441016691658121746943493092820889728 (-30999623714303990111566419/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411484465716952274214116567968019214178081219154253865209902578944064849414795090388571219883409879578190364165239272538430374984494383333296421427449422187723465448163736484409093880819685235775970250794556937882205160295952787235081976407109900 (-15499853334044626816222689/3944750000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411477276763892129254656502133231290016173446528282753152503473932000499536343641959889175382929646184195560064006864200245605345685724750963560269339309472775219736366449372479812090921410293151033038211576060632259804304617348709510912632140040 (-30999642280435184949711003/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411474072991332664455693888947526849334590470643307266866980590451639862603877837688660021919937391598611957547680552935833270485331100073003749473816967400584766937553285400597805100533947833656660677132221317967170086764566494522242734401761544 (-15499806189596515340769981/3944750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411464357485928149203701113588503503725477153755394565651441335191716910433250503336537849702401012877465299494223027154592726169318818563532480788692006471920846702301026639285501213482557176972864231501890200861977568377609451771153486170009864 (-15499762076059404230859747/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411461101619505732652140096858527448045601352137414290356628284285331973924337004192198727702182148266466315389098613496020863094791636938362387557920005500131014033714610473161795386760178654302703186160502906376241525719643616666636098805674248 (-30999494951078900244498453/7889500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411466415193507425074980265861584594121074891740298528463746404547408409148603238516692699455178820316330223808340810301060637846347636365552741355854964491577808097146749924836695950706606616594187534763052277548887334818051302848234215283363968 (-15499771201171551404685189/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411476052558117045144875534921039647813407301616703661817245305620206697896701203973681660329780815054596284337410249431269643558906308248893274135165255208563377061387783341114387940874942017837867678410677770237243929014175860838984972503331084 (-30999631233859898359949337/7889500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411451490301827315799037370815103436104726244998111824540701621945730127801165294456307671074458982462363740751658660919094242246564936285066010589596637283626729867990678944786781294825051441831313280096593326715864001269905662321651784789692544 (-30999407070523925304778869/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411460554633947016315466306428318422017072551023353970592756459959123168745925559015496352483376060822607263214809376327008229708576192756504244328937474300452607474267025829943630622410947971372890620192489236783483523427635230930084171367035148 (-7749872545728035854589457/1972375000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3407363632797433099544484609290496629118443416015535000149946258609207252843363900185696835004078686875990599397666378261063630120925799125278459358570666817547108195499318151677121337167652516001781760528677655213819766610941751025443172331532559 (-30962261552677923498975321/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411330137648535096359233752014015770350270413288633790220127428997931638653091526086140189980652118326311225391805275285766363163504707920342768749740676762002127120486984851591440426780226341979381883981667587736045892020882999012457828181401730 (-30998304596264896508153937/7889500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3411473343677253643725116891595795728803983823893954968737335890408788993658741625753244259410579072263311202703363831158230700369054649274204623892502747126537611446102920425808576635300888663664089455417077759200158394811689085897548237205909764 (-1937475367963716559736307/493093750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3402560787026700263098879526946745985751301115413392389666103899627606549402188540641514513414802578785156169476835965925233808662589845232796986222358248968140746797559963520127999061483991197638237776828641252889663044680179855282602792750133509 (-30918618953193689783852301/7889500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3410068476386426545989952822032719535277715960770665596002166760859394026064198579449339885882663874571719858395737730967810773330086512550832264274610886253855743015917691512955823012210245092472414523661255287623108712153827273400165283910746241 (-309868396975725305409/78895000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3410842825609375741186661347688913133963066304162612853815719014673415820351254953245974116717694931879616611250917193033060761203525319885888147715881217955777231474116916261426940268382070612300250063197312419511312349323384313686602655098712325 (-7748469155676140072315157/1972375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411404736060003391665089561523362213060140951667960629282299684026832858165296213307539477708979481670247119619005023273487630429637699158970873429789022806395876918090714949095086036879185796425455327155800666052716892971262726369141317456605445 (-30998982442230357026362929/7889500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411366499164739915688804299623888128715713617375780863489867177307063140524259097732998334003509340034630095411239670030853523344818992729774714167934716348948767741981622175058165067000459827386816922077507405979864004047143466580073360509874433 (-6199726949289376387866837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410556465645801594764880845626319510277669308916141778915924032223329490005063376140366689695225235224297525554706572684551846859989255681034147816353794996044391023230931580952333150569249922081561799850926868469175169617816942176544203928219905 (-6198254773128131734356837/1577900000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411009786439511553154670683593898114146553392363590046031567571725547567568782857701213076723152856181920997268573020292369526496564178766273242634146441870287294948048189436472762115607098373057463235479660159791691371375925642759455797920292992 (-6199078593078480617856837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411403381619571603537234135567467866163779419041581609458992838799170825157320084519122473989315486656186391222572706800515941482376616492953223829149355478001840302290054888550547472018114725419115092140809305159432710433490456162861141971050624 (-30998970653209586661373557/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411258508587244484231930557157491786503051748618463621526090567042744787627797642257046467213826205108695121183173403742661036260001668221892246041589327682236061762638139419809986268404130141177730690752337385899071898551903001678255287632355456 (-6199530781705705819326837/1577900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410197669166063665717454285644473198678267089733795787963567846399725787820253649545986417498399972510200006759047601583935881458679832742388002290116762564082040075564473826784872940832398211391896657166844306332595633370510020474413085942497408 (-6197602751930237238576837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409988538354025957397488655656946464162319268109770120887848929753089979122207560868850897329095512401255134258818227794721736093454748692625167520943936571097055828013358763525697025819696356824317842379621572686685766102060867147085426853019776 (-6197222699810693481786837/1577900000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3395556480662792984553529643564117340646602015819551592716632340640819443080296259013769342172448373781864039535046964017033920135749233347464990365401382870605233128291059492278708913182794317324628536445350127828781881984157014160059579645538579 (-6170994141736137943566837/1577900000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3410325767974582569292773664035602379028103758253665447203210206813140942932774107270138506563606605670331341987706285938945748652544601351945510018925035529971361553468264984801819137976140464446515592648211656333868833305650642790677567156904066 (-6197835594614025180126837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409954807577890922497877809114026436464765366343320185738935221613197291947957608152412793532385995056652753703178988000494168423633978868393429281629198074484370360467201738644305836432428447613343973100914561065002825742275753193409153415143554 (-6197161605868830072906837/1577900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3394415703209212147978884891056081355762006152085950438646661632663391573150041567733981377562161047557267051254823016099559009807319617440164681717735747676799691850995196529089690857800655223110757417338340635818955729000172088492509042470158466 (-6168921153142505766096837/1577900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3411435497485961185897418527705631537079080430243727604957829186121327634354453694941160252195894230969371483883728722001618988978938086272285561926265103390952152052781427362706872814273488249905657095195245277707435846515187471434384682502041877 (-30999261973377265690451637/7889500000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (509/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤274) (j : Fin n) :
    Fin 274 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough274 : ∀ j : Fin 18,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h274 : j.val<274
  · let offset : Fin 18 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough274 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3411493868659179967112711287338860705008754553285355641057688308095698816444165015662180830675642139173704529899481712650842627427802462513409092478415273727055284294343419185844575884893890228615914512903430096895187263120984594218729780825010305 (-6199958388378785642766837/1577900000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 274 22 1 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3411326673406662154961705803528599009415627535395112144708483587810233923343190823529980566402528290645449420065001429423321326949238789107016002067600292805095326135523073840593277491449828340726573982032625019247273845030010752500585116165476483 (-15499136428918441148545641/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411364754020337121599592103006079885644636106697254650265891643117837743454592562794742385854257305046209619251882818335166123765319703838850216613341647777456319472442733357917244015463326882619234033998035337873438584213889024693602002311295236 (-30998619532797951613142307/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3402421435943825153934959073339018838737248194991722024856599078803387085466490153272920699766890411900760825538224303561049642797406315770941757470592051677073943028784410011954726833290264536933788123188543982634091012358037365227382975431422213 (-30917352022592843784412929/7889500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 274 22 1 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3410924899490149495893976090623636110020728736978873245422545155550285555909134010167650485907575051553093838392871099481410679973252343692108333424020174231259665340718533268749627482126005096399750894064985648333321308046174464782975622385500291 (-30994622351665314580406373/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411460372305427590593923298784428538950552800810512823846289128265800507686028681095527908964047630977748765113286461047131226009447219085993215718713729832008026324099875047305655576434095777259779732864895916938662812676556110451718125906673795 (-7749871977422406810651369/1972375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411166771294929534366494918359817275488036688910511027917626772490872878709937042359480562522302871814708731925817839981327971257404712024414220873285315311181842028231492627396577896139416209631662025349238585905918093278164438768601260064792707 (-484325312265878612869233/123273437500000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3411117490500761412049580985053658840519771707736984194702239165678695411111960819130079415378948365540787271022178477891442201339382251570242120017042117174926830279255713878283836647985093015399450122525292418342946745957967505357168580466290948 (-15498186205858396215003699/3944750000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 274 22 1 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411494988677229604398361694574606222008888367019172397618596486941449639631621706719193748265448279759572994626039135254975123174373838070576690107427309410975356835804834060604090240279378175017679040000378712210783115488739534749154414141092104 (-30999802079392419151704057/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411484752233197542027477804396147564493996458118003810375732636864252821468411479580618499741178783896764525843771254178556486629346460912546313300102059033198865011966408513341705953833757220945923155217947580604811003584883158763321444312264968 (-30999709335430864121436003/7889500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411475297197107299421808139544747159607025703632784527797285356377835595347248538405840281263760856492286249439622313350324424907183998584578358731276914210003940246671743135136606107285653382355286939757602255441016691658121746943493092820889728 (-30999623714303990111566419/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411484465716952274214116567968019214178081219154253865209902578944064849414795090388571219883409879578190364165239272538430374984494383333296421427449422187723465448163736484409093880819685235775970250794556937882205160295952787235081976407109900 (-15499853334044626816222689/3944750000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 274 22 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411477276763892129254656502133231290016173446528282753152503473932000499536343641959889175382929646184195560064006864200245605345685724750963560269339309472775219736366449372479812090921410293151033038211576060632259804304617348709510912632140040 (-30999642280435184949711003/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411474072991332664455693888947526849334590470643307266866980590451639862603877837688660021919937391598611957547680552935833270485331100073003749473816967400584766937553285400597805100533947833656660677132221317967170086764566494522242734401761544 (-15499806189596515340769981/3944750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411464357485928149203701113588503503725477153755394565651441335191716910433250503336537849702401012877465299494223027154592726169318818563532480788692006471920846702301026639285501213482557176972864231501890200861977568377609451771153486170009864 (-15499762076059404230859747/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411461101619505732652140096858527448045601352137414290356628284285331973924337004192198727702182148266466315389098613496020863094791636938362387557920005500131014033714610473161795386760178654302703186160502906376241525719643616666636098805674248 (-30999494951078900244498453/7889500000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 274 22 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411466415193507425074980265861584594121074891740298528463746404547408409148603238516692699455178820316330223808340810301060637846347636365552741355854964491577808097146749924836695950706606616594187534763052277548887334818051302848234215283363968 (-15499771201171551404685189/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411476052558117045144875534921039647813407301616703661817245305620206697896701203973681660329780815054596284337410249431269643558906308248893274135165255208563377061387783341114387940874942017837867678410677770237243929014175860838984972503331084 (-30999631233859898359949337/7889500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411451490301827315799037370815103436104726244998111824540701621945730127801165294456307671074458982462363740751658660919094242246564936285066010589596637283626729867990678944786781294825051441831313280096593326715864001269905662321651784789692544 (-30999407070523925304778869/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411460554633947016315466306428318422017072551023353970592756459959123168745925559015496352483376060822607263214809376327008229708576192756504244328937474300452607474267025829943630622410947971372890620192489236783483523427635230930084171367035148 (-7749872545728035854589457/1972375000000000000000000:ℚ) true)))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 274 22 1 :=
  .split 0 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 274 22 1 :=
  .split 2 true packedTree4_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3407363632797433099544484609290496629118443416015535000149946258609207252843363900185696835004078686875990599397666378261063630120925799125278459358570666817547108195499318151677121337167652516001781760528677655213819766610941751025443172331532559 (-30962261552677923498975321/7889500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 274 22 1 :=
  .split 1 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3411330137648535096359233752014015770350270413288633790220127428997931638653091526086140189980652118326311225391805275285766363163504707920342768749740676762002127120486984851591440426780226341979381883981667587736045892020882999012457828181401730 (-30998304596264896508153937/7889500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 274 22 1 :=
  .split 0 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 274 22 1 :=
  .split 1 false packedTree3_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3411473343677253643725116891595795728803983823893954968737335890408788993658741625753244259410579072263311202703363831158230700369054649274204623892502747126537611446102920425808576635300888663664089455417077759200158394811689085897548237205909764 (-1937475367963716559736307/493093750000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 274 22 1 :=
  .split 2 true packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK : packedTree15.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16 : ClippedChartTree 274 22 1 :=
  .split 0 true packedTree2_packet0 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3402560787026700263098879526946745985751301115413392389666103899627606549402188540641514513414802578785156169476835965925233808662589845232796986222358248968140746797559963520127999061483991197638237776828641252889663044680179855282602792750133509 (-30918618953193689783852301/7889500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 274 22 1 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 274 22 1 :=
  .split 2 false packedTree1_packet0 packedTree18

private theorem packedTree19OK : packedTree19.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 274 22 1 :=
  .split 0 false packedTree0_packet0 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 274 22 1 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3410068476386426545989952822032719535277715960770665596002166760859394026064198579449339885882663874571719858395737730967810773330086512550832264274610886253855743015917691512955823012210245092472414523661255287623108712153827273400165283910746241 (-309868396975725305409/78895000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3410842825609375741186661347688913133963066304162612853815719014673415820351254953245974116717694931879616611250917193033060761203525319885888147715881217955777231474116916261426940268382070612300250063197312419511312349323384313686602655098712325 (-7748469155676140072315157/1972375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411404736060003391665089561523362213060140951667960629282299684026832858165296213307539477708979481670247119619005023273487630429637699158970873429789022806395876918090714949095086036879185796425455327155800666052716892971262726369141317456605445 (-30998982442230357026362929/7889500000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 274 22 1 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 274 22 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3411366499164739915688804299623888128715713617375780863489867177307063140524259097732998334003509340034630095411239670030853523344818992729774714167934716348948767741981622175058165067000459827386816922077507405979864004047143466580073360509874433 (-6199726949289376387866837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3410556465645801594764880845626319510277669308916141778915924032223329490005063376140366689695225235224297525554706572684551846859989255681034147816353794996044391023230931580952333150569249922081561799850926868469175169617816942176544203928219905 (-6198254773128131734356837/1577900000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 274 22 1 :=
  .split 2 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 274 22 1 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411009786439511553154670683593898114146553392363590046031567571725547567568782857701213076723152856181920997268573020292369526496564178766273242634146441870287294948048189436472762115607098373057463235479660159791691371375925642759455797920292992 (-6199078593078480617856837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411403381619571603537234135567467866163779419041581609458992838799170825157320084519122473989315486656186391222572706800515941482376616492953223829149355478001840302290054888550547472018114725419115092140809305159432710433490456162861141971050624 (-30998970653209586661373557/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411258508587244484231930557157491786503051748618463621526090567042744787627797642257046467213826205108695121183173403742661036260001668221892246041589327682236061762638139419809986268404130141177730690752337385899071898551903001678255287632355456 (-6199530781705705819326837/1577900000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 274 22 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3410197669166063665717454285644473198678267089733795787963567846399725787820253649545986417498399972510200006759047601583935881458679832742388002290116762564082040075564473826784872940832398211391896657166844306332595633370510020474413085942497408 (-6197602751930237238576837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409988538354025957397488655656946464162319268109770120887848929753089979122207560868850897329095512401255134258818227794721736093454748692625167520943936571097055828013358763525697025819696356824317842379621572686685766102060867147085426853019776 (-6197222699810693481786837/1577900000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 274 22 1 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 274 22 1 :=
  .split 0 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3395556480662792984553529643564117340646602015819551592716632340640819443080296259013769342172448373781864039535046964017033920135749233347464990365401382870605233128291059492278708913182794317324628536445350127828781881984157014160059579645538579 (-6170994141736137943566837/1577900000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 274 22 1 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 274 22 1 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3410325767974582569292773664035602379028103758253665447203210206813140942932774107270138506563606605670331341987706285938945748652544601351945510018925035529971361553468264984801819137976140464446515592648211656333868833305650642790677567156904066 (-6197835594614025180126837/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409954807577890922497877809114026436464765366343320185738935221613197291947957608152412793532385995056652753703178988000494168423633978868393429281629198074484370360467201738644305836432428447613343973100914561065002825742275753193409153415143554 (-6197161605868830072906837/1577900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3394415703209212147978884891056081355762006152085950438646661632663391573150041567733981377562161047557267051254823016099559009807319617440164681717735747676799691850995196529089690857800655223110757417338340635818955729000172088492509042470158466 (-6168921153142505766096837/1577900000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 274 22 1 :=
  .split 0 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 274 22 1 :=
  .leaf (decodeClippedLeaf 16 3411435497485961185897418527705631537079080430243727604957829186121327634354453694941160252195894230969371483883728722001618988978938086272285561926265103390952152052781427362706872814273488249905657095195245277707435846515187471434384682502041877 (-30999261973377265690451637/7889500000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 274 22 1 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree34 from rfl]
  exact packedTree34OK

private theorem numeric310Signed330BoxG16S13Grouped4Support16 (p : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(509/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (509/160:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG16S13Grouped4Support16 (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18421894251/7889500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((1822282051/1577900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(2486888536529/2000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)=(2486888536529/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14124698175323/10000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)+(((845127746339/5000000000000:ℚ):ℚ):ℝ)=(14124698175323/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (509/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2486888536529/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(509/160:ℚ)) ⟨2486888536529, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124698175323/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(509/160:ℚ)) ⟨14124698175323, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S13Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1822282051/1577900000:ℚ):ℝ) ((18421894251/7889500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S13Grouped4Support16⟩

#print axioms solution
