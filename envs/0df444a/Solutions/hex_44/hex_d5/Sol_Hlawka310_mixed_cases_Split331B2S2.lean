-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B2S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:07:17.857668+00:00
-- url     : https://prove2.me/submissions/27825094-c82c-4f0a-92db-166007497fa8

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









































private theorem receiver310Coefficient17 (K : ℝ) (hk : (291254637/257300000 : ℝ)≤K) :
    (0:ℝ)≤(200163/1000000 : ℝ) ∧ (200163/1000000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (200163/1000000 : ℝ)≤(2*(291254637/257300000 : ℝ)-2)/(2*(291254637/257300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell17Anchor0 (p : ℝ) (hp : (⟨(249/80:ℚ), (499/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (200163/1000000 : ℝ) (3/4 : ℝ) (4294783/5000000 : ℝ) (702237/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (200163/1000000 : ℝ)
  have h2 : (⟨(200163/1000000:ℚ), (200163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (200163/1000000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (339/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/339:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(499/339:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(5436082658801/10000000000000:ℚ), (5445865598127/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5436082658801,5445865598127)) (right:=powerIntervalFromScaled (3/4:ℚ) (5436082658801,5445865598127)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1088102613233/10000000000000:ℚ), (545030397859/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11088102613233/10000000000000:ℚ), (5545030397859/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5821016063347/5000000000000:ℚ), (5823370596279/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11088102613233/10000000000000:ℚ) (11642032126694,11643711363327)) (right:=powerIntervalFromScaled (5545030397859/5000000000000:ℚ) (11645058647507,11646741192558)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(2146523185041/2500000000000:ℚ), (8589565714281/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(40770619941/100000000000:ℚ), (1021099799649/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4077061994100,4084399198596)) (right:=powerIntervalFromScaled (3/4:ℚ) (4077061994100,4084399198596)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(32643078397/400000000000:ℚ), (817545596789/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(350345623051/5000000000000:ℚ), (175559040701/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8589565714281/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(175559040701/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell17Anchor1 (p : ℝ) (hp : (⟨(249/80:ℚ), (499/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (200163/1000000 : ℝ) (1 : ℝ) (7644697/10000000 : ℝ) (765093/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (200163/1000000 : ℝ)
  have h2 : (⟨(200163/1000000:ℚ), (200163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (200163/1000000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(169/80:ℚ), (339/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/339:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(499/339:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2001629999999/10000000000000:ℚ), (2001630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12001629999999/10000000000000:ℚ), (12001630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13080964108371/10000000000000:ℚ), (13084297298611/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12001629999999/10000000000000:ℚ) (13080964108371,13084297298608)) (right:=powerIntervalFromScaled (12001630000001/10000000000000:ℚ) (13080964108375,13084297298611)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(1528549798553/2000000000000:ℚ), (7644696459033/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2001629999999/10000000000000:ℚ), (2001630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(764897783319/5000000000000:ℚ), (1530185377331/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7644696459033/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1530185377331/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell17Anchor2 (p : ℝ) (hp : (⟨(249/80:ℚ), (499/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (200163/1000000 : ℝ) (4/3 : ℝ) (6308043/10000000 : ℝ) (96779/312500 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (200163/1000000 : ℝ)
  have h2 : (⟨(200163/1000000:ℚ), (200163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (200163/1000000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (339/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/339:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(499/339:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1836255379391/1000000000000:ℚ), (574862487593/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18395599602976)) (right:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18395599602976)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(73510077101/200000000000:ℚ), (3682118403331/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(273510077101/200000000000:ℚ), (13682118403331/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(7926389091859/5000000000000:ℚ), (15871012428599/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (273510077101/200000000000:ℚ) (15852778183718,15859708890057)) (right:=powerIntervalFromScaled (13682118403331/10000000000000:ℚ) (15864066070616,15871012428599)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1260159053493/2000000000000:ℚ), (6308042592983/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6120851264637/2500000000000:ℚ), (245274661373/100000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24527466137300)) (right:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24527466137300)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2450335903367/5000000000000:ℚ), (4909491204441/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(3087812972727/10000000000000:ℚ), (3096927962749/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6308042592983/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3096927962749/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[958800493559034164872161550451894276726722363396529770881913232876563259081240367590840235340229289557017890261111491564227155291030896594695453095002289657020349968944790725429777245064676228422749497132876616175332765144262595435660831454422499157333667374418400200690323551846257186430110588831835136626444368280507532656172810416997230478787107491755077294061845941787104096856721143135327386541644964124570834,
  977134145497817125844002308702540939882996571807210900176272700018292751180654474325626861191144551267974928497411415554633402555233727618870122090472610328844188752184539033093215751634740653972413498475043541501979042282123176212833261525200423588461271919290081590902536938210351639739082155555099511582277025796582289125971447228024911902692420312960578080860019337889505663048757951929197586252385190302253158,
  921954856746776470373188320217061431085975276974066402455452918113402674531468599401959284288821358067195999823431980590449701483410883773013665492589428984936060291921575200884745103438361806604460872450104269122981261090547860032964712523265950513308289692770830290663208788724210390142164945719077317422396162138347404761428875933556336571498222063589680854714966143346601591807416046288331640430974970376161602,
  928092189173345717531683155527842452421135019443086413642026113133738552874756969839682382821793646196723610963563046658156584721738822723860384180317788133602262258237079411538290587230947448522358546822200845579331116210996284743846372827925542944755841565686578026555749517816416023835744909649154685812632329862617048434364805282925949206274818389479331833351825232266492347796107402252051651268204209550668300,
  909117343820504801259264673396858923235353522885485329217158583773135314519649200606918047616006312016999916859010522402069762197210441873845084247486202243294388066265474351953531686023965928486343973486451243826447360207285678223450854647071221938448322370775892094023823835755817553912688701916024818747542190772315238980815018674216725982823724125181778471387503720844739524523466323222575019229339611415076478,
  949661990471560021459768154155081681770224385296462697612870431142809793773568337542059850576080142279985813993627837058461290425811860457056636903165800608699672741015071964753278950237248422167817945357401879395908634262128715649670343891234600084263172391344809354790220274375796314781148422540380332518439091147352307218249466854031424346771482985224734555614156519889206789785234386657979944298654830594660412,
  818225114194244135542940141441099715694610403196661244493386000472734609413403074840783791415815946243673405330536041321997918611834470823171374830086161445221471457482261275107475877211051418883329447223627977608974135329658881486051808526521888838734528787937555776722306214317478333587224641471551163942991519655796169847687303335587222838757086994092324009482087334345489305795509623128917092755035451645790329,
  818516549491323715250041682593931652215195899484428681569858840665257638907823482269159428905084889289881000114819536563379491624689689889446191862701734112069120167740620718232688923064337088233298890984735529578109645463780983972734374307961840264787533765696956709709938202288110598278723113702039102554369346985599141440171458392989753340245645581969902891917560939750276790413458604020680159493532507476335303,
  1031990741953731427830049174550770391655403745415423045291019834527827872278006130057484097593453939148696111718946099931031861808324682624075224590583545273270904371210532612842581756537383405783052003471093665074886913301141752098005610184984416539036304329668697938134793436343099138013285679389839207231402909980107484576735355178483163819605803646472077878054278082118427714715648933289478162528733340507117333,
  844303004648827657440641816059316326151790316929452068386083789650240814078551710575972926002956411836983156362132719450010487345638915503499877826184598006109750003487624035559048715269310164137386470163876888893224307084671366114976817447201214746451341091323168324955138914927755001273169460501644429197675685772249488943415820786265291904754884003159545624653961866571209466940620550787792569934912293033574750,
  725703080161708865807689081125379681606670205371435823314308491224522821372214976364694994027859430443533106119974107306530401757822357699545697162994430688113093886913915662088980066407382814253317592787351157527668148399416779983981531457010437359849391669570960131427040037372323408841902517249413749709910058713606783420520839979124865778815244863213811871978263190473003981431732300144997118173561896261709437,
  1064644636981873627923493783068621724116861588307559344785637707602405955345528400783437766523591847232293480435752401989869912309481625378974349429631937080669401681947754222132493290287976172287491654665051537427001839530761027939441057453273946081601535815786469916982535418801354253007714494881642168306024544808428428085859378197378897280844357804466473948455124203240088905812748837952789569506211915622727176,
  690445750262612185866308442695489211781688672677712854901747583545223983584604872076056682529712714582273125183096909807127528955394441680621168281890898939144944035700671581631809981573918152825803741214924094413754573824091515783509582554738422661762769705371945658323318883624470118305817947479429225301451499656846109460758768561880739051521157602219119857752748029475495783271390920695772876167849112463367285,
  1061298437624622583614314423121688467239831996672391513424711513464918251850380839460693245292906422956250427256708077340933177384300427462912016971208706424872382163075460341659429443207503840380210532889086514731955207061672418804538577246631786105052408165725568374877326798637355478080942459349298453401036309347229925284801917590427143777687696793118044364660893772337399468322003091367627866706908368991884824,
  1038128001937616201414641866905969152212440974347943347570639159470660759960310438640379110120736109331230184888577874199619700631093928305696122624399632631029275985521864853730379830062162216077469923035554302970024208604099863642312594885399333637972731139117209292807888670408818321332380204766752439713895119250407371285922783693711352286850300143639701908499653984305849884853069994094646282406084272262423768,
  1048248485839609765970682413896732178676486304315253026414925222664598933390914060468556359359002327491659239746468899213806700068858995288115744745489222509288357541330231428895076034038187370087961448476815054021396268226598251427481126899873844535235039942960653275583876703749569979570713199631606171053854337158402954956519775784374132832002946102619211008390246924192719000524079607429693269970874057512995275,
  1147876058799039584911516135612736936407387498738820303063862852828757962389575844709929810999494320519752251223016825597666940735086543023277360340394247847309578696101099250997237579629645749243505206972489368805168395709259015510720565845544157725864240502961457153014526388927460293792211722905505779398763082674186386641235628710727957949543678470121649146731077931091901965675937064243704975575622159998135116,
  1140811455808907877018616485317688645669008094818690583465332034676753138888253670387697548822848985423984201861235522663753051356678588317411964898732276760964276391119648905313108949144128467709361573977113831691974156010753783773016056577619872832660182861963913415076810320692322100426412622524785189791558651661329987933654782730462891335998356308023210485754976700125691390842353491590697181033412314158197681,
  613744879948208256067163973017020189293517663049391491913966953533575371891186067034768604542610324673640806061056942709846033513795616038874166649892796370766256597403057074906381084567743783332027517509875434742243598736928334035250701985781277974924125389031245471186883601909807594568838004917758310974469292023477499641125751740489444985051367096309552369983150324804673702227164267572043464024260807404938758,
  1055222341440904946955767504111325278546298945833606997094441134419856528818221382698944107505768803897785066776692310846121299223089057213243157918337662767930750629522705500038277007298744693310978942373071824657142884443568393482032315895436281107371416900654112334251774533842671678785931697402358009152741117898948029046361376468019920749441780380390036684516073156200545031314818692551202016423083875503515100,
  587768269445148052673379987159234316799272387430841079988029207411328498064136092488715446092379170228052348156102523603220938835903469022079402055615992873044989212034170249242565131671944534561393856120259389009310090687176334384820932790675089349395542790192067443176774744121331206689540090691369830193880416732498947991729804767685725272526522555862728238096005611783917274496042583987083525942534417685606383,
  582460350294070706404412579766764262374266676524506324388616746684115248225612695119179228295695991569831543727362951473892467302549186433577213860000622582340988385247693476704456655874095030513068486790709373277450540352804808657751630159313405137978228709223546544785104250954788109161814110558271209513583793014160566399343566037510832221465843333386589824771042030693679153437194494033494067032794114518949941,
  962005056000055538671191424897241550034879495936934247696568593328403718009911657382087416347144397378025837602001465270150709938698282678740551809996226306220261849643250078263698360889416597704464966427089523134138310976317690850058648587078335384133354812639053849396070375016567597089648347418662228493719251411783178213983171283995633547387864995887136011545743741036549942573907548340810649692301131843070152,
  1072804192715627654713286674422664632771489117085383826970856718149704350171204259337138128975196920272479786632288197239884455552086271347662629366351989193818218603278726450569727093809777574243867641779459480667004650693970901304303166670530466241111143075603625949311655958508258560009393058448258688004642103449337734474278286637394522868225718565072737345586661917714009530819945519143579675524292084511286542,
  561818009142135499360549595111401176467095766207915312995633837682597758649051645644290155553260257600021482356521292589918433643118719299100182272649418592913019071920770730160118052286331532519831606049123820295425593895032099030115190260961606167357063769087351541335202993202120175890872204414739612832882094312087165913812586363524398560442141316366733349985057552418934013258778485539790643056273641543977426,
  992535897670677269502783642660687521428078508130982625632955737912308125651612756234478325843466945943760748684167094844733530502677293047875702520865374077379165981314576378267633603721584041504574624856868462011916557884579002623893677749115970391385855429990782785617421544910946281565216957330060630997045883010697697224349492646196675359921849699536391411672798484779290612716998492867372999182362492796369679,
  996951552540761801704353600890382957244754698087027752895459547441108454947495141583455158179754908878855882784957984789972273009248154099127195247659982034199877182855612591207332947175205296580094587119778504814151409850826171290472591049278417410961192571654021488843360997212942915297937447987460430774756572278135137502282974551037610488978846883651804881613681546845247020775879623801785134668142067009813209,
  1203936703070629965948723577264485698591999047813798082774127770796692072009150325405974519140508625715685520563413666328245713031442687630026828397434708893810711284818135067705584635529584278864343111795090996227542040008074147429189977063490937417966705930124372797529736270846497101953562989708343081357992169522998672930886129276542520764609877355566212905970296716153478525426113984433341193673380673186915070,
  614875484191105805820355757667409500425518336074562200771090105298439347825530511673080222268889569954428002701264190679933770154091046331178393836041424192147999903539038217821730176141169236220256841351091244447764801764730434771107407777982864707463362401919142196884914595624299466430931071586519526991811857780191399302649075828328677187921495052344928358630639666997798246855175466332798975302492514161163713,
  658070065202105655103913444003078419046836706075661885872226534514572651151307929013830360248207981146586622321565374931994525037367028257661631634784723871822229403262061179453619122452533146249260744851705307075487706868861520430913854312566472075673273847132064964761998728397620276856441658620532103306409194228974104179281951414026445258219081717082167072364037863908505689844688184891607018448266458795106868,
  1053653727901168610614500639194189392592913629339870372365650266864072970909882916652465654872906667064060854619564622728900190060894792942495029057773479112086132180098935059060545870024963709195396652192548649237552156056716273521199826740909384399272375004764949540419012392045934026975720307749574978180418640087492304887818172325778355889975429474240342620465982760006632719948862780488126406969676740244166270,
  655773011472085674312890092930797169030313995913219094007047145048407582192296395900341223004845621079412323085315152353500094134553028950601437709482903958755623571547307729797727371614955171206398110910892806595007796531744648403422133087241890301251142788460706327518579963075864010980113077577209566718485498485987673128289097146279896113455879879051685427016035633846326108064745122685511770942168709050760995,
  1192342047641985674131396210987326930620245473108740869354766720440110174200498951751638917367672454503564901928595748497804488243554342203216026522067967576895278215494674727395046052400638675035549074299776458286200337576477140365825381798858063863043444537846257272856804931133253424505180566048880668723080558468349584221887555513769811333828607206171531467548482793029715108012670859426981895189987426852860748,
  1069909032424503579796256483858601456290156898186734619646678079073034063419538755708671307406659243775221673579810789177632027406558873783326584901416984512600245090499568023483610890355239723436316291941261067431805248357508918388300761779207004282050893624140628439320576936062462036097341727365155905628397807299891716460004867563847019759918668797322654082848162811994656836529159503729507210514661925535402123,
  615175938249383857933426895088154992591954517746788883488048625422047969338207308231753971722649038328772852193018744255366895159341375368150326894531744915518398402096532490320816135187356955976959352098721942973858333307450246840209704666523797174843097985647513835495729918369918965618359696345785161438051613345556385585103654209812144125310078319268342442439223882935139840258852301256683042529383612254890205,
  1153779160612910090918406957955280503518520589295367190546114263505288702607428222906703739979025204176134344863874155854727792834111911218627841675642519426277570206470283702991377916787619271097032286971469450123548584686859991043178654572975109055550519324412652737091428754026325162152140770530808078395033571147654423908023546811488603095156670365981642656336397893992315242215625897008098693614029764719758586,
  591008672378944459245087604425036012834317890752513440235844845470599160652513023595340293285386906787753799987112561744596043652652757357668141760931040205376200705719228716920726383466780468833873850826112779645696652657544106373067392540448200637731675631417952500695088965145691430722338379292854749303367317323071178889439857661291060190777451523729259181263195586611046146388129655161400809405430934645734327,
  613783124898081636448553890093675495622024488016356408491466725038988534493931367803526612201186875840444233176685651465676844930653318567900444804266252837628396978042840795950446484425569731615908032354135428013251386295405769722895352956651302135009311664325592262156211976300802677050555857362195492005629681174490338159055731076235529846453895180910922472672529870247425431140439309180778406139480011279257952,
  989299398192632529843940793403064950137149497450697551856682047095059672957567919649620210283844151632538359141339166234559548207428154121811062849566304465276275479178823293239414911674161498708977656376371841432152859119359063724955289190960756526928689054154813101884678897837868375635908006220384562528696830648174271619396170804161996179791458382828853225817692915875990422871796711900078682604568095156548661,
  712804007682159540635783571498358899183069934862965461557902541074723975334057409001130554115942622794986324147681583757763326361014040155322244372443350652650162011636587494243060596824030705107290592154447277317528062435353886784899809058106147066079688961177030127233916613907260207283522391415829645064986974571994139837904721844830224427288143943803889494203607557600571583872690791006984068062800420358406792,
  1137485261141471638984570518506294400988586796942628601944430278163666198641953093051657904481401133578511679353487023524429630154345963042952802402743896265814283925096701723924793305617722851641498522318589527830329597598020955905357052936619324592957398040026542194625735457059968488848579807537273294884208837260241942693580714681619836446270515391444375722370499082008422344947578807975860640717453098571181417,
  801450428645114752942973723051579292638226011276897859058423217353719563928110109534615988395619604249531415143716144573079601604003462822560068261872596029931219195327662109986280662017931065654365200328263506991015799416964785395613083835184230039212957444503356071550018469171121698674071710756235198393862449347263314096933833074958003422763612996304452081340855777515499397371438418176773748330201814736012770,
  31971357905710994159201638445300887495326356449805072126089600789612902397662028697432220441420947036297053901206026787452554439649131461822080494116225095904973641376141337329906308105998059144323708464108090911544956015551051104465375838199667843514774071643277001100677267150532181367494445095812877282676504]

private def model : ClippedChartReplay 64 684 39 7 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983584513339/5000000000000:ℚ),(37794557391/1250000000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3775525021/125000000000:ℚ),(-27833278649/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(-5680635331/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-702237/10000000:ℚ),(-4294783/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-765093/5000000:ℚ),(-7644697/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-96779/312500:ℚ),(-6308043/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 684 39 7 :=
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
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291323094878339309951444554568245064897025936967698370576589288476960038763018404480696640922809540262556512575171601898966340638286023429171466901780764309132621489632033147213368823386829449181643512031782661595387915047500311657771519478485248 (-4876913133671105824233969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290196825565535177124645321827036835488070924352010241822317667790649612064062702854262970814518435543348216431665141244130195182708334771799865549375632513671330015922209897048807801851392279295492673125285945160824283421114219360975931089768704 (-304702767320156802044781/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3292068610148252448368410510740519791424884852485250817396621681826258613413994679624573853465946691975003828202525348794026072748550098853870635164489313251293922790844918343226995363708149123312747151974332143805308715129542878013415439520911616 (-304876115196739441441659/80406250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292019381447947667942330866851941132941145615777765936202517731847841157444780417834049012832784604913294265121433979296066418580001910646541429005613790281564671896718115113463178974067032588025705647529877554950125698773370942930287713663254656 (-243897237591928627268919/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290837892640621444339771012747078539431054033674454377861299672834329235890366869442231945554733282681411937617048818179651845283738954742448493165157340687251086555533101242515176892291438226401394701183298127899697318362555549441973152213438592 (-4876194110126283377174529/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3281229856875331968154663008560883123094066906902951166343262390038577559679319836891092826161131729402747149354324304260970581623391818942572151874592119008613848940151281894287448421205533640668577206745104846449081437901693772214614961340436739 (-194478295885403156106993/51460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3279287328826990710129228308593934737189674025080663616933744369388626487396370408825356639999918263750063549638153247820672843271043317535046884659881672322204787283505106036362939698124943609628500285083353979583260571894666802269455517222363394 (-4859079147902207233399251/1286500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290132489645030379942281151708236769949354139136366687967596076993356873600962852533502063317833759078512514028088384279048083614259463884985645851455498611920067418803296511663765732086602086355765883132513630591280342586670508857551086175481986 (-4875148909507174507599969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289932501305907132232998383815611401641358748763969983771624960693485040570496422310703922241603666080449384645313364253494468953074632909452865695909655858347846636051430325584343224526717908281936076643417116547382552080460185391104404586782850 (-2437426324183070766075303/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3278331875290167037759645290282278480793415447014727729885228879820146152779043139085879340547321466396630028219096364392359222786293500803913913630394599675699305144348137440148523154199887372223319880694417204498108397789388684855342788391678082 (-4857663305536241832635013/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275498516141751891686431709899645272456714631382711003408442615353141200491876909469345127542237677512790520142089648661008738450425819300329788411600252538419455029409938144789645966363053572885623429782016709641244955567538444334790787858763906 (-4853465091316110409655769/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3286749097446697277008641365743673581257142688405252868854447484439544750852566312275672879071077194953306775440474275617105778242557080634348399433302027342844717475098485682810728012930838661489747528372640987859726084628509096142474884067250437 (-2435067795105877681776573/643250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3281555052813592119740963485138573773236872643614572037732075694240741311494239314963683854411569714866209513538072439394842669530543590532201358527187407475182163444392772977246158488529498809270494830881008809610085211164960438007347413887373573 (-151951226226325728377409/40203125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270765528240976248003997742743672066591744388751417891123607788321837297119707188072811680153500716590220515497730486140897172815713186603876794892051148270939120124271099289452476902035915404049022820641202302351753001857057146685016148591661317 (-4846451950619327750266107/1286500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291694888776834824131528344145238831765511608000615710163135175950252718972299809627099152761874639204592846694623947034295954857377557834439826030321036064713128152533201501778458770160710153133585184702524201215450222350211487698339125763670144 (-4877464198844337067739439/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289814118002791730687479607396624728310615809694331087876310790393095842285209708340487010768473314270029444626178022828564939641373782439025644916448737796846458623160254767432462637073788054658778493540518741803025300942282193071829647091454214 (-4874677177171294272482409/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3278704789206712515813585396381173239572991846807392059806713823950309014738672663817588930219908944955154886526164330358964817095895529339792452558015025431584705621598067266653063395984635178426509159379885186611838440371027831095308263127470343 (-1214553973102262364095517/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3284660211690940837057410728552093892947320906319470511896704807064744217650810139785037115956136141654842323827877168135045260157625891067482184093237191261558889129306425839315767169531772013050306808353218141913245876236596364714352774218109191 (-1216760086302232716720633/321625000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279997915161925901061229107384661994731631236333880933904012023619779924035996210716156848304942132881890999093228237540287351366071542345397431936563416306770824822467668381778262834831116309330903321565541532590661911353217383687682373195321474 (-4860132059893474365195327/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3276552296844529209406490574946044010163153258376652136317354842014472929350343239289909878883311959689799132200874844159474698980180699783047533122856325618184974441600468990344175774762808814256482361663866626252578529412276539090554972529139842 (-1213756628498765176059687/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245290118630844729291494940035409779166445278160447534394748254489097939382581731068737313766461861297989303081547888084408069423032291519524396513061768957819502107311855568909700196315590020555354913715459124385191603237673298934139775706108034 (-2404351881663067666181343/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3255953732337177221494848593498425498556863287803085301554191399341488468088748815671783001866761714855754288243734580637914454959526933924130373320656517555153144115110346955383494157541785460313196075168168110890762038438351652663009973983138057 (-192980183855929363580277/51460000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3286395848963342938641853829980071582139488306784357183355312354734124854306051624461441329829981919105979148514321471714864706511986245735552743640266266825184726172250225882835125331673608638263127497228567191258500789842840918200979299405549834 (-2434806125645457374513937/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3050849254952185743338229313528142511578639376828494235352256115752742385035866745526531880242797704449934942531753807214712518487039979109074425120846282023242663472698339198306224864173307799821641432268962401888959203903673711105908821892944138 (-120976545502722680308731/32162500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3291024883560987090392331295136134785002040951675541410851028461185980485805180346745207098363084540643198385789977801510487924510593619589096668474084318127929830132907583683353543798262833033196375135953503121592734284578531147761034582464286986 (-4876471421790660229435077/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3283375420753768276930024170680987170640288533813582178055558120862387712601565099345973101134603035942059536740693649983752535587062819736128749668155860444040524639414250358398875087056477321865886838714825531692240770454423134742421579189080330 (-152035519692564261638511/40203125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265245975106434332647709054933283144758332650949738409157591361960637414797281971256240067264848501052939223318506261932323566263647280204367720841837425299856902398079830628879109034601255052499534463049203094560991360927537697308073948778680449 (-4838273313842870833283517/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287277198980394997935987578451703476366332886364955695811759181950839615200787048804218487866891055592660703281491627115900610917696575250014781764939027452603875724849322138609703510880315949680913117158413890602359061502448468117482506651705619 (-7793468906104415440281/2058400000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2900417208389739740039721588689545812956566738806547708086541414961942550800018543452467547831423077977540234917658313216063145642368146565384148167590772621391277631888686263103619691553703057353717762551576241560880080448383664275031130887905556 (-4850224704082566491351079/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3186977030068741977285777589080286424341837205626092076176906506431997219115977427044767492180188683509917437800696814890341970014668917206832050399254765741813181668250024497493545618993072923298279400253874522440798527662401678153100798808645907 (-304719752961671997494919/80406250000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3288549357155849109089151661612313501816564920669062746153557072119600802102287423782579824019449011184401991562570154587751599757813811115496793925281207641216124944738579751189011886951354097975371422236411318851630191175300027325892629794541846 (-4872803120056713528537543/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3251594908605652666624702996389060258788783272298265401125819984894734708455200657645828936332338398367916145000518614002573853484301255852739926403534116548340589603035333654999109363461755830551214192555824592821217205880772923390102666418430083 (-485150687559544561561389/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195597157820709784104406867590184102074864940036274664636759735510322694901267220623441953290135797829251119711611087270270038125961790658630888368779504672737302879849885041039229386298535643470598109808674499526515389772386799505725018836828432 (-4874078016010262700770541/1286500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288069234069750262008221492691968401085859271805402313802400910600092209185273649026755492054560428679431690298322800457367767753322308508162108759894014283923244552753894925694550607714191578834722604997583667251390115975733807568247513116406030 (-4872091705228951213595487/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250217729202880163954101921802891147730050194407142853193980249796672413846510620159478088083865011184226809776297456238274662698408341760716436238932435040766217487032511008707118311220678346955029136761674771181042517885780321746771442723721344 (-4855162565496237919931889/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1566041040515005222953436842366119208656423603738686937317162717241764682436154059982175928315649348881486180682592739114132071180376882038940277283970049094667028249967546980275067796962342190122059407788603486774926499837690272508845966794154114 (-4863375794415306182558871/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3276288858180568025404957561186734556159305066465405145850118719096464334828663108950398081580946328162248084503494852044464643035964706742562180451709532964207491307216909472791056737682770814347058718895456374931039499779075107296260237901582618 (-4854636184437835919537073/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2936713633312522797901479169675398970057185564377818295713266540875392933415327276968269334236348207223426936762452463564060710468632334669974295353084095641306817995246846150946686919737769193779960947322112557231563690549196280439677836288864539 (-2438621569826619128056317/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3272531327859914341025457137280950716841373795360261680003346034048513639936460842389610164002181605902656392676481046398244290142313725067610652881169638438209513838210792759006260969760700139384976956016543409232140868991794283560414558258499714 (-969813694437595583547261/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2313049372629102286180155757054822846946916638224466597021153306077009096297680131541282478351423791502659098556205057563598853866798984033906291576576589234959518442640308410561979973035180123395530998681376265351505141602503994862585518374121601 (-4854538393134617189292003/1286500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266817881368191570064281580431885260929364387695296153238337431916374899706154810528263444758159857006079128407952324689581223413302666903457652872945778760142888452386026100700684626821342539580093376964004883893318550437656381585413026252497027 (-4843016740571563359659151/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2259474064603147951615031537878270709439103841675940726215224029662687473124946248939496353384961928975468839294306442632276238786955986403750299603288359852413594185660764288890152939571393518862466293840456854697464561364806558060295372372398366 (-2431512820994163018112251/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2104439915970102481062493712206461547865580744816080861491274776460234923042607854883492320794863673081144061323297291329772473967051898312883168536513552063304505981702514093848263001220133941262896994533181876921701315073825215007856560693109016 (-4757993098760477548377/1256347656250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1226266634762709055105612368823890522229952962208090591594239893941720608004648916048628115705465707888551787696162386109671024626705139466850157205308863768838371347317064158707619202943557130369443090875740221470274412125700648885589192486666521 (-4859992156483522185827559/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2997932621726929708298695889497465884777032905737547420255170008524386894876963264180356530388375539224508602249427180257812642780266191832873177857411529947029581150001837945884058579520706687975902764084231035394708684993120273005057407119417626 (-4843139739849892274752743/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886046684899803554832454673589064804464619561929410600573938332694194895241651673918774724158824688111544215707614674935933357792033790957743920795853223382947243964559216747382079430738809070649312895960085692531723871532610118569064351864557850 (-2434332309273329930527077/643250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2180630107508345167289618988582790571356505170207232470846704662002035763444062620480522264123451808375537777365129972383187855398797719457034882859562407975106331335066882641459214794097145365857188588632890129461181324242211900199857265603891483 (-4831937149585814055106659/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1307945227305564724014972860774806855020342643040573888893224796661192970699545804143699422706932967410198982597100226856286651388734041705593691723264466248684655402955168636617158696778951043311222997454908445911681802767580624711456491079090459 (-4834468912765041125497587/1286500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2417529943792337320041113259106131211857814033450722223544520298899517205513809063682998683997004528516793449146622877040442108952353669539080315997745126603387789805864266144587090974088036665794284666363609540204845672211298201459942059827200282 (-4877518539383042277987699/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1638715834006688415739157996414179173561603206397693341117382375983016411311671057203882916551651240595061424895449699346146546285773063285417658284461035300679612800930083314458385459671536632328155730002998153660048789001697881729431515596279938 (-4860622820678255041971441/1286500000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2771771440358570820667173311511167302158969859239177428700647907185421247466372885942593652665831196402547424159682977748842402705357849759584347573979348183774815282662880600612312907643222456390013237434174294158589153686932555300272095043522826 (-1214624962712984645258283/321625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3266593148444258835916431138535559999657282836148571384268883610867486108973249106423384446147295060313825186541990824581568051656148588530167249469075938721875687406340306751306165739583688699050895787065236191736942511346371614224517388757209354 (-4840269493689803544413103/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3234849440610181173345227631821027311195508975945000768090095422002596700141948817794145945607576835749407837634914783811370449221051862867274285701163370246759741910212857810005955590356454513782944466432422155340009195117574588962704797983650065 (-4834190696643465542924157/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3211532253687135387008757573305331014451469547072728305620346921583657502596778477542331829190209505210271457023741455250346486119222892216045745823147717978011772190036419805984051616040274670209573716618715101897857096584623222992026799629426964 (-4873487727064386030456843/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2995281512957369781990136032033309566241651011587181649485618305941315975444075023523188999373294771219123325561987624081752854025015460854851068317653410728860251295045283226706863263117368396473215569118112159393362793877812705596122638431854867 (-974988534407546389685253/257300000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2323326345686052698966926975571572467968327105652307975912812398927224157969081352133294213628255203987906549954277343137323713048591929097715966285922199540164878141502471463317654805205392661518007737609384336403295087207775232142443890503827734 (-4867350290880463416896769/1286500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3249120762687877985435819354493643879295803356943876500521100161785719362839164333137158003798973338218220204515427564848501598200314421802286781707998731525063838785888437667756687642419308739489608655853593882318585997629733538651420608072089870 (-2407189913653578699937059/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3125877805444812554782204020797061019522226795127248693437676577645944775457901846290518817629927377149812154214386512893648095735921700421086669047236524565460078462513214371174121185688851601694480150686916952363585320893364901773843701642096910 (-4874534677173990197747991/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290507096612115286569609684970243899897426243218315772991933948599989072768020216186189426294153273076628697481564160476422356985478425595478167235163379669314473499058577849503266873943681730581695828506755857156260832863074521560269454490947714 (-4875703922741449100432433/1286500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3173426114019110138969251503835264710065828203206677962522341055279567563292825444605146730136563138959261075363182459035685716840274997607188038987752954237724396145087931034775766859387366990410611067793673120240050091148622192281977187017146647 (-4867564967476084831610163/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220412486095849236596735880583462519869445644046421300228588059470405781214807874089259102746955998051393520909363226877011043631090549652954926858962677574624308194703533942014439663372059766533067992299151127405307336118047356627038959128318232 (-4840510019408609882941689/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1842498846375126103131978637433353084869634019119188981822632342069711837028803347250372246023938501770058024179892626304771800496438574092249784147657104392807211051486759489291115052347910563163127680458631814370389382331369730770181057287139458 (-4833092097687178170676089/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2970661198057461338373557587645535914628509239438803303646836062293858785457095413404553212543864524055909529118801432342912317210134824222909650728875130544448025854048860643247092256741527762263072755849038835091477545183962717640482654063157519 (-2424400624714158579434907/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312313807286975038105064523212680291154235684024174988724352358103671959963060147390596810235788844764894709665305437880072469433490074506538923900878119901456976803926682354547218631213942051369579450642934088132178510484053385442106073480204559 (-157182679064914624238157/41500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2534115070952691964063038244589616713626003660706216318174917166850243847684716277450072549225833051639087779597067427844032967688600020555918723035790043336767539649940684954386713864461020528386350485738451708385067157854673100990409841351045250 (-4839679896807379030359009/1286500000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3260410023685919466581402650795344429828094805777884775619019619483920994515950554103406505377355900236982718988897087305344208771739135270063551307425748737282932513926634396694013217272425154826897843676242975313443733070095394428287910629867786 (-603888477355252338446667/160812500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3260818908414698521820071972907822433873485602964838946961000659090726872892151277567468364472062853693990689569518220816824255834812396721393368186686791959360276603504569390548438404574686569481496477267660580528181247785945191721367629268087050 (-1207928405044024343634627/321625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3240243056831507770425164585788318551651641123393362521402164565923443704067104471638342137514834898465654697277937638102251087695671718504820188705218763456016253913660300397570092230454991144254008457313379948161638683829917028403675967819886865 (-4844442194041969889137863/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2874460555675460159560434984058846153200603976165327727602519596186982061204393269937540532094505288209069548588343005840173651651201070209380687153067972771126756604330751605850714233950102614944611838117763302707033492575138034007829158736728339 (-4869939191331886419003543/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2831273154587197458713285758284898170467009177742265757613785454546600380444853701048585760219038785413368836611446274017166548771089023514857697070339587664335515590401179054508950330519984355429723879013246192683353865643878105014560148515242259 (-2434115872109796520098789/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3034137726108300108905764566908216142171422375346393825271761803715608972349728190920439820827364599754561360312335458052842258488367047258339779961008137895311758802985109629508692858597296012993853063425561268851408321669661072673518455030165779 (-2419052234054829854070897/643250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2623516578649254000433258063294293572584935028888979286839798768677711183285123351019009076423043940251455111348775579776612914494891917538683743917856240846524468612959716132766050031606308567949929885729769949987787406928849229593277777987412246 (-1219134106349651716526181/321625000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267824100374272547399765814971069073495569765759023870020495875751887828035133223902199004697380099946849767317340971025691607460082417655360416485064818102928906866701456931372192838826243376795124162566671888305535268913052243056488315407864086 (-2421046722881068078655487/643250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2582135740627537144915716912389684230815503896577541974297998844188684790524809687058855274408434533926532291565152952605035465964093824740755367755532603083931216802764216063702949863834901498482937651267454740376129044678085442379881640607445120 (-4874969555545382625060189/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2349324334880429760355513279164564068542968355522242542406032283084595178713447316796421291461715388280517053272529310171540519920023265684228228087787054563139004258729980470135375450229682782977648876075245796025119664831964582764005584153178241 (-30437947545342401267133/8040625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2160331499462746817993603616422097753384965836020875613284086727918797467327129741497902963462499333330364777335872059824447405735136023232670380200068145366294858098104499122929277729696282224701933627073165109911177690472189471845339995390435458 (-601692863221519998543051/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2656436175200410895265005949682258614711809530803610905529338676478425656878480680476226168659211348434234084660984552838056719896176558574337297983981330043138820657681176360082416815084718165795238851565384178724855904302647568559392543835128079 (-121813013562643908410919/32162500000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290144080529493762751580443593607239701675678970854464381669782192944208527165586227678178385339042085753456438223030149013469979641714999377693091836755425940335800504621478969456189455367161233486517194902092236014849072420058056239446094987530 (-2437583022333896693416311/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2770156113862205842221806536034702718577168449523614726602732126940820958651637562454302966731136536216530786605237068826779504116082674743775103551603298852152475141446121608174029695560628051041780172314786331977668772605425204545849297238315138 (-19372349948726431562829/5146000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3258144357406897947457677639408570523087727068062499336300423456969343990337505931483831868148310110658786976619607786301481098129041111426414321425774106337218522118354461099599144732830217256948894308033814268685442864455156075032010016859377794 (-4827750488322016541485317/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250659511205989841504651119310434664385993833072977627015142069911293642060736713415935272300402283058783233368856244403844860537150763200933474328381022681991774856465752304705535145810461516780403690326128348313348199768499776030455680421576834 (-1205923694659312839540297/321625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3010141131027179627313352567487508772729504796198416699489071682454077438898642892638034517741461764980074909711005750021918678333051692783396853528394724640039405912667834185711387842256984268985680471157936967914944897733908210932252250466050338 (-4867424685182039074232811/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1954298370833319884722116495966675215332050138178752542508198137981235487518411987941766827246201319536697067163141969166126185969310463033836315253054770533806515250202551898414790767521761762191029661489173182613723333339705084140235941952553089 (-4802195434290170614593213/1286500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3254635314811595139892683199404721021962566240182444691899028622577357169688582039927550230204258808897917238376788216084438394646944285812040133033240557449891157035870151866345907492937269693369101886939234275088604668036130216596883613792772226 (-4836026195154312007524999/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595715777146450131396504182752167240698108734491148533950168169952916967677123205854591142949041458802995138558707017801539000151026219680206478850956519149919232683901646447928175488114958931213850873955117743235216006353934890924244050518241572 (-4843424659030563720745299/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2493448517930165814565530419077481080128852550208521111703267607204924083136175934677766644068924656082776188858767062301378895248841786303690070838236173779056014717628454841237073856039900145718861541979846456587001113640155062890221126044397697 (-1214710611138449724684543/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2264349008279936808612877943848973411915627193381562033023776628856126327209084286324654119166249588599891398068191871839142648366836799749809591047210953638242006297158639547920967833742018878914675563705353453408353637005840716121049996518695042 (-303915073546239404669607/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2008373102721524114985536878152816014200217631450311634299816674766657675622778317472461352366070840604857324406533402561305749020599986158806511576452642109417448365100528054361821501615973080077297635512947648373821969136098717908423638376894593 (-4799987857188455801182503/1286500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1713582242351484909786884615338087214130337972496849800155440108975897597835932149099969835563317461749421686888280380413521280212352892083297173682564567866878358947105060378429262905923242357859725685290099804668469927523262607833473510072701058 (-152261727298972541081043/40203125000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2198388566712055640686432904179155354740366022096269268296825745713118531710632809088235463110733268924099055315473582470730269051246264675563644843211209991619200826372108794007051300942222313033995906607785618248369830324832272814523470214615332 (-4874606168358517883776257/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589868721246136682416364380530468104514283030850177914191892319420920971025273174615347550584017165109836837654400933101676446243028533666604963419236192624771863763627588071557491534748392413679874040227702774206696547146472775263249220044386597 (-1215612148140893389707243/321625000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2283831800387830832533143741016998300095652436458570938022245180644428295691009200028859554743884240895418330510811218204615915259613775087659016925945964548207270243696282090349576691773257761486392096273430502628119456100287373202729391220875394 (-4860663532273486185444141/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1885659523311794704412519534751119719900344273392374715101525346817249051800858437751709380698024126379884857848346995508109497392887501363357852817828033938625437636186980934694451189890806542771792753938732296684813948425267792177143042882965633 (-484458444227182668763851/128650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1989434222634674672690785165305948805828633431540197499846924477146423250059940651635577937892465380809078683635901985296873788090149622470191497737325095051563091182513582427327443198407190419538693111769539716056138878278898001801904150447095938 (-4871975269353293015528919/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1106242244736214763991182426857391569443484525508199401724579727946679420990893702397111991231362280496862733498315119892376462187603679383594645184400809566329554584603378104476994640061500343846530557002915056061900129217979428138679122540167298 (-1198241551102285305541053/321625000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2708059760611247547378723457600111132470817210691747034999624648923606108789582350822859255663212816373593564919650300635605389376324416509198861802945735481829714210993477849301780025628794724409240569820645977835421666556812588330549691906384159 (-4837564511171548545451287/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2227717072834067313489713111008698439533580584321645162565686786064435102232235422835171221472560501981323268684029759005391633247035503855468408368270777424061281952344576222097762918537922425001946235958620992339993271991458113798560456772948098 (-2414214043413111536048283/643250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2474439858114153179059099928726602255452237082193033389368167237180387374442606669256800005555563191202293406506477566818240274755347887543692834790480232653229456301026428778273530799825239128196672107556016496867697818825374761549470195473916191 (-241055851701657341627079/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2475738688347338619697568581920542062474935993451880391911984488998800499803077455012065087163319598040251684878529270025381670009675611626448281202123279656065999174142277162537745162254960352891021159514147086738366011029988388479312212029853826 (-300845550763256726585289/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2717377633560981196619357830724320723236831715415238673525727752662321875742336775911731410963664875102577803571404574261371175083572934416315431501245651501546757123309560701556210349800806341758600638270997951728001526354104169271093478818443394 (-114652679921370446931009/32162500000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤684) (j : Fin n) :
    Fin 684 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough684 : ∀ j : Fin 44,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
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
  by_cases h684 : j.val<684
  · let offset : Fin 44 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough684 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 684 39 7 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291323094878339309951444554568245064897025936967698370576589288476960038763018404480696640922809540262556512575171601898966340638286023429171466901780764309132621489632033147213368823386829449181643512031782661595387915047500311657771519478485248 (-4876913133671105824233969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290196825565535177124645321827036835488070924352010241822317667790649612064062702854262970814518435543348216431665141244130195182708334771799865549375632513671330015922209897048807801851392279295492673125285945160824283421114219360975931089768704 (-304702767320156802044781/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3292068610148252448368410510740519791424884852485250817396621681826258613413994679624573853465946691975003828202525348794026072748550098853870635164489313251293922790844918343226995363708149123312747151974332143805308715129542878013415439520911616 (-304876115196739441441659/80406250000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 684 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3292019381447947667942330866851941132941145615777765936202517731847841157444780417834049012832784604913294265121433979296066418580001910646541429005613790281564671896718115113463178974067032588025705647529877554950125698773370942930287713663254656 (-243897237591928627268919/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290837892640621444339771012747078539431054033674454377861299672834329235890366869442231945554733282681411937617048818179651845283738954742448493165157340687251086555533101242515176892291438226401394701183298127899697318362555549441973152213438592 (-4876194110126283377174529/1286500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3281229856875331968154663008560883123094066906902951166343262390038577559679319836891092826161131729402747149354324304260970581623391818942572151874592119008613848940151281894287448421205533640668577206745104846449081437901693772214614961340436739 (-194478295885403156106993/51460000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 684 39 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3279287328826990710129228308593934737189674025080663616933744369388626487396370408825356639999918263750063549638153247820672843271043317535046884659881672322204787283505106036362939698124943609628500285083353979583260571894666802269455517222363394 (-4859079147902207233399251/1286500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 684 39 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 684 39 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290132489645030379942281151708236769949354139136366687967596076993356873600962852533502063317833759078512514028088384279048083614259463884985645851455498611920067418803296511663765732086602086355765883132513630591280342586670508857551086175481986 (-4875148909507174507599969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289932501305907132232998383815611401641358748763969983771624960693485040570496422310703922241603666080449384645313364253494468953074632909452865695909655858347846636051430325584343224526717908281936076643417116547382552080460185391104404586782850 (-2437426324183070766075303/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3278331875290167037759645290282278480793415447014727729885228879820146152779043139085879340547321466396630028219096364392359222786293500803913913630394599675699305144348137440148523154199887372223319880694417204498108397789388684855342788391678082 (-4857663305536241832635013/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275498516141751891686431709899645272456714631382711003408442615353141200491876909469345127542237677512790520142089648661008738450425819300329788411600252538419455029409938144789645966363053572885623429782016709641244955567538444334790787858763906 (-4853465091316110409655769/1286500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3286749097446697277008641365743673581257142688405252868854447484439544750852566312275672879071077194953306775440474275617105778242557080634348399433302027342844717475098485682810728012930838661489747528372640987859726084628509096142474884067250437 (-2435067795105877681776573/643250000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 684 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3281555052813592119740963485138573773236872643614572037732075694240741311494239314963683854411569714866209513538072439394842669530543590532201358527187407475182163444392772977246158488529498809270494830881008809610085211164960438007347413887373573 (-151951226226325728377409/40203125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270765528240976248003997742743672066591744388751417891123607788321837297119707188072811680153500716590220515497730486140897172815713186603876794892051148270939120124271099289452476902035915404049022820641202302351753001857057146685016148591661317 (-4846451950619327750266107/1286500000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 684 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3291694888776834824131528344145238831765511608000615710163135175950252718972299809627099152761874639204592846694623947034295954857377557834439826030321036064713128152533201501778458770160710153133585184702524201215450222350211487698339125763670144 (-4877464198844337067739439/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289814118002791730687479607396624728310615809694331087876310790393095842285209708340487010768473314270029444626178022828564939641373782439025644916448737796846458623160254767432462637073788054658778493540518741803025300942282193071829647091454214 (-4874677177171294272482409/1286500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3278704789206712515813585396381173239572991846807392059806713823950309014738672663817588930219908944955154886526164330358964817095895529339792452558015025431584705621598067266653063395984635178426509159379885186611838440371027831095308263127470343 (-1214553973102262364095517/321625000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 684 39 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3284660211690940837057410728552093892947320906319470511896704807064744217650810139785037115956136141654842323827877168135045260157625891067482184093237191261558889129306425839315767169531772013050306808353218141913245876236596364714352774218109191 (-1216760086302232716720633/321625000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 684 39 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 684 39 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279997915161925901061229107384661994731631236333880933904012023619779924035996210716156848304942132881890999093228237540287351366071542345397431936563416306770824822467668381778262834831116309330903321565541532590661911353217383687682373195321474 (-4860132059893474365195327/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3276552296844529209406490574946044010163153258376652136317354842014472929350343239289909878883311959689799132200874844159474698980180699783047533122856325618184974441600468990344175774762808814256482361663866626252578529412276539090554972529139842 (-1213756628498765176059687/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245290118630844729291494940035409779166445278160447534394748254489097939382581731068737313766461861297989303081547888084408069423032291519524396513061768957819502107311855568909700196315590020555354913715459124385191603237673298934139775706108034 (-2404351881663067666181343/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3255953732337177221494848593498425498556863287803085301554191399341488468088748815671783001866761714855754288243734580637914454959526933924130373320656517555153144115110346955383494157541785460313196075168168110890762038438351652663009973983138057 (-192980183855929363580277/51460000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 684 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3286395848963342938641853829980071582139488306784357183355312354734124854306051624461441329829981919105979148514321471714864706511986245735552743640266266825184726172250225882835125331673608638263127497228567191258500789842840918200979299405549834 (-2434806125645457374513937/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3050849254952185743338229313528142511578639376828494235352256115752742385035866745526531880242797704449934942531753807214712518487039979109074425120846282023242663472698339198306224864173307799821641432268962401888959203903673711105908821892944138 (-120976545502722680308731/32162500000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 684 39 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3291024883560987090392331295136134785002040951675541410851028461185980485805180346745207098363084540643198385789977801510487924510593619589096668474084318127929830132907583683353543798262833033196375135953503121592734284578531147761034582464286986 (-4876471421790660229435077/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3283375420753768276930024170680987170640288533813582178055558120862387712601565099345973101134603035942059536740693649983752535587062819736128749668155860444040524639414250358398875087056477321865886838714825531692240770454423134742421579189080330 (-152035519692564261638511/40203125000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 684 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3265245975106434332647709054933283144758332650949738409157591361960637414797281971256240067264848501052939223318506261932323566263647280204367720841837425299856902398079830628879109034601255052499534463049203094560991360927537697308073948778680449 (-4838273313842870833283517/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287277198980394997935987578451703476366332886364955695811759181950839615200787048804218487866891055592660703281491627115900610917696575250014781764939027452603875724849322138609703510880315949680913117158413890602359061502448468117482506651705619 (-7793468906104415440281/2058400000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2900417208389739740039721588689545812956566738806547708086541414961942550800018543452467547831423077977540234917658313216063145642368146565384148167590772621391277631888686263103619691553703057353717762551576241560880080448383664275031130887905556 (-4850224704082566491351079/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3186977030068741977285777589080286424341837205626092076176906506431997219115977427044767492180188683509917437800696814890341970014668917206832050399254765741813181668250024497493545618993072923298279400253874522440798527662401678153100798808645907 (-304719752961671997494919/80406250000000000000000:ℚ) true))))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 684 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3288549357155849109089151661612313501816564920669062746153557072119600802102287423782579824019449011184401991562570154587751599757813811115496793925281207641216124944738579751189011886951354097975371422236411318851630191175300027325892629794541846 (-4872803120056713528537543/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3251594908605652666624702996389060258788783272298265401125819984894734708455200657645828936332338398367916145000518614002573853484301255852739926403534116548340589603035333654999109363461755830551214192555824592821217205880772923390102666418430083 (-485150687559544561561389/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195597157820709784104406867590184102074864940036274664636759735510322694901267220623441953290135797829251119711611087270270038125961790658630888368779504672737302879849885041039229386298535643470598109808674499526515389772386799505725018836828432 (-4874078016010262700770541/1286500000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 684 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3288069234069750262008221492691968401085859271805402313802400910600092209185273649026755492054560428679431690298322800457367767753322308508162108759894014283923244552753894925694550607714191578834722604997583667251390115975733807568247513116406030 (-4872091705228951213595487/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250217729202880163954101921802891147730050194407142853193980249796672413846510620159478088083865011184226809776297456238274662698408341760716436238932435040766217487032511008707118311220678346955029136761674771181042517885780321746771442723721344 (-4855162565496237919931889/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1566041040515005222953436842366119208656423603738686937317162717241764682436154059982175928315649348881486180682592739114132071180376882038940277283970049094667028249967546980275067796962342190122059407788603486774926499837690272508845966794154114 (-4863375794415306182558871/1286500000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 684 39 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3276288858180568025404957561186734556159305066465405145850118719096464334828663108950398081580946328162248084503494852044464643035964706742562180451709532964207491307216909472791056737682770814347058718895456374931039499779075107296260237901582618 (-4854636184437835919537073/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2936713633312522797901479169675398970057185564377818295713266540875392933415327276968269334236348207223426936762452463564060710468632334669974295353084095641306817995246846150946686919737769193779960947322112557231563690549196280439677836288864539 (-2438621569826619128056317/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3272531327859914341025457137280950716841373795360261680003346034048513639936460842389610164002181605902656392676481046398244290142313725067610652881169638438209513838210792759006260969760700139384976956016543409232140868991794283560414558258499714 (-969813694437595583547261/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2313049372629102286180155757054822846946916638224466597021153306077009096297680131541282478351423791502659098556205057563598853866798984033906291576576589234959518442640308410561979973035180123395530998681376265351505141602503994862585518374121601 (-4854538393134617189292003/1286500000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 684 39 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266817881368191570064281580431885260929364387695296153238337431916374899706154810528263444758159857006079128407952324689581223413302666903457652872945778760142888452386026100700684626821342539580093376964004883893318550437656381585413026252497027 (-4843016740571563359659151/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2259474064603147951615031537878270709439103841675940726215224029662687473124946248939496353384961928975468839294306442632276238786955986403750299603288359852413594185660764288890152939571393518862466293840456854697464561364806558060295372372398366 (-2431512820994163018112251/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2104439915970102481062493712206461547865580744816080861491274776460234923042607854883492320794863673081144061323297291329772473967051898312883168536513552063304505981702514093848263001220133941262896994533181876921701315073825215007856560693109016 (-4757993098760477548377/1256347656250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1226266634762709055105612368823890522229952962208090591594239893941720608004648916048628115705465707888551787696162386109671024626705139466850157205308863768838371347317064158707619202943557130369443090875740221470274412125700648885589192486666521 (-4859992156483522185827559/1286500000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 684 39 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2997932621726929708298695889497465884777032905737547420255170008524386894876963264180356530388375539224508602249427180257812642780266191832873177857411529947029581150001837945884058579520706687975902764084231035394708684993120273005057407119417626 (-4843139739849892274752743/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886046684899803554832454673589064804464619561929410600573938332694194895241651673918774724158824688111544215707614674935933357792033790957743920795853223382947243964559216747382079430738809070649312895960085692531723871532610118569064351864557850 (-2434332309273329930527077/643250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2180630107508345167289618988582790571356505170207232470846704662002035763444062620480522264123451808375537777365129972383187855398797719457034882859562407975106331335066882641459214794097145365857188588632890129461181324242211900199857265603891483 (-4831937149585814055106659/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1307945227305564724014972860774806855020342643040573888893224796661192970699545804143699422706932967410198982597100226856286651388734041705593691723264466248684655402955168636617158696778951043311222997454908445911681802767580624711456491079090459 (-4834468912765041125497587/1286500000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 684 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2417529943792337320041113259106131211857814033450722223544520298899517205513809063682998683997004528516793449146622877040442108952353669539080315997745126603387789805864266144587090974088036665794284666363609540204845672211298201459942059827200282 (-4877518539383042277987699/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1638715834006688415739157996414179173561603206397693341117382375983016411311671057203882916551651240595061424895449699346146546285773063285417658284461035300679612800930083314458385459671536632328155730002998153660048789001697881729431515596279938 (-4860622820678255041971441/1286500000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 684 39 7 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree27 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree26 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 2771771440358570820667173311511167302158969859239177428700647907185421247466372885942593652665831196402547424159682977748842402705357849759584347573979348183774815282662880600612312907643222456390013237434174294158589153686932555300272095043522826 (-1214624962712984645258283/321625000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 684 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3266593148444258835916431138535559999657282836148571384268883610867486108973249106423384446147295060313825186541990824581568051656148588530167249469075938721875687406340306751306165739583688699050895787065236191736942511346371614224517388757209354 (-4840269493689803544413103/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3234849440610181173345227631821027311195508975945000768090095422002596700141948817794145945607576835749407837634914783811370449221051862867274285701163370246759741910212857810005955590356454513782944466432422155340009195117574588962704797983650065 (-4834190696643465542924157/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3211532253687135387008757573305331014451469547072728305620346921583657502596778477542331829190209505210271457023741455250346486119222892216045745823147717978011772190036419805984051616040274670209573716618715101897857096584623222992026799629426964 (-4873487727064386030456843/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2995281512957369781990136032033309566241651011587181649485618305941315975444075023523188999373294771219123325561987624081752854025015460854851068317653410728860251295045283226706863263117368396473215569118112159393362793877812705596122638431854867 (-974988534407546389685253/257300000000000000000000:ℚ) true))))

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 2323326345686052698966926975571572467968327105652307975912812398927224157969081352133294213628255203987906549954277343137323713048591929097715966285922199540164878141502471463317654805205392661518007737609384336403295087207775232142443890503827734 (-4867350290880463416896769/1286500000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 684 39 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3249120762687877985435819354493643879295803356943876500521100161785719362839164333137158003798973338218220204515427564848501598200314421802286781707998731525063838785888437667756687642419308739489608655853593882318585997629733538651420608072089870 (-2407189913653578699937059/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3125877805444812554782204020797061019522226795127248693437676577645944775457901846290518817629927377149812154214386512893648095735921700421086669047236524565460078462513214371174121185688851601694480150686916952363585320893364901773843701642096910 (-4874534677173990197747991/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290507096612115286569609684970243899897426243218315772991933948599989072768020216186189426294153273076628697481564160476422356985478425595478167235163379669314473499058577849503266873943681730581695828506755857156260832863074521560269454490947714 (-4875703922741449100432433/1286500000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 684 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3173426114019110138969251503835264710065828203206677962522341055279567563292825444605146730136563138959261075363182459035685716840274997607188038987752954237724396145087931034775766859387366990410611067793673120240050091148622192281977187017146647 (-4867564967476084831610163/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220412486095849236596735880583462519869445644046421300228588059470405781214807874089259102746955998051393520909363226877011043631090549652954926858962677574624308194703533942014439663372059766533067992299151127405307336118047356627038959128318232 (-4840510019408609882941689/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1842498846375126103131978637433353084869634019119188981822632342069711837028803347250372246023938501770058024179892626304771800496438574092249784147657104392807211051486759489291115052347910563163127680458631814370389382331369730770181057287139458 (-4833092097687178170676089/1286500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 684 39 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2970661198057461338373557587645535914628509239438803303646836062293858785457095413404553212543864524055909529118801432342912317210134824222909650728875130544448025854048860643247092256741527762263072755849038835091477545183962717640482654063157519 (-2424400624714158579434907/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312313807286975038105064523212680291154235684024174988724352358103671959963060147390596810235788844764894709665305437880072469433490074506538923900878119901456976803926682354547218631213942051369579450642934088132178510484053385442106073480204559 (-157182679064914624238157/41500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2534115070952691964063038244589616713626003660706216318174917166850243847684716277450072549225833051639087779597067427844032967688600020555918723035790043336767539649940684954386713864461020528386350485738451708385067157854673100990409841351045250 (-4839679896807379030359009/1286500000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree41 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 684 39 7 :=
  .split 2 true packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3260410023685919466581402650795344429828094805777884775619019619483920994515950554103406505377355900236982718988897087305344208771739135270063551307425748737282932513926634396694013217272425154826897843676242975313443733070095394428287910629867786 (-603888477355252338446667/160812500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3260818908414698521820071972907822433873485602964838946961000659090726872892151277567468364472062853693990689569518220816824255834812396721393368186686791959360276603504569390548438404574686569481496477267660580528181247785945191721367629268087050 (-1207928405044024343634627/321625000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 684 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3240243056831507770425164585788318551651641123393362521402164565923443704067104471638342137514834898465654697277937638102251087695671718504820188705218763456016253913660300397570092230454991144254008457313379948161638683829917028403675967819886865 (-4844442194041969889137863/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2874460555675460159560434984058846153200603976165327727602519596186982061204393269937540532094505288209069548588343005840173651651201070209380687153067972771126756604330751605850714233950102614944611838117763302707033492575138034007829158736728339 (-4869939191331886419003543/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2831273154587197458713285758284898170467009177742265757613785454546600380444853701048585760219038785413368836611446274017166548771089023514857697070339587664335515590401179054508950330519984355429723879013246192683353865643878105014560148515242259 (-2434115872109796520098789/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3034137726108300108905764566908216142171422375346393825271761803715608972349728190920439820827364599754561360312335458052842258488367047258339779961008137895311758802985109629508692858597296012993853063425561268851408321669661072673518455030165779 (-2419052234054829854070897/643250000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 2623516578649254000433258063294293572584935028888979286839798768677711183285123351019009076423043940251455111348775579776612914494891917538683743917856240846524468612959716132766050031606308567949929885729769949987787406928849229593277777987412246 (-1219134106349651716526181/321625000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3267824100374272547399765814971069073495569765759023870020495875751887828035133223902199004697380099946849767317340971025691607460082417655360416485064818102928906866701456931372192838826243376795124162566671888305535268913052243056488315407864086 (-2421046722881068078655487/643250000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 684 39 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2582135740627537144915716912389684230815503896577541974297998844188684790524809687058855274408434533926532291565152952605035465964093824740755367755532603083931216802764216063702949863834901498482937651267454740376129044678085442379881640607445120 (-4874969555545382625060189/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2349324334880429760355513279164564068542968355522242542406032283084595178713447316796421291461715388280517053272529310171540519920023265684228228087787054563139004258729980470135375450229682782977648876075245796025119664831964582764005584153178241 (-30437947545342401267133/8040625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2160331499462746817993603616422097753384965836020875613284086727918797467327129741497902963462499333330364777335872059824447405735136023232670380200068145366294858098104499122929277729696282224701933627073165109911177690472189471845339995390435458 (-601692863221519998543051/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2656436175200410895265005949682258614711809530803610905529338676478425656878480680476226168659211348434234084660984552838056719896176558574337297983981330043138820657681176360082416815084718165795238851565384178724855904302647568559392543835128079 (-121813013562643908410919/32162500000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree56 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree55 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 684 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3290144080529493762751580443593607239701675678970854464381669782192944208527165586227678178385339042085753456438223030149013469979641714999377693091836755425940335800504621478969456189455367161233486517194902092236014849072420058056239446094987530 (-2437583022333896693416311/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2770156113862205842221806536034702718577168449523614726602732126940820958651637562454302966731136536216530786605237068826779504116082674743775103551603298852152475141446121608174029695560628051041780172314786331977668772605425204545849297238315138 (-19372349948726431562829/5146000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 684 39 7 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 684 39 7 :=
  .split 1 true packedTree50 packedTree63

private theorem packedTree64OK : packedTree64.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 684 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3258144357406897947457677639408570523087727068062499336300423456969343990337505931483831868148310110658786976619607786301481098129041111426414321425774106337218522118354461099599144732830217256948894308033814268685442864455156075032010016859377794 (-4827750488322016541485317/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250659511205989841504651119310434664385993833072977627015142069911293642060736713415935272300402283058783233368856244403844860537150763200933474328381022681991774856465752304705535145810461516780403690326128348313348199768499776030455680421576834 (-1205923694659312839540297/321625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3010141131027179627313352567487508772729504796198416699489071682454077438898642892638034517741461764980074909711005750021918678333051692783396853528394724640039405912667834185711387842256984268985680471157936967914944897733908210932252250466050338 (-4867424685182039074232811/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1954298370833319884722116495966675215332050138178752542508198137981235487518411987941766827246201319536697067163141969166126185969310463033836315253054770533806515250202551898414790767521761762191029661489173182613723333339705084140235941952553089 (-4802195434290170614593213/1286500000000000000000000:ℚ) true))))

private theorem packedTree65OK : packedTree65.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 3254635314811595139892683199404721021962566240182444691899028622577357169688582039927550230204258808897917238376788216084438394646944285812040133033240557449891157035870151866345907492937269693369101886939234275088604668036130216596883613792772226 (-4836026195154312007524999/1286500000000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 684 39 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595715777146450131396504182752167240698108734491148533950168169952916967677123205854591142949041458802995138558707017801539000151026219680206478850956519149919232683901646447928175488114958931213850873955117743235216006353934890924244050518241572 (-4843424659030563720745299/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2493448517930165814565530419077481080128852550208521111703267607204924083136175934677766644068924656082776188858767062301378895248841786303690070838236173779056014717628454841237073856039900145718861541979846456587001113640155062890221126044397697 (-1214710611138449724684543/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2264349008279936808612877943848973411915627193381562033023776628856126327209084286324654119166249588599891398068191871839142648366836799749809591047210953638242006297158639547920967833742018878914675563705353453408353637005840716121049996518695042 (-303915073546239404669607/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2008373102721524114985536878152816014200217631450311634299816674766657675622778317472461352366070840604857324406533402561305749020599986158806511576452642109417448365100528054361821501615973080077297635512947648373821969136098717908423638376894593 (-4799987857188455801182503/1286500000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 1713582242351484909786884615338087214130337972496849800155440108975897597835932149099969835563317461749421686888280380413521280212352892083297173682564567866878358947105060378429262905923242357859725685290099804668469927523262607833473510072701058 (-152261727298972541081043/40203125000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 684 39 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2198388566712055640686432904179155354740366022096269268296825745713118531710632809088235463110733268924099055315473582470730269051246264675563644843211209991619200826372108794007051300942222313033995906607785618248369830324832272814523470214615332 (-4874606168358517883776257/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589868721246136682416364380530468104514283030850177914191892319420920971025273174615347550584017165109836837654400933101676446243028533666604963419236192624771863763627588071557491534748392413679874040227702774206696547146472775263249220044386597 (-1215612148140893389707243/321625000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2283831800387830832533143741016998300095652436458570938022245180644428295691009200028859554743884240895418330510811218204615915259613775087659016925945964548207270243696282090349576691773257761486392096273430502628119456100287373202729391220875394 (-4860663532273486185444141/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1885659523311794704412519534751119719900344273392374715101525346817249051800858437751709380698024126379884857848346995508109497392887501363357852817828033938625437636186980934694451189890806542771792753938732296684813948425267792177143042882965633 (-484458444227182668763851/128650000000000000000000:ℚ) true)))

private theorem packedTree70OK : packedTree70.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 1989434222634674672690785165305948805828633431540197499846924477146423250059940651635577937892465380809078683635901985296873788090149622470191497737325095051563091182513582427327443198407190419538693111769539716056138878278898001801904150447095938 (-4871975269353293015528919/1286500000000000000000000:ℚ) true)

private theorem packedTree71OK : packedTree71.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 684 39 7 :=
  .split 1 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 684 39 7 :=
  .leaf (decodeClippedLeaf 16 1106242244736214763991182426857391569443484525508199401724579727946679420990893702397111991231362280496862733498315119892376462187603679383594645184400809566329554584603378104476994640061500343846530557002915056061900129217979428138679122540167298 (-1198241551102285305541053/321625000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 684 39 7 :=
  .split 0 false packedTree69 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 684 39 7 :=
  .split 2 false packedTree68 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 684 39 7 :=
  .split 1 false packedTree65 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 684 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2708059760611247547378723457600111132470817210691747034999624648923606108789582350822859255663212816373593564919650300635605389376324416509198861802945735481829714210993477849301780025628794724409240569820645977835421666556812588330549691906384159 (-4837564511171548545451287/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2227717072834067313489713111008698439533580584321645162565686786064435102232235422835171221472560501981323268684029759005391633247035503855468408368270777424061281952344576222097762918537922425001946235958620992339993271991458113798560456772948098 (-2414214043413111536048283/643250000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 684 39 7 :=
  .split 2 true packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 684 39 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2474439858114153179059099928726602255452237082193033389368167237180387374442606669256800005555563191202293406506477566818240274755347887543692834790480232653229456301026428778273530799825239128196672107556016496867697818825374761549470195473916191 (-241055851701657341627079/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2475738688347338619697568581920542062474935993451880391911984488998800499803077455012065087163319598040251684878529270025381670009675611626448281202123279656065999174142277162537745162254960352891021159514147086738366011029988388479312212029853826 (-300845550763256726585289/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2717377633560981196619357830724320723236831715415238673525727752662321875742336775911731410963664875102577803571404574261371175083572934416315431501245651501546757123309560701556210349800806341758600638270997951728001526354104169271093478818443394 (-114652679921370446931009/32162500000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 684 39 7 :=
  .split 1 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 684 39 7 :=
  .split 0 true packedTree64 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Clipped331B2S2Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (249/80:ℚ) (499/160:ℚ) (499/339:ℚ) supportGrid310SharedP499D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP499D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B2S2Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(249/80:ℚ), (499/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient17 (291254637/257300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (200163/1000000 : ℝ) t a b) :
      (receiver310Rule a b 0 2 1).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 2 1).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 1 2= -(-((1:ℝ)*P 1 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 2 2=(1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B2S2Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-702237/10000000:ℚ),(-4294783/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-702237/10000000:ℚ),(-4294783/5000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (4294783/5000000:ℚ) (702237/10000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell17Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-765093/5000000:ℚ),(-7644697/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-765093/5000000:ℚ),(-7644697/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7644697/10000000:ℚ) (765093/5000000:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell17Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-96779/312500:ℚ),(-6308043/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-96779/312500:ℚ),(-6308043/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6308043/10000000:ℚ) (96779/312500:ℚ) 0 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell17Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩

private theorem physical310Clipped331B2S2Grouped4Support16Ordered (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((3084356037/1286500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B2S2Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 1 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 2 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B2S2Grouped4Support16Ordered

#print axioms solution
