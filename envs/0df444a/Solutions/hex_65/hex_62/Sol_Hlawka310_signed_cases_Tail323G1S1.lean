-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G1S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:49:01.501046+00:00
-- url     : https://prove2.me/submissions/854cb68d-1efe-4c84-a00a-e722bab378a4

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

private def supportWords : Array ℕ := #[847924603118780313097388065927102573605092777219591331930728750136022834958803463149112302964919734005561973347983688894065752631539306699250805633700860455935845353939562886058109900514313302205908269338826571417880138189358279913745794761650963551497350122281227331575469087844358757445097389025375807091348858510522415149816749708392235903703113534994273348634405366032895869462815387654720804946673093828986113,
  995827465582510229036559406763547555260219164288297139938729353247971934918663086724272944449545935896363691166757796126627814990436879111564113072482027240900477520232798880053372139701471510946180292261921373891942494357641339354119991887567716091284543394194188994859821765649107243163235086443825168705919490132131644437808258464062731155202826870570804434348281413884155463295712396850242537035483200332588286,
  1015838832534642285910897515389417507016742525898650885795070975080836250780319351867125912553326109866015422791647944951108246154967977280762864707179875708152578733474709265213318683778127946603119749461903792007011890932008438107644211204971392597952252388947201841151939265707566422783719478389770790601404082098796283290601752994497500789013853882014719424421540373386801957654385641119780738382981989070597581,
  959693122358697202133339781976672861354197334421481112203316693091590966794592976039511353608559928522949898834547962258155412086279096477768766368079477954611292449498888478345494508091554457263398821483516768702112586036274444222276634304103598209244597946858310755828426174344254356459482899593931212468202665486878728796876088018102603243897277651834006921787457360646131576054002274887625396048990411479070181,
  942205654402994747495021240220544280616207189316706121996926052669711744300969577376543095193243713297880507256473083145820900699945570367722792420670354638081466208448783350250660868700285796768157871898017097854090286949768529788940521734390743384577200890805266277737814198078602554377355869633565020106941119664354818317601274584273176716778270101926939382526712697291028997982653539925161047965046172252196005,
  790059076376495243034818193452998444902273972811575604304151183309313101094745061782850875480078943579285606521449805425494310476910060738932469295890337891408733892473451799780609399880832692141610273029855149739917541022488895561780794923297519158866429568095608588943873441253393900107979424092880785450210673171468920837265850875914155433377094703007442785748190293898622432799042339119859651203066842553563073,
  1084726272859394605365028576275260967464967831303689985535322930312144473773621229806084927949763579301151290851207239369669109158644036674190693512018191501463442931358923572545104316196254636553738124665520202517985977601929076870950850846394774998167791685836380897332527175479176088577518152135553439699284601977207986084988628332639220266699439363267831772835717910377508798447986812004245651334417797454214185,
  612807735192452266024604609124425680128732886058602498991449613057464485180459634848865768538056056670651346558136204225506950410606147255163327332264257694192705552213154841652707761748076691784811861918257240369181784683784528872912421274101349751922532736915604542228158759514273803951097492316346361732874562252388499545484778576854856304625905098961563674614793885702708479013798427902418277478358955662548983,
  970197670200569683920778023002221371376615507494263730220225879728281090398690950799866040399839758623681244086439956693157833493418492872120118788132917882115482366461749976699964325682053217161279039518739979255324624328738342399106886722386923131095336616514514214301628362446739782576850732656788118156513913129031696293980084369364995435384185744800687059149892649430704761353855215070585644181953483342447540,
  702474757062745078952088034827576939771463487802276008042073276938697503082345826079439420331088044944289192401769011667495197859855865942702892757338786678657800530039193398870936332165993312114529982860067086364688131192853689100486271712372482442493008292659806807219968738478624585842873166396714191063516023162109619420441020254182531891860764466855748435126548296379918807634226054092066224738156272391210631,
  1050697057633573799050876254507708011002872909389963829574638852238653680614911226677456256482523294379511771626878447383369541988999514934591729306128488615387674206885689925067661228557160885131186480838813957037292672621915222833159435431743439832424082814057474549379728671655737253534445624303718653055237374325638465222591609004318033705312591607110287284823940846282498343866440616669354440437705283489839323,
  1130508298931692131412099387561375090085723958848414224297852335259254169094313461376177549799062874429208136105489528147225811934399259843677852852093589130351845277888540859792614351150197731973461071390337081649084553378121704248303024692758468008053432915984992383170462262239332312900915155961087568300187638721718030587733140707206624856516486269187181102983087907930582181731032758336320633701547810249317162,
  1186228934421850680229754235831674317860357108565729597009016878904505442346183483055891898944614417639780593644059028135838510719876405127335333381258745222626424636807877575009593629726967346387991749293209904917151595525554864423008427419914530656076234149015698945641563503645023310407526832867296476839766662521716871977244985234477145053564998105404371845936088307334203091284414484228560106833190616873580403,
  1070648557787777975916896549410870662397715606326304274149440809197364998416492308603918643776251940757959707972175509384251351804695608727236999651332728221402991373573474123668441407783148044016626734512791638860803562069912761044949183805130892569692296840573501107773456057403314135041939540927969419542209803164539501578376544636203528459022343619581309754248097160997820149571833185254394863474204859972988164,
  938420548436065569490403902763982564785410091814219775282726966412604162598097459775359039496130678192078399869650889838318408178609823218650650035191114251326639218817394541532873832311401631830083333320820577785757025140797448400186119989206007050549900102965183313856748753062579268132855625539042368669948478953582474525566496112062980296690908967989827045424551656314145216774828279259086059418966465414229967,
  694396550335818743516106497600733882203543008685961737309999155153614342823614709874404109541811855023370678338459528928720811496196583337228794999165897369474488195525284643250482502694487266481706262723928725482792918852108067997771414890270161951543545845963582077510602116439795703269010520511321557328628578003130266721620751370752049962291733184739648097982858865696291148109641602245652333203276079584597232,
  1163987267501578833356292377992191643270679810456024065580513073603293904928370931382180879994918357535699426054149331406831330068317333431401937893813896431409290223376857314328162146674557773711180137140660146999100497778723784192936217775975606562601081090863182914000219104916267710069635095648960064020169991992433295557936661512734310750712363147641694479563311391645661378210884450102943747513035197286456019,
  1181755313384502860568265375668530290927936903436614745215863087513108402184997579457151611425537217571755261022592512493873603055217337080696879444571665945284870591545673145420567086692614249136921138766450600591917471531676107144200388382237793750562736902502871935215318537726542449718950317757951630273720886850585897320142095003339365700392966592818594617445452964697672085818658101524982234908344096205264766,
  663252049140205501903725828219496688835309453756846023967733920650816771560848957118048142686639585966388233726025630148928478931577463911988896503587728073876754942184136867207570550808828453343442161635753217098790399673515264191937339247425321210250844227351791854324852662730897141364209300151471329641779188004008922384507188961962850493391926022443717216238233073993687737588995146501017993850204220592187642,
  1048570277487438308468661164020838466150345735714714529045108805239173714206477330889842142492985808349833885038604561105518449381592568532328001740430173414322057222389915989910143095912048073027144137767712145554389527882651329225580220566418787948454110159691602154173757731293525118833619310374195541823279940604687659829567276797707178325439270234303857668242842225008392443364391381195286376001981957450061679,
  614437754664111779161978496336387322026385069049457482990848592567890273701782749143310750718948096141365335122955797524501496840484265748398751643012562912205081297915678369431527089799314187212535433340183302627571876630832738920082193281110617802761642699044371371503798309490980236882044771322209598281512624729356344287834291255557050192023833070841981517247489539826720115646187853837447261128509159543576905,
  620088808414758420578326394899528531900904527874568247996236873013990560477245800374313715219323733549457319390205642524514762755547192688148931530416790853548092626902600159818054703969994520191835622763241257176622975630654381326998712683037010739683269641697074853947811078642857698637680432037852325795987714550174054839254081879303854107478562957535113312294746652994410465897467677405644370429961713268927699,
  688820843642314069526652936534919859333538933862189625870902558859519215016257626784610114756770920149547677186061789877258943516295543084074686922535477838782412378042520662540950977729186223267861829294752718862910057426434777577333603997283868934146778801887046781863441627737365003056232120942858155179449430264236486588257079669086481830994902778407059593946958709237825301134203507121047256937908870811012335,
  1204549628820411545760675025686588605024820407763211639376311061915865033342789105172108290669722688754153088756774118449082035026338422775283512392440525589060009482335743526512067769450710163714713710931154359710940897886529209492080561450986852649973600960077003734321730146673086243334508083565238169189488240973273197166475297428329206193794207035395990339317828869968646138406272579039922511790777950489752781,
  1206065331079349028162953388838403505406818778272300082004495054364330370030777915935926012208831880045879317670904905926913673847529307473683072368967263042458379646448922568829708606015285992854587311253302491563286154246891888394627769545303341408051969118975051111956507699204596945456627331434689922132286775652240816951794003310076819051373938056875728648949633491523439949578879885434052617766991578930411345,
  1186594690198521719079067964293003021632192946455038891081865265287284858745695663260843973246978757590615696062617643721960294494228011268437551558137092917056881648585497284844596950607849561788706318783873962115223502370632534929252465250558052560151253500061256980604134814705428339270385613343420451766223213590381937277406645561374228224937720292462103721193395015539167913214470271199633811859141796151628203,
  813440047927574697727234634485226234119840101182542736118976801720266685467473886717906420135716225470845402602280909601179916862575781337720304819038984248483027916889524775102478884290948062148538181043751223372667796887980684872731783359277091527280372989310414497208740610151702122412068312935084486785856397647240516674087463575841195035800107571015589941070365417469536655841264068687847176997658226623073891,
  1069091488469737139227117140291558497772461380297203403414810863803638690666355853384298033742331963910843723866390529703935471695567285083903150293129692168515297887276690822201452809207093145472852410020494066262429606952398998251886175631765876646862726842498591135235929398810894498112586788719003570207910471590715171266663354440395622864998422580378138841342943601589919801452521095655068698757067885557298755,
  846606558037047354153331321155059792754969307809671255077392213005481525954601317950450125432215595336461141890596671463002333247758256917338503592214483845496967310416073888630466944851601707667273615586541667467933494857047382771840140192512073241866673796107325404930260668854043976172373137380395065757003839075824683334477933987507430064140060153640226220307109045677276127986692003762843596517086858769340303,
  1191165647284468038732363221239991082219313012161430409101088021691824419828428357243870500537741105409509014044952934193326613677036566475077023247579090560902572969240151063975610153317139679438210912699168537543350533981411314310995690932731877637799146384181174424950310534422429297438759014867567499386685115626152398324767915142883239832137713400608779999404125477068770307060534972713371653494093891302306090,
  759503080147673074896334502410741724408547223880769244832768485621408844679730307702047421059519901152055333922540910486259334819970770934705884504484285981727679979789864485499923239714479007849933838561360498878664911569077277180966853897838780084180269736752293475855501122335596898768892144621675119200164828418491505716516934332488772483711841769627072051977406112128845199035151976097336134041278756009870243,
  1014360537925927492480596280956422205975982530652096372886670490976053193023284422254633942105643904021853883139817580198681894648263631855529815586213950436926435669369210881100454782976121381912754235554090901460956351425262950245274944739018829168776775440186341767899328449667037958359914634711856312916296730754300405647218252879143732648906453720127603354058079251131990572731781622108193809205198844235029115,
  677514681450047908674710906778859001635023163217703196229037821334605966702347642542325441168325872454856598965293059223982019522641831998485186748350084967412175268102423144923860633032953774722711919018661531278838182262474477039412407032772660433739710673888130259104233961272788679636690232433174847474716430413552166772907501817844858080714717508156737819617903434555956137466541512823670657269505492644771150,
  1187511400837751678841874297409250379242633647324965609071963989124342206365697390278333856444993094553628687500565367633947446826799210308103218557038979375147598072919687209618711162056381877849651929571724379534039550520128315706537543617904095895666865841197309120252927225994529998091952945879410587903305527003079870119999396593475569087581998628755109167009396775322547041433932711241946745244399483008719971,
  858329599116358004273197405824352160598961298189574908585301476143760449596484228702722726143723467327141716746568958208862862152834269550361586570050268859579130274942815968710280680167941720683589247438683331915207651424467568415292677939461053192520472150789368323797961355882079793417686315821444076264583164189126574375357507146095179994469437270012022299758539203639894131323668932806791738059559430060730134,
  118419345946454983943688773471936630088959330817174946745981140064825640426955541223967250744448189322952041205431114603026182663807459311552419212945253508779086580345717510643743299733621171214160327925349702112503226996436383709225999102689300111029405954416632761666161817583180765339653846524748944299352485192441532959469102182762818027007662306676580988269]

private def model : ClippedChartReplay 128 574 43 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3309643751048921381769121759846581574006985335971062613565305915173365092115623768801768828488416955717141971517707420737107485963508344816390820747435475886071149921804757054136503378359004435119417276684265807476062614108206900812699181076164737 (-59085055051233070916253/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313537532867615793363953764654274535899323335055405136107484560494685483379668525119856949701636549188031149618094560829462400317789069307483962378455308986917512572952439169948970031562436649175551786033186105055495710129119183209523286496637186 (-29577284325778002410073/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301153962141571478894023153117853548863524315867370980132611660009835738540900531624104840443540733869396542688621516693802920944492603644564131967249639995539855658428449569286187284761838178514314869334847779019666456410966924184843214119260417 (-14733373326722041147557/3875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3309643751048921381769121759846581574006985335971062613565305915173365092115623768801768828488416955717141971517707420737107485963508344816390820747435475886780774807717486692010308165099891169771256517239830147750146993796631349238918563671814273 (-29542527525988171982553/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313537532867615793363953764654274535899323335055405136107484560494685483379668525119856949701636549188031149618094560829462400317789069307483962378455308987656750107164991535192721780282798174160707550599169232011049725816237986934529589468852482 (-59154568562825119662921/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301153962141571478894023153117853548863524315867370980132611660009835738540900531624104840443540733869396542688621516693802920944492603644563605939259697110376116870069716029661037099775214617102626880762913156479860141860626765987520858552815873 (-58933493395619049747453/15500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309110752692124872975682654881590381381078538001521651756718051562030423379223787981761683039501205232795792771919452044758337827162049046597906822813679022664523688997805950330371079395485692217760821863929187224249242720096667585280430565773572 (-3692221257939730150599/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291847575888575029491452743667729194578750987910756122790653858421571746393907048771217581763316905930446966876212952809067351911168339906773463510698829254807517974320635461522033739316750010210740375981192664239718613420478191322612076232200320 (-14691837729134844166329/3875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309248124208214204057300849774181994712367887945004223119884203317684302420063904489327599148297882826939941318342951529814190218648809346484901800209357611469857897385290133624297327434787333680294345825889493810852648762490690846228117831716992 (-59077992240204280375299/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292590382277625384745090655736435057889160387913655836316977177530111391458823245302613985386282443771600051090926959015988068382974636531047543852999594526317714927107687734282504316619539656221852018272959192114163030184278414527386225090253060 (-2939030613751046323509/775000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3273436432678383964677174062619981073174133654337068681450379607763530831363029697143446313311766280330893684689257673942911508066548532141986492179359490554136171396758039723934225744687247007235495047750767738102453893128438149369922553198436613 (-58438668118556179290357/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3310177973611493625085683161330655885844552086454349829852119816544679768203384390231895294807946653006901675072757836777031803114608933537057181980616688945490611450054412609128333004121955023247257012032027270178023322148719706531354914844815490 (-59094593330021040212853/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304503154719004637309317757425760896881938752326629900949205159760416724847930493510000600093442415725125977582527555975797855749773115689842640868202676411924245097138758975010572780110435942459137831433065769691954716470330455541063632481521794 (-29496641356273981723107/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253107532051592921379828746591844771402200115020499653919359816852208434533990945447427829945385168842110435564876597132499007303054664643754796513025923764065506272158080845803993673924945002910656893799513534061471642895198560024940920485466375 (-58075748479389140099001/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313561808607660332392847961620059485207953555202171559237266850920365982153829899320422953774737254903769529631593808902569859373822193840626212156919822330028107881726738873690667627307075406998887387693861283713140835739897689190287874516865288 (-29577500876748314833821/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246680842437934133782476093250327840695331480623459219022158451534356511669912267838285058780475172888209123052943983566486223828449218962516479883817795274090946415119330080951418223865256288286433846035086691973131050459018173992410300955635842 (-2898050888916807412671/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3308300667079323550867522226549437368981082081804864230591088966967298763274678066064289424336913945507748421729427508523127909696015690758271197135931942493427504994106027011805978573498862895912817009942111378599942766917258097531266435687928074 (-29530539234192444853887/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3276740590111464223195615255200089109797411960124227867209504686373116148940368241301476933144106489670322400890483778709284313376498747715836630813976369332833621144275996280285062783122026472846550958309150531118280665368264792108961968790175873 (-58497655667982300521421/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304845150928003297308711172789574636208571377809794129985347607522396608095124060425421396992070376549849970639907644225471487550183414639482568407157670595936417873175998392747666027508753563021243120447066871613603111392415627647795106532577550 (-3687461793558347869047/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285622463476854335710922081006225480888442499978066217076664103391432271817658479867984707763713819437019797209304081204749611273133777064144843785898083523729429136304298988264822450012484742155853247477100224750219926664658498149780975715373320 (-58656217799209832778123/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259088975420268055524614346687799795712556243722268437077935681986242040870979307807234327977410813249954379349919304527430270316904387725386790866514259354559220286126471926944708386031043216433743440615251104881280949777596356615391163903438978 (-29091265869598354837347/7750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3253238704398014098590601518195662769134515326101077707629122222313282365284805969004064498324625241892021400899099781821041560043886819744025426330384618414814430273504406844848558079617625141247141297070178542790554123302008350875312361882546305 (-29039045487751959886383/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284885465553501400022421054534019395326620352949818169778983916149673804810678962776346323877106102541866680709974224721016024609482856824705965591164420278078125995534269326682664384585301655038973762179142993954385812603402109140504040299843854 (-1172861208465135298833/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2824476129703200631385033980620866098347012106027761654793766649149619654333557625628406253524412911092245827376212727977180893690367539439198505876302097662113021627340599997250709812464814627443322278579250423534133361407656942794197274444796178 (-59004712187560950081699/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3115241567063359521257867385965293087946502312605060533295299923153446760220359074761347348308155270242266298214517614091426317593949349951723460645414104522125428731299089873087074576001254989913105685210783980869962973698767223120005436987519250 (-58484457051363618324363/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2636722112388807818179459373852969908789508089895086731422246803150558784722468573712755561015657907820477852906959525902413255015073171231767874718972915447835434398536627121831470077963653411879880419165860426250473276644948893994678760172486786 (-2952176843637078429747/775000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3218227435069443366213069153739441210670231988305096877535684195677037973776330142117206042337982617665651767091766129590453714440510380139240162850259252626609465003639846205243366815219886435516591081882295351846687229911900347576803853976752394 (-57453055409899447759917/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3251604676204919861976595917188018562042117612029980082223013497089175937979978995663141469585887220137816406458883281061004209642692294168070539735377442416534158856521099344225599800762671058070825589090837387587703810374486369647385919871275272 (-5804891915096714834691/1550000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3199571815361333879974241506033587156661335447002937586638827579800412139984196690180990369265007356336058486457827631980271197451898138605997753878976590597511892518866764059571882656989678045649419292369345859417925183094582090802597749659910273 (-57120007730458999642491/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3086979760922088651042620282983965664962028459359014382560515733524775334553820598995415580170091132584618215800234269938307255950915411520746030160114139872366291277978719577023720769066408048332267501959090596817529422154927494259912091786883342 (-5906182165120090100457/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2639251165237928078041181752476004073880479249813855889746224363105775462337082768235018203633046610419044219490804572487973580383922826794527540311415468595978255868587059256359815645315598141870503114668972780287687499978392851588824536256348290 (-3673106466235736572869/968750000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3300454862503374077027106940274812585745579148273949132335598264105005848161527136494625238839701378818479069450087975537664487265412414577587963258472580252244092398287896230941640844265366209563355481980657060421147563752943987676229024455610634 (-3682563270028055204217/968750000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3311085865451620009157038338708776384886689600637522294554027389882599368262443636664041914385091001936657709975612958735952131776587766876962150138767141403032876324422447209003534187490640943783823568797755805696586215207491401360258277535404299 (-29555399841360037441317/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279115314892167379882274075236986299066163687840514934147009650661161396602589792285119870664510187026229882773069469695698508544178540500756788015373041315642999188204938336286877775941613845025697642129425133301246727096030187230277601927385364 (-58540051938629524718679/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3271269901020188126946330702268744651385579447245028356804529963805107721350354903497396147690553208193893980933749734788934149769225731366868358424771800335304540451075527847692598851496804573480939210764407556384016141317013904187608882248962326 (-58399990433405263971537/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269011710210472232668870341591115222647800377807718515673949371972598402068047548624555014736236298550001643789248005884504010768527921160291082538776051985425505380085888910479458490678233356536594871071704099429153325780282697222703910079099160 (-58359676950418032316257/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2506407777933536256487040431251503054456923627303022296335980464499726583177234356653633084964271828740411162796424110812097900369956109708913653817522584282338481674301758305557566537672841157997983964901309710012990772138547125701846300336984193 (-59001174925966371331677/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2358384265068722327507104594011624489358704069039634707800323484450438705767340615420913817356253885790931117266986379979320653064527546560343522168695364052482376502586469612456159729416195659017611501600382619584843838825529007834409021879099670 (-3661157802323897604141/968750000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3257062940909928035093817704730852623427212196903466235045234263432380918442681323554148875421601586452029080232287626273037886016887068150547249426539850243529521571439514713794901130959966485415384238451169693864371587406399629040827113119887636 (-58146362791057338284643/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3206678486165558284108310779541410713435146799775337660671239071559258622905914729070255018934366034950933185054177196856584901014483694074149149215342208499280974000571762759675014262688340251974774567718590713172653530447426351413702252839153942 (-58723312784318055802329/15500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314157423787491111368241110587614536595845772017208340916323666506485326532612643112723737276536080414104902630580478275311585934203086277629935516098292598441483191019903410773844887923742438657730854755135957851732537141580417853852671009116433 (-59165635255971425751597/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259956754986072110034271388390995330031280666273615653832832017702484299044753116837060972119996933517816904635971592218264005547787245833610873307682803994806925430163008595731582631192514457632161620212727490744784728729831334519798808185426195 (-14622249510786506108109/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1995105525191426711567087840213587929797189006222107025614167256065237266647742479969470197286511929855594802376180469481269584823586435213772643308459431413930485314304268723842671257835424814160890380026672946487534762380982540776354519958978843 (-29522785271929296870873/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3171050399455014067979094166539465076309444738053440232949448996718862576368730469497308735237916378427861263641769325038604545239747978140535679907800917205221186001545699847251404284995494971822561437534105549704792642970472524330687705899356435 (-3637449626180833626609/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2940629919679927411501486066390005960929643201064575377131676922221628517401379600265279846435497493142409611152484314840772246963445087930061804122053611456570147741441485860542745661964674602918819807435666089215123650269730497637805252579148059 (-14710764533945101941393/3875000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3115765969932801254820996368489496954231459754241704797129368029152028732028247657978807930210910997090813073271614024080487323483476059915106667949476919156073299196483565562389768604602491264548894453342835938537141756315976398618655553543782531 (-59094135849039284123091/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2474890261651549205992342251906712481760774243626999565082163194308760493638116591305591992425536620341455749243428138974258170143745057767018404033263623605147260482782121885601976939114971058599294223987543981702231455163551823270346158355333249 (-58533678707879167001847/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1527390728356621460587322810317799087931457599489651380245446715988222629443620876936493956232102699289332884785016201532031110764345380494761867422174825729274100225045028160333918990360279290686353914307217655294184697388652150173980692771311747 (-182849073289531955313/48437500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2841152286814274001079903503641578338439043727795419300087524166098862152603953184858419377757943376890562729478991650308575531236509570137489490283801494157347874480050133302368373065321819783578295511295508171404032743720122612221646585048539267 (-2350880616660738072249/620000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3076982610048936516957608963376036321980357015089041520920551085651291691493251554685006747772713845854378973370235654748029821869240541982532997731320257649233412068167323860453972299122903207063901721175427195128873868191124756050613509213376798 (-11724014045121749234667/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920730674535604862793218537728018069497612493130200243184539901699899309100151499883722491779458670863170607250256704496594186384881849122145460876077415227191390774497282491946172082055697590930540464173790465046217519986288877763183253687329053 (-235958151025488187347/62000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2123372831309667113970883579044749364893459486804248780305961467093068609699182781249178571722773922675069374893783263465075175723500168057518672288708939230656329324177842079861303506723748174320468449335668731969111181970021466965844661419561248 (-3673185384002654751897/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1322079750899662053818357825502289732938485630308638451140962772756352918944146507893829436631973080498925850837536469484476568450657253266207174101013410095788799201433307299118195748219781322195658646672256283591376508341328434540425483442606367 (-7335588450366879701031/1937500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2905587472174496327553948835625988154009804331375734437190621589754368169960141960832726857254432761239134873923416528393141490142841021102041232941112885559041665652520662211044284266420206884777133811411784980126573652878735578101348249830314115 (-14711446959813372162249/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2343474558749872104833078118645090370961893646336628817374683961803411790458330202216086163862088529133624244593414102967123339260982256429596436447659064011376209702278788168419009884274193983608667933523100529162893757591343431303529217720000643 (-5914979324784572859921/1550000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264519291767907387173160632843217359595508693853685683578679232603457674162760766434669122905427057863551674669467065286267627332370129090367095921637340602370973031702549968927923319055394945085084175667724782891017081179059805820774687871877402 (-58279475491138944484383/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3074879815231823638794140086773813790293748933742600913573131490075092680389955671212715798674920281374507477874617749149517959609739827069609098247491390701596502921889247263054290434102576448403713803862306781910954280905696924134243822406807841 (-58786993802279717418921/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2749669629300574465760574880791131832842363885393770888498244608032808697761051607961133862933672627245226098142381376348241429475627305711154058678206424623922675194130216710293971973240588537757179531594734951320831068594112369862203657996234883 (-116965349209509293553/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280161594078708500509855736072285690737472302920778393657972360933415494535731780699024314497359562373374156544209328628507851551288983278296793774237931482764556909511156759736362315809476303636377386186138999135647768828104394383969797015535908 (-58558728938206699901007/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3138195711856851847181861785991796797805852282790263626532798116850904216913496073225964132268426147159075364238713271514634804161370775446486115030579788097045745163186467741929967331166119581712042022457602543921842295690353329116490668834533662 (-942851882834500395087/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2842888497119166693164796868626285087888581299357408682261004527788015823706140962354309413416180834608464528893383005730520139794813012486648084014618222687874365847610002423656680159514971831901066647317236958315530043716359119736738133683593504 (-29308532612714512361589/7750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3082893101576536823214587076976864133914101611440238186367368010585250840362095943113181017157497437793053745076522014186650681049688845477193814639243884927146225936611524539573810124949472414454394755592656125934081588586881445101577198176608538 (-7355540127997112733723/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2493411557334539993380984370693624106700593028567278336203375024194991234703612824174526698395664370130905223065613203979743444125735360725510216814995449437204910144759362777249323261574231259139990768507307996795573341075332117924902398214787361 (-473066686633872615609/124000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2670544990473237811120439833431865439746273004726488340331266092543664826323462297950771525011437211168831500278795322080074390496793296583222607693052085551192842801236147088156338589077143181460746839062479145610913924778227203947281311699009667 (-2910400982425770519969/775000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2962158984763842870401419480952346547579163557708885414749160401896581747478052227419707924028539141135042313140122169591209682921404538085943381526478539789000148161653580858878663384291118344780674467519768086579221920976907433666483757815836958 (-2362893283191865506969/620000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3117082303703873622686812993918985971408994973734542936389611456784147387962813845874257157889329119481281507521264063690532117769507186210486518627144686602030959760176942060119732778745885409271923168987181537359559418429106668829638090242883872 (-29179830746797084254567/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1793696977134378786102646261716020830705446116981253409688999666309201878841634057057478430665075086025206804406784687803993671984514173412505658200367654499399161231014996732781786473421981228651741574383691827145325611425185656338663829113061663 (-228350137918327900521/60546875000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2795963595800480620385603493026172419679605821916213248333125270791918955623498767707002990959518706132895541589463730365716923772564388450177871178171095421310785719400311074791255987525658502225096983778230722157899221397444775876255128774545694 (-58971007252986696869127/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2497909315398036608113453229299262756252492295235668598921284515068746832680754710315851818990302420176172360161420769101730718225031839324702641032613196721520790247311192731154895659699481732375218865846368302947756735644753285791595715916906784 (-473217382876815224139/124000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3051344094554513325887966041173785924783645817803276473311757580411698252298555934059678596106288904545839612080851892222535624033066307330034828435032525084293127683350578946793083933146930041557672716902357048320878131706553815125293903161676056 (-14791110742678677769653/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3202288927055006969900770004896988969267764891290765887743547144065445827776545517434546297172594483146616035806572679526432554484981586068773953821963321001351493467281917391102983718071687039652468838645670414958221909891090277178379950719140121 (-58661514438917385825321/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2009795343315581030362764635978221049431701660487979775241884734861421618217028004144476395364287450173408655615990760130275284065980841930751038907019693826822385338239537177561298492383793922187639446045526172646795720827145756880553136911991065 (-58796567079899895054009/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3184289038844350011436435791263484240934807874321142996332168618871688268386621410918217445024921340900170458817667110778573296431225293213992750360816607100511971714331787425731721334988571267821279954836422160701923591714150745991067799374155905 (-2360492845076270644047/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1460995589550965616345992049120974939045490111873325910099444066698301412719943095226841393932111433312233654469246627091546378409643697390856678890852843479431176991208428528500869278240550133408711802970703064803358704845648928364520005572747545 (-1478399282560364361123/387500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2593226185398367648178837650021156139711975028563465351882165167394987403015158593131114314444529867417012763875933568815662327762236884358585809402824146673237700477633896577336789359698919963285481113149478416007086990951064220580295086726881573 (-14760114609156035740911/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1789216904937288095208631274086556921906115101126771765767430027871338777056999361269601713836634596586008433250203769768833468354905176222816685601227685271859325965163383623376771058082029486382383369280810687099263762022050657887399916949360934 (-58910699340674109988899/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2332832954700554905189777806654229151781716087078108712534153346463438867093325383618978699676611946007814357895781869775133683141183825515371882656498523626063392855807994698301974759977102507832065010549812233891863366542305106857336161041662246 (-11788346790078403873311/3100000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2295576049183191606782911371063882454685528094887353123824105487949381076881947422451735976576444492200480646161138041888564004557169959254812865795107870268331364145032487111819873102086922756082512503262315883125397948202652677315386645699092773 (-2948924824866704146107/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1468892237736966715140619345808215218205544692316182163910385586653097687563297723574086622450724374108064493842745451059714492278971690123454718620958892933320329703361533111566714776532611451064456194053809593522302654768276475630420355443532069 (-14706907511651434142271/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1029910956970695421522314641831561839564902716184029224594304182701876778257877076291386686347664620515468394693028439610656301280673460788561783063826322249722506321879769214797975980532403600252251040676159773490327318083128279957022419573895462 (-59001550659840441483123/15500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 922292173374191650520045101355782834543894268196152683255937949914787450411643904469871456875661959186583942261091350916991478195161758551112240342509676171548990166084485071462678895238104111222684828499465865494834574527739494685434881078648962 (-29436943716268701770541/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1289744725629431241282928448910160197208126534363183488191918219847455588748037901471245002414853653267183594684563402176423598729803384179297012122545315758849183068014985598525013301283658139499641691787998992019088345277444892477250489113018664 (-3678264821200505813811/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 754354062373092162711378330943003889947619731060946653089593464517445479951365788248236620683888551456433924777372181315184388610949027750901178948637160032257546580420727539231254087055303201904934590653789556592575589671204445812466473103188264 (-29232844800422193285381/7750000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312753181623016360073761575086020038313796911626620008899757072935373843875049086978346313790589409108499037420789012483959131267786415116066422116577990315194248967857993442162993659470998700666212520961521974700664800332733571100002051181904169 (-59140566187439543819853/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2834491565522180005670845722022451055566394317134446535993418236062513919262868972741114601271572367824514068367738020326276822351587620848162030299927546280944157901418417939614556833493528812280559542381740408722430075821370264253791098465017986 (-58013133983044807406187/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266775893714810109762517713445125243660680545754714732668102401579674453376472073659877955651595798124697906556457243555697114199729472252383349857229190577467680789186784500913345381479709357249812731126781152679471591850625794486668051132924201 (-14579940389775093548313/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2911372000741951341448151939268536621424566396107340560654178191302938302823948070580983600425716452709019314383938978910154993075502714179298791001233813170879258239762442119300365885877718341704262575923478468948770531405241684482900008263184681 (-29441847621138915682737/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2711528873260746967586548794983457068508881698949490688414873212760394158039118390840476063722220696407126960145424155620394418858304714996495115144517141224912583290976749378217135105250072001213425154005708025883534110047484621686739609147425064 (-5743757183923934181/1513671875000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2247627633695990221571714802871527245932455655233737346671131177716062762368264726385181156796930546233260656602840969139105423594012692258106206221744025488795034972196437672869245401305895649966815388526215095187652027659003277460250320804950313 (-29506343087978700742953/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2326465860465890111413651079198318752937216029975605257108027894809673130354111484059742547016623848935402348663758802765311903925339686835779861731298628691690963410288785849647177085014965348971495777851356700455134302115557619714295914865561730 (-2359012208955178248987/620000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299293612161728972678802110671834765839790766416528730420694017216649280079865776593542512796804011043335710594184031808836866518986339859617565956661800880676221121192656090541203400736278593188008793735888889215211140725604897974787165992186153 (-2356011246076670466753/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1969857036447464417592840013957822163048566296416386784671345628019098020053128952097613993617800584981026737330489547484782610184363861406180355702220466897302281588601134184373985298886212469039219915643810397341386255983957889711397641815970089 (-59157026493001017955227/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1257113077904662270956279361943381594029974269261552765707926826439339904457663785505213224303856863668731756395125902052124404421647741494237532966672402263815173975283755005527584979308405786574104725666906478624809160545217581742943394402369666 (-14762412538990195258353/3875000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3187253882902362917212354033620476476960049603092868554858494255969691464372861204450466231789225442376969911192151793080909518924558622588662678407374826359414179219318807089121058089498417581166158508458333661626270382501118187986813137040011395 (-58645899889500587608779/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233474970088272186236089092822779155179935953250089818051827418515401677161150960426238464435900174088286806853718361261037997634956784174302247826176336344646446173565551865962491601460365062590214482526187683351440478115887094975113852961181988 (-57934665999542824732089/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2926411472872929320464763366905672242637965208304792976151693765844738464907259803264553975604828890925554864467321324537956385036414377821467815763739289693029903195236635819451419674091528733912819167589606117862763898601528698731681889391235364 (-230930267056862186859/60546875000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2436293449890216387498713436030447474004408044611542508484540008133845938744446943297444559583616098790219116087179753346903850277012986133682527215970056083782977899032521279037491066104952682484604594572750908490658761237408469258776554198552852 (-29123435412742228588773/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2564823413264476670634552212393612426323097284824263810363534595889120391642635251505313989443541393804166870784152042045911842168621803466747700444051999944666446042152844843274504699933295292795120077948303978892632030738682122058585629930766467 (-58168837148784088206201/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2908262335745473758006113155915548174080471363785748855481047498277993167729344249532281572321859364221365014831375359349989174703652407297604903127674031467192617416922927109973896043404877270542831622456013212486586809514654267881686301686649112 (-58550681972594101414251/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2704407564081088162378444012913000716192506692345496219495988072295314058481389312591219572772139785133774177342543844019096172441263019982411487872090021009979006559811660471492145281505442238260888050787578642258018046705655785690993841580560665 (-5850054181457196001023/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311901521759567013123663915249961162156578884570336835092766257253601317423388702314641975538464966606540022257422015483133760428037828301730706549287004466091450266243640949262734578515606965418048777525140880789394006043411578096839615161348394 (-29297658672424385773203/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2335441112080271280758750297764835524372581998672607314944602942178132851697938304200987559235216533993994739968055472279406240982610875479960404580202967516240010158213413751305733389359032164678461299653732484860090696787320972609803061517898006 (-58997762907196590626751/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2291940340360595199420677364004940562014500175809917153016048668663828074321080688448219022525768273676718421857758384462631281724487004139998345573296643634206688433177512325873656876937840304718251153479326758698580094092726914747469699828175128 (-58342644519319825729929/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1797912725071841507633440630432556893864877460504301046263642023998223615110163878725823911815604416348220528602487926090278530473870658562910789657055356224446235666532083106276014230379735266061061747308896480119442341992662091013933941825302809 (-14747431544757419947821/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1828300143142112708907221071989389304312684091149381035249389673249786939467989767633508624898436637618640063241171880608327418285553417865062429725450641578382079034271654579352575138407202327281658637953635698096700456555778050741313755314409750 (-57167075573603365541853/15500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2372611281316144236090427504006470970631513004946972004307291836958527522488410484695434503935988034349731415293153061603965926225699925124199832955276500303344530346842083819737296969022118339637940037736123010272556916260836424960418920622739736 (-14532904440960696008673/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2358056073733354496326060253940430425136801062334460811399465829317661215203272100504817512588710583667079484482024426693325938394355452043273470589135023536983440253330817207388938790625591276160150564284626630666316176388005713896519373326995737 (-2357212251365740283919/620000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1827153348847382984099777896357072717913295896518534841849034373585196185006456784035458964522241231253005196616919963971987289219321427519237081405337399407197327161672443468041626121398380808069584528504870931243728561197140773853511933602844950 (-57167295202769094195981/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2555410130405103535928304458683960534796489896195917590888426365652957908777084070315966127697184944353733281601099138351339814664205140501300738223787004365630866600057555503156392311392606235633489415601697625848991277484585037399765528276902168 (-58620919443515060661687/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2305343961013282147309698271174407462201937598483609993778505789864989971270186706410256469230840139612862691877831435634535956525445534290276825684489104656753115835358893145244014632560585481755102430975033785042294169057950304523745809697747073 (-58580255005124712249237/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 471629312729456897305574986326231887444743896504867187359467937552975982838022694710389560842738306307614090158846452597654570692392799764673322549342704185230308078376948202562555150150346886895729104325111710247901770272334834530390091730268458 (-58228769358074673352323/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1381472953612166243033860973846004059818869883419291502359453928769050157096769724949072129698859357034770943392087820552790433595345105239016697896705572797175178871805786745153987295772906255763121474487425493243355149580925283233896241077702934 (-11545334534868763959897/3100000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤574) (j : Fin n) :
    Fin 574 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough574 : ∀ j : Fin 62,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h574 : j.val<574
  · let offset : Fin 62 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough574 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 574 43 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3309643751048921381769121759846581574006985335971062613565305915173365092115623768801768828488416955717141971517707420737107485963508344816390820747435475886071149921804757054136503378359004435119417276684265807476062614108206900812699181076164737 (-59085055051233070916253/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313537532867615793363953764654274535899323335055405136107484560494685483379668525119856949701636549188031149618094560829462400317789069307483962378455308986917512572952439169948970031562436649175551786033186105055495710129119183209523286496637186 (-29577284325778002410073/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301153962141571478894023153117853548863524315867370980132611660009835738540900531624104840443540733869396542688621516693802920944492603644564131967249639995539855658428449569286187284761838178514314869334847779019666456410966924184843214119260417 (-14733373326722041147557/3875000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 574 43 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3309643751048921381769121759846581574006985335971062613565305915173365092115623768801768828488416955717141971517707420737107485963508344816390820747435475886780774807717486692010308165099891169771256517239830147750146993796631349238918563671814273 (-29542527525988171982553/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313537532867615793363953764654274535899323335055405136107484560494685483379668525119856949701636549188031149618094560829462400317789069307483962378455308987656750107164991535192721780282798174160707550599169232011049725816237986934529589468852482 (-59154568562825119662921/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301153962141571478894023153117853548863524315867370980132611660009835738540900531624104840443540733869396542688621516693802920944492603644563605939259697110376116870069716029661037099775214617102626880762913156479860141860626765987520858552815873 (-58933493395619049747453/15500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 574 43 4 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 574 43 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309110752692124872975682654881590381381078538001521651756718051562030423379223787981761683039501205232795792771919452044758337827162049046597906822813679022664523688997805950330371079395485692217760821863929187224249242720096667585280430565773572 (-3692221257939730150599/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291847575888575029491452743667729194578750987910756122790653858421571746393907048771217581763316905930446966876212952809067351911168339906773463510698829254807517974320635461522033739316750010210740375981192664239718613420478191322612076232200320 (-14691837729134844166329/3875000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309248124208214204057300849774181994712367887945004223119884203317684302420063904489327599148297882826939941318342951529814190218648809346484901800209357611469857897385290133624297327434787333680294345825889493810852648762490690846228117831716992 (-59077992240204280375299/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292590382277625384745090655736435057889160387913655836316977177530111391458823245302613985386282443771600051090926959015988068382974636531047543852999594526317714927107687734282504316619539656221852018272959192114163030184278414527386225090253060 (-2939030613751046323509/775000000000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 574 43 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3273436432678383964677174062619981073174133654337068681450379607763530831363029697143446313311766280330893684689257673942911508066548532141986492179359490554136171396758039723934225744687247007235495047750767738102453893128438149369922553198436613 (-58438668118556179290357/15500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 574 43 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3310177973611493625085683161330655885844552086454349829852119816544679768203384390231895294807946653006901675072757836777031803114608933537057181980616688945490611450054412609128333004121955023247257012032027270178023322148719706531354914844815490 (-59094593330021040212853/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304503154719004637309317757425760896881938752326629900949205159760416724847930493510000600093442415725125977582527555975797855749773115689842640868202676411924245097138758975010572780110435942459137831433065769691954716470330455541063632481521794 (-29496641356273981723107/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253107532051592921379828746591844771402200115020499653919359816852208434533990945447427829945385168842110435564876597132499007303054664643754796513025923764065506272158080845803993673924945002910656893799513534061471642895198560024940920485466375 (-58075748479389140099001/15500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3313561808607660332392847961620059485207953555202171559237266850920365982153829899320422953774737254903769529631593808902569859373822193840626212156919822330028107881726738873690667627307075406998887387693861283713140835739897689190287874516865288 (-29577500876748314833821/7750000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 574 43 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3246680842437934133782476093250327840695331480623459219022158451534356511669912267838285058780475172888209123052943983566486223828449218962516479883817795274090946415119330080951418223865256288286433846035086691973131050459018173992410300955635842 (-2898050888916807412671/775000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3308300667079323550867522226549437368981082081804864230591088966967298763274678066064289424336913945507748421729427508523127909696015690758271197135931942493427504994106027011805978573498862895912817009942111378599942766917258097531266435687928074 (-29530539234192444853887/7750000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 574 43 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3276740590111464223195615255200089109797411960124227867209504686373116148940368241301476933144106489670322400890483778709284313376498747715836630813976369332833621144275996280285062783122026472846550958309150531118280665368264792108961968790175873 (-58497655667982300521421/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304845150928003297308711172789574636208571377809794129985347607522396608095124060425421396992070376549849970639907644225471487550183414639482568407157670595936417873175998392747666027508753563021243120447066871613603111392415627647795106532577550 (-3687461793558347869047/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285622463476854335710922081006225480888442499978066217076664103391432271817658479867984707763713819437019797209304081204749611273133777064144843785898083523729429136304298988264822450012484742155853247477100224750219926664658498149780975715373320 (-58656217799209832778123/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259088975420268055524614346687799795712556243722268437077935681986242040870979307807234327977410813249954379349919304527430270316904387725386790866514259354559220286126471926944708386031043216433743440615251104881280949777596356615391163903438978 (-29091265869598354837347/7750000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3253238704398014098590601518195662769134515326101077707629122222313282365284805969004064498324625241892021400899099781821041560043886819744025426330384618414814430273504406844848558079617625141247141297070178542790554123302008350875312361882546305 (-29039045487751959886383/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284885465553501400022421054534019395326620352949818169778983916149673804810678962776346323877106102541866680709974224721016024609482856824705965591164420278078125995534269326682664384585301655038973762179142993954385812603402109140504040299843854 (-1172861208465135298833/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2824476129703200631385033980620866098347012106027761654793766649149619654333557625628406253524412911092245827376212727977180893690367539439198505876302097662113021627340599997250709812464814627443322278579250423534133361407656942794197274444796178 (-59004712187560950081699/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3115241567063359521257867385965293087946502312605060533295299923153446760220359074761347348308155270242266298214517614091426317593949349951723460645414104522125428731299089873087074576001254989913105685210783980869962973698767223120005436987519250 (-58484457051363618324363/15500000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 2636722112388807818179459373852969908789508089895086731422246803150558784722468573712755561015657907820477852906959525902413255015073171231767874718972915447835434398536627121831470077963653411879880419165860426250473276644948893994678760172486786 (-2952176843637078429747/775000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 574 43 4 :=
  .split 1 false packedTree14 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3218227435069443366213069153739441210670231988305096877535684195677037973776330142117206042337982617665651767091766129590453714440510380139240162850259252626609465003639846205243366815219886435516591081882295351846687229911900347576803853976752394 (-57453055409899447759917/15500000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 574 43 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3251604676204919861976595917188018562042117612029980082223013497089175937979978995663141469585887220137816406458883281061004209642692294168070539735377442416534158856521099344225599800762671058070825589090837387587703810374486369647385919871275272 (-5804891915096714834691/1550000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3199571815361333879974241506033587156661335447002937586638827579800412139984196690180990369265007356336058486457827631980271197451898138605997753878976590597511892518866764059571882656989678045649419292369345859417925183094582090802597749659910273 (-57120007730458999642491/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3086979760922088651042620282983965664962028459359014382560515733524775334553820598995415580170091132584618215800234269938307255950915411520746030160114139872366291277978719577023720769066408048332267501959090596817529422154927494259912091786883342 (-5906182165120090100457/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2639251165237928078041181752476004073880479249813855889746224363105775462337082768235018203633046610419044219490804572487973580383922826794527540311415468595978255868587059256359815645315598141870503114668972780287687499978392851588824536256348290 (-3673106466235736572869/968750000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 574 43 4 :=
  .split 1 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3300454862503374077027106940274812585745579148273949132335598264105005848161527136494625238839701378818479069450087975537664487265412414577587963258472580252244092398287896230941640844265366209563355481980657060421147563752943987676229024455610634 (-3682563270028055204217/968750000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 574 43 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 574 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3311085865451620009157038338708776384886689600637522294554027389882599368262443636664041914385091001936657709975612958735952131776587766876962150138767141403032876324422447209003534187490640943783823568797755805696586215207491401360258277535404299 (-29555399841360037441317/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279115314892167379882274075236986299066163687840514934147009650661161396602589792285119870664510187026229882773069469695698508544178540500756788015373041315642999188204938336286877775941613845025697642129425133301246727096030187230277601927385364 (-58540051938629524718679/15500000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 574 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3271269901020188126946330702268744651385579447245028356804529963805107721350354903497396147690553208193893980933749734788934149769225731366868358424771800335304540451075527847692598851496804573480939210764407556384016141317013904187608882248962326 (-58399990433405263971537/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269011710210472232668870341591115222647800377807718515673949371972598402068047548624555014736236298550001643789248005884504010768527921160291082538776051985425505380085888910479458490678233356536594871071704099429153325780282697222703910079099160 (-58359676950418032316257/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2506407777933536256487040431251503054456923627303022296335980464499726583177234356653633084964271828740411162796424110812097900369956109708913653817522584282338481674301758305557566537672841157997983964901309710012990772138547125701846300336984193 (-59001174925966371331677/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2358384265068722327507104594011624489358704069039634707800323484450438705767340615420913817356253885790931117266986379979320653064527546560343522168695364052482376502586469612456159729416195659017611501600382619584843838825529007834409021879099670 (-3661157802323897604141/968750000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 574 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3257062940909928035093817704730852623427212196903466235045234263432380918442681323554148875421601586452029080232287626273037886016887068150547249426539850243529521571439514713794901130959966485415384238451169693864371587406399629040827113119887636 (-58146362791057338284643/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3206678486165558284108310779541410713435146799775337660671239071559258622905914729070255018934366034950933185054177196856584901014483694074149149215342208499280974000571762759675014262688340251974774567718590713172653530447426351413702252839153942 (-58723312784318055802329/15500000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3314157423787491111368241110587614536595845772017208340916323666506485326532612643112723737276536080414104902630580478275311585934203086277629935516098292598441483191019903410773844887923742438657730854755135957851732537141580417853852671009116433 (-59165635255971425751597/15500000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259956754986072110034271388390995330031280666273615653832832017702484299044753116837060972119996933517816904635971592218264005547787245833610873307682803994806925430163008595731582631192514457632161620212727490744784728729831334519798808185426195 (-14622249510786506108109/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1995105525191426711567087840213587929797189006222107025614167256065237266647742479969470197286511929855594802376180469481269584823586435213772643308459431413930485314304268723842671257835424814160890380026672946487534762380982540776354519958978843 (-29522785271929296870873/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3171050399455014067979094166539465076309444738053440232949448996718862576368730469497308735237916378427861263641769325038604545239747978140535679907800917205221186001545699847251404284995494971822561437534105549704792642970472524330687705899356435 (-3637449626180833626609/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2940629919679927411501486066390005960929643201064575377131676922221628517401379600265279846435497493142409611152484314840772246963445087930061804122053611456570147741441485860542745661964674602918819807435666089215123650269730497637805252579148059 (-14710764533945101941393/3875000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 574 43 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3115765969932801254820996368489496954231459754241704797129368029152028732028247657978807930210910997090813073271614024080487323483476059915106667949476919156073299196483565562389768604602491264548894453342835938537141756315976398618655553543782531 (-59094135849039284123091/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2474890261651549205992342251906712481760774243626999565082163194308760493638116591305591992425536620341455749243428138974258170143745057767018404033263623605147260482782121885601976939114971058599294223987543981702231455163551823270346158355333249 (-58533678707879167001847/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1527390728356621460587322810317799087931457599489651380245446715988222629443620876936493956232102699289332884785016201532031110764345380494761867422174825729274100225045028160333918990360279290686353914307217655294184697388652150173980692771311747 (-182849073289531955313/48437500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2841152286814274001079903503641578338439043727795419300087524166098862152603953184858419377757943376890562729478991650308575531236509570137489490283801494157347874480050133302368373065321819783578295511295508171404032743720122612221646585048539267 (-2350880616660738072249/620000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3076982610048936516957608963376036321980357015089041520920551085651291691493251554685006747772713845854378973370235654748029821869240541982532997731320257649233412068167323860453972299122903207063901721175427195128873868191124756050613509213376798 (-11724014045121749234667/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920730674535604862793218537728018069497612493130200243184539901699899309100151499883722491779458670863170607250256704496594186384881849122145460876077415227191390774497282491946172082055697590930540464173790465046217519986288877763183253687329053 (-235958151025488187347/62000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2123372831309667113970883579044749364893459486804248780305961467093068609699182781249178571722773922675069374893783263465075175723500168057518672288708939230656329324177842079861303506723748174320468449335668731969111181970021466965844661419561248 (-3673185384002654751897/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1322079750899662053818357825502289732938485630308638451140962772756352918944146507893829436631973080498925850837536469484476568450657253266207174101013410095788799201433307299118195748219781322195658646672256283591376508341328434540425483442606367 (-7335588450366879701031/1937500000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 574 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2905587472174496327553948835625988154009804331375734437190621589754368169960141960832726857254432761239134873923416528393141490142841021102041232941112885559041665652520662211044284266420206884777133811411784980126573652878735578101348249830314115 (-14711446959813372162249/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2343474558749872104833078118645090370961893646336628817374683961803411790458330202216086163862088529133624244593414102967123339260982256429596436447659064011376209702278788168419009884274193983608667933523100529162893757591343431303529217720000643 (-5914979324784572859921/1550000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 574 43 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264519291767907387173160632843217359595508693853685683578679232603457674162760766434669122905427057863551674669467065286267627332370129090367095921637340602370973031702549968927923319055394945085084175667724782891017081179059805820774687871877402 (-58279475491138944484383/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3074879815231823638794140086773813790293748933742600913573131490075092680389955671212715798674920281374507477874617749149517959609739827069609098247491390701596502921889247263054290434102576448403713803862306781910954280905696924134243822406807841 (-58786993802279717418921/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2749669629300574465760574880791131832842363885393770888498244608032808697761051607961133862933672627245226098142381376348241429475627305711154058678206424623922675194130216710293971973240588537757179531594734951320831068594112369862203657996234883 (-116965349209509293553/31250000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 574 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3280161594078708500509855736072285690737472302920778393657972360933415494535731780699024314497359562373374156544209328628507851551288983278296793774237931482764556909511156759736362315809476303636377386186138999135647768828104394383969797015535908 (-58558728938206699901007/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3138195711856851847181861785991796797805852282790263626532798116850904216913496073225964132268426147159075364238713271514634804161370775446486115030579788097045745163186467741929967331166119581712042022457602543921842295690353329116490668834533662 (-942851882834500395087/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2842888497119166693164796868626285087888581299357408682261004527788015823706140962354309413416180834608464528893383005730520139794813012486648084014618222687874365847610002423656680159514971831901066647317236958315530043716359119736738133683593504 (-29308532612714512361589/7750000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3082893101576536823214587076976864133914101611440238186367368010585250840362095943113181017157497437793053745076522014186650681049688845477193814639243884927146225936611524539573810124949472414454394755592656125934081588586881445101577198176608538 (-7355540127997112733723/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2493411557334539993380984370693624106700593028567278336203375024194991234703612824174526698395664370130905223065613203979743444125735360725510216814995449437204910144759362777249323261574231259139990768507307996795573341075332117924902398214787361 (-473066686633872615609/124000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2670544990473237811120439833431865439746273004726488340331266092543664826323462297950771525011437211168831500278795322080074390496793296583222607693052085551192842801236147088156338589077143181460746839062479145610913924778227203947281311699009667 (-2910400982425770519969/775000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2962158984763842870401419480952346547579163557708885414749160401896581747478052227419707924028539141135042313140122169591209682921404538085943381526478539789000148161653580858878663384291118344780674467519768086579221920976907433666483757815836958 (-2362893283191865506969/620000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3117082303703873622686812993918985971408994973734542936389611456784147387962813845874257157889329119481281507521264063690532117769507186210486518627144686602030959760176942060119732778745885409271923168987181537359559418429106668829638090242883872 (-29179830746797084254567/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1793696977134378786102646261716020830705446116981253409688999666309201878841634057057478430665075086025206804406784687803993671984514173412505658200367654499399161231014996732781786473421981228651741574383691827145325611425185656338663829113061663 (-228350137918327900521/60546875000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2795963595800480620385603493026172419679605821916213248333125270791918955623498767707002990959518706132895541589463730365716923772564388450177871178171095421310785719400311074791255987525658502225096983778230722157899221397444775876255128774545694 (-58971007252986696869127/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2497909315398036608113453229299262756252492295235668598921284515068746832680754710315851818990302420176172360161420769101730718225031839324702641032613196721520790247311192731154895659699481732375218865846368302947756735644753285791595715916906784 (-473217382876815224139/124000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 574 43 4 :=
  .split 1 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree40 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 3051344094554513325887966041173785924783645817803276473311757580411698252298555934059678596106288904545839612080851892222535624033066307330034828435032525084293127683350578946793083933146930041557672716902357048320878131706553815125293903161676056 (-14791110742678677769653/3875000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3202288927055006969900770004896988969267764891290765887743547144065445827776545517434546297172594483146616035806572679526432554484981586068773953821963321001351493467281917391102983718071687039652468838645670414958221909891090277178379950719140121 (-58661514438917385825321/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2009795343315581030362764635978221049431701660487979775241884734861421618217028004144476395364287450173408655615990760130275284065980841930751038907019693826822385338239537177561298492383793922187639446045526172646795720827145756880553136911991065 (-58796567079899895054009/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3184289038844350011436435791263484240934807874321142996332168618871688268386621410918217445024921340900170458817667110778573296431225293213992750360816607100511971714331787425731721334988571267821279954836422160701923591714150745991067799374155905 (-2360492845076270644047/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1460995589550965616345992049120974939045490111873325910099444066698301412719943095226841393932111433312233654469246627091546378409643697390856678890852843479431176991208428528500869278240550133408711802970703064803358704845648928364520005572747545 (-1478399282560364361123/387500000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 574 43 4 :=
  .split 0 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2593226185398367648178837650021156139711975028563465351882165167394987403015158593131114314444529867417012763875933568815662327762236884358585809402824146673237700477633896577336789359698919963285481113149478416007086990951064220580295086726881573 (-14760114609156035740911/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1789216904937288095208631274086556921906115101126771765767430027871338777056999361269601713836634596586008433250203769768833468354905176222816685601227685271859325965163383623376771058082029486382383369280810687099263762022050657887399916949360934 (-58910699340674109988899/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2332832954700554905189777806654229151781716087078108712534153346463438867093325383618978699676611946007814357895781869775133683141183825515371882656498523626063392855807994698301974759977102507832065010549812233891863366542305106857336161041662246 (-11788346790078403873311/3100000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 574 43 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2295576049183191606782911371063882454685528094887353123824105487949381076881947422451735976576444492200480646161138041888564004557169959254812865795107870268331364145032487111819873102086922756082512503262315883125397948202652677315386645699092773 (-2948924824866704146107/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1468892237736966715140619345808215218205544692316182163910385586653097687563297723574086622450724374108064493842745451059714492278971690123454718620958892933320329703361533111566714776532611451064456194053809593522302654768276475630420355443532069 (-14706907511651434142271/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1029910956970695421522314641831561839564902716184029224594304182701876778257877076291386686347664620515468394693028439610656301280673460788561783063826322249722506321879769214797975980532403600252251040676159773490327318083128279957022419573895462 (-59001550659840441483123/15500000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 574 43 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 922292173374191650520045101355782834543894268196152683255937949914787450411643904469871456875661959186583942261091350916991478195161758551112240342509676171548990166084485071462678895238104111222684828499465865494834574527739494685434881078648962 (-29436943716268701770541/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1289744725629431241282928448910160197208126534363183488191918219847455588748037901471245002414853653267183594684563402176423598729803384179297012122545315758849183068014985598525013301283658139499641691787998992019088345277444892477250489113018664 (-3678264821200505813811/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 754354062373092162711378330943003889947619731060946653089593464517445479951365788248236620683888551456433924777372181315184388610949027750901178948637160032257546580420727539231254087055303201904934590653789556592575589671204445812466473103188264 (-29232844800422193285381/7750000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 574 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3312753181623016360073761575086020038313796911626620008899757072935373843875049086978346313790589409108499037420789012483959131267786415116066422116577990315194248967857993442162993659470998700666212520961521974700664800332733571100002051181904169 (-59140566187439543819853/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2834491565522180005670845722022451055566394317134446535993418236062513919262868972741114601271572367824514068367738020326276822351587620848162030299927546280944157901418417939614556833493528812280559542381740408722430075821370264253791098465017986 (-58013133983044807406187/15500000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 574 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266775893714810109762517713445125243660680545754714732668102401579674453376472073659877955651595798124697906556457243555697114199729472252383349857229190577467680789186784500913345381479709357249812731126781152679471591850625794486668051132924201 (-14579940389775093548313/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2911372000741951341448151939268536621424566396107340560654178191302938302823948070580983600425716452709019314383938978910154993075502714179298791001233813170879258239762442119300365885877718341704262575923478468948770531405241684482900008263184681 (-29441847621138915682737/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2711528873260746967586548794983457068508881698949490688414873212760394158039118390840476063722220696407126960145424155620394418858304714996495115144517141224912583290976749378217135105250072001213425154005708025883534110047484621686739609147425064 (-5743757183923934181/1513671875000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 574 43 4 :=
  .split 1 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2247627633695990221571714802871527245932455655233737346671131177716062762368264726385181156796930546233260656602840969139105423594012692258106206221744025488795034972196437672869245401305895649966815388526215095187652027659003277460250320804950313 (-29506343087978700742953/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2326465860465890111413651079198318752937216029975605257108027894809673130354111484059742547016623848935402348663758802765311903925339686835779861731298628691690963410288785849647177085014965348971495777851356700455134302115557619714295914865561730 (-2359012208955178248987/620000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299293612161728972678802110671834765839790766416528730420694017216649280079865776593542512796804011043335710594184031808836866518986339859617565956661800880676221121192656090541203400736278593188008793735888889215211140725604897974787165992186153 (-2356011246076670466753/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1969857036447464417592840013957822163048566296416386784671345628019098020053128952097613993617800584981026737330489547484782610184363861406180355702220466897302281588601134184373985298886212469039219915643810397341386255983957889711397641815970089 (-59157026493001017955227/15500000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 1257113077904662270956279361943381594029974269261552765707926826439339904457663785505213224303856863668731756395125902052124404421647741494237532966672402263815173975283755005527584979308405786574104725666906478624809160545217581742943394402369666 (-14762412538990195258353/3875000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree50 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 574 43 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3187253882902362917212354033620476476960049603092868554858494255969691464372861204450466231789225442376969911192151793080909518924558622588662678407374826359414179219318807089121058089498417581166158508458333661626270382501118187986813137040011395 (-58645899889500587608779/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233474970088272186236089092822779155179935953250089818051827418515401677161150960426238464435900174088286806853718361261037997634956784174302247826176336344646446173565551865962491601460365062590214482526187683351440478115887094975113852961181988 (-57934665999542824732089/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2926411472872929320464763366905672242637965208304792976151693765844738464907259803264553975604828890925554864467321324537956385036414377821467815763739289693029903195236635819451419674091528733912819167589606117862763898601528698731681889391235364 (-230930267056862186859/60546875000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2436293449890216387498713436030447474004408044611542508484540008133845938744446943297444559583616098790219116087179753346903850277012986133682527215970056083782977899032521279037491066104952682484604594572750908490658761237408469258776554198552852 (-29123435412742228588773/7750000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 574 43 4 :=
  .leaf (decodeClippedLeaf 16 2564823413264476670634552212393612426323097284824263810363534595889120391642635251505313989443541393804166870784152042045911842168621803466747700444051999944666446042152844843274504699933295292795120077948303978892632030738682122058585629930766467 (-58168837148784088206201/15500000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2908262335745473758006113155915548174080471363785748855481047498277993167729344249532281572321859364221365014831375359349989174703652407297604903127674031467192617416922927109973896043404877270542831622456013212486586809514654267881686301686649112 (-58550681972594101414251/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2704407564081088162378444012913000716192506692345496219495988072295314058481389312591219572772139785133774177342543844019096172441263019982411487872090021009979006559811660471492145281505442238260888050787578642258018046705655785690993841580560665 (-5850054181457196001023/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311901521759567013123663915249961162156578884570336835092766257253601317423388702314641975538464966606540022257422015483133760428037828301730706549287004466091450266243640949262734578515606965418048777525140880789394006043411578096839615161348394 (-29297658672424385773203/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2335441112080271280758750297764835524372581998672607314944602942178132851697938304200987559235216533993994739968055472279406240982610875479960404580202967516240010158213413751305733389359032164678461299653732484860090696787320972609803061517898006 (-58997762907196590626751/15500000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2291940340360595199420677364004940562014500175809917153016048668663828074321080688448219022525768273676718421857758384462631281724487004139998345573296643634206688433177512325873656876937840304718251153479326758698580094092726914747469699828175128 (-58342644519319825729929/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1797912725071841507633440630432556893864877460504301046263642023998223615110163878725823911815604416348220528602487926090278530473870658562910789657055356224446235666532083106276014230379735266061061747308896480119442341992662091013933941825302809 (-14747431544757419947821/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1828300143142112708907221071989389304312684091149381035249389673249786939467989767633508624898436637618640063241171880608327418285553417865062429725450641578382079034271654579352575138407202327281658637953635698096700456555778050741313755314409750 (-57167075573603365541853/15500000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2372611281316144236090427504006470970631513004946972004307291836958527522488410484695434503935988034349731415293153061603965926225699925124199832955276500303344530346842083819737296969022118339637940037736123010272556916260836424960418920622739736 (-14532904440960696008673/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2358056073733354496326060253940430425136801062334460811399465829317661215203272100504817512588710583667079484482024426693325938394355452043273470589135023536983440253330817207388938790625591276160150564284626630666316176388005713896519373326995737 (-2357212251365740283919/620000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1827153348847382984099777896357072717913295896518534841849034373585196185006456784035458964522241231253005196616919963971987289219321427519237081405337399407197327161672443468041626121398380808069584528504870931243728561197140773853511933602844950 (-57167295202769094195981/15500000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 574 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2555410130405103535928304458683960534796489896195917590888426365652957908777084070315966127697184944353733281601099138351339814664205140501300738223787004365630866600057555503156392311392606235633489415601697625848991277484585037399765528276902168 (-58620919443515060661687/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2305343961013282147309698271174407462201937598483609993778505789864989971270186706410256469230840139612862691877831435634535956525445534290276825684489104656753115835358893145244014632560585481755102430975033785042294169057950304523745809697747073 (-58580255005124712249237/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 471629312729456897305574986326231887444743896504867187359467937552975982838022694710389560842738306307614090158846452597654570692392799764673322549342704185230308078376948202562555150150346886895729104325111710247901770272334834530390091730268458 (-58228769358074673352323/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1381472953612166243033860973846004059818869883419291502359453928769050157096769724949072129698859357034770943392087820552790433595345105239016697896705572797175178871805786745153987295772906255763121474487425493243355149580925283233896241077702934 (-11545334534868763959897/3100000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 574 43 4 :=
  .split 2 false packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 574 43 4 :=
  .split 2 true packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 574 43 4 :=
  .split 0 true packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 574 43 4 :=
  .split 1 true packedTree68 packedTree79

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 574 43 4 :=
  .split 1 false packedTree31 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 574 43 4 :=
  .split 0 false packedTree26 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Signed323TailsG1S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG1S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG1S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 1 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 1≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG1S1Grouped4Support16

#print axioms solution
