-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split327B0S5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:31:39.987328+00:00
-- url     : https://prove2.me/submissions/0f021bfd-a21a-4f84-be8d-a2394822d609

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









































private theorem receiver310Coefficient5 (K : ℝ) (hk : (453871553/393700000 : ℝ)≤K) :
    (0:ℝ)≤(13947/62500 : ℝ) ∧ (13947/62500 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (13947/62500 : ℝ)≤(2*(453871553/393700000 : ℝ)-2)/(2*(453871553/393700000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell5Anchor0 (p : ℝ) (hp : (⟨(127/40:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (13947/62500 : ℝ) (3/4 : ℝ) (339871/400000 : ℝ) (95079/1250000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (13947/62500 : ℝ)
  have h2 : (⟨(13947/62500:ℚ), (13947/62500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13947/62500:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(87/40:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(5/11:ℚ), (40/87:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(16/11:ℚ), (127/87:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(663811531379/1250000000000:ℚ), (5348823260527/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5310492251032,5348823260527)) (right:=powerIntervalFromScaled (3/4:ℚ) (5310492251032,5348823260527)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(592523483401/5000000000000:ℚ), (596800304117/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(5592523483401/5000000000000:ℚ), (5596800304117/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(11769171961883/10000000000000:ℚ), (5894604417333/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5592523483401/5000000000000:ℚ) (11769171961883,11776060399957)) (right:=powerIntervalFromScaled (5596800304117/5000000000000:ℚ) (11782265647218,11789208834666)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1060291676507/1250000000000:ℚ), (8496774482001/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1991434594137/5000000000000:ℚ), (1002904361349/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (3982869188274,4011617445396)) (right:=powerIntervalFromScaled (3/4:ℚ) (3982869188274,4011617445396)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(888785225101/10000000000000:ℚ), (55950028511/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(753897261101/10000000000000:ℚ), (11884869363/156250000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8496774482001/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(11884869363/156250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell5Anchor1 (p : ℝ) (hp : (⟨(127/40:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (13947/62500 : ℝ) (1 : ℝ) (7460291/10000000 : ℝ) (1664779/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (13947/62500 : ℝ)
  have h2 : (⟨(13947/62500:ℚ), (13947/62500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13947/62500:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(87/40:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(5/11:ℚ), (40/87:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(16/11:ℚ), (127/87:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2231519999999/10000000000000:ℚ), (2231520000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12231519999999/10000000000000:ℚ), (12231520000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(837768985973/625000000000:ℚ), (13418418014749/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12231519999999/10000000000000:ℚ) (13404303775568,13418418014746)) (right:=powerIntervalFromScaled (12231520000001/10000000000000:ℚ) (13404303775572,13418418014749)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7452443342433/10000000000000:ℚ), (1865072622837/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2231519999999/10000000000000:ℚ), (2231520000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1663027636749/10000000000000:ℚ), (832389371863/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(1865072622837/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(832389371863/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell5Anchor2 (p : ℝ) (hp : (⟨(127/40:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (13947/62500 : ℝ) (4/3 : ℝ) (94093/156250 : ℝ) (3373977/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (13947/62500 : ℝ)
  have h2 : (⟨(13947/62500:ℚ), (13947/62500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13947/62500:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(87/40:ℚ), (11/5:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(5/11:ℚ), (40/87:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(16/11:ℚ), (127/87:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18695700928837/10000000000000:ℚ), (18830646063091/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18695700928837,18830646063091)) (right:=powerIntervalFromScaled (4/3:ℚ) (18695700928837,18830646063091)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(4171983053671/10000000000000:ℚ), (4202096330271/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(14171983053671/10000000000000:ℚ), (14202096330271/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(16605911778067/10000000000000:ℚ), (8343909091407/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14171983053671/10000000000000:ℚ) (16605911778067,16636191078802)) (right:=powerIntervalFromScaled (14202096330271/10000000000000:ℚ) (16657260189278,16687818182814)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(5992395105489/10000000000000:ℚ), (240878071223/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(498552024769/200000000000:ℚ), (25107528084121/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24927601238450,25107528084121)) (right:=powerIntervalFromScaled (4/3:ℚ) (24927601238450,25107528084121)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2781322035781/5000000000000:ℚ), (1400698776757/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(3333356110801/10000000000000:ℚ), (3373976197097/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(240878071223/400000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3373976197097/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[300203972904283919777482592428697066335221539438077530471034663915530531421313690286974327829187185124591059656668864057739143088473888246491393392595374920433879445519231645435940894159849543565104775201013248037172067160794374170063943739982748458280748202821140594630717630770446416238799235715548966986960000800991621736337337212746354068201061373313489845680602635386090084034491228230797135010563727258976872,
  398980078333277591409715530826261755477043213203228159752522025281400231078104506935883403429842351104358812764739167593467726597922607687007869488508707011623791295359480202357539182063103924405090457316235288302470204096265264028993405891898616343603550667372403218252745281092593356115118736378693107372367432153261913995119773108277064293463818129445782138196534416811331694878984150913238705530841525483313530,
  859884492698943952937557681572642339645448947689335126715987687567453738931778285997234864503335209667839023525372162032109994028243566761017491280840763792231799371380890637259065487003572810306606752672160910317932249843271842022173901081426932436338206616432813942164437003232375213354788045739381421653752704833800316637352588927061289116951255046880400625761661257319655956129953130968760429046527656131872979,
  310966898254283667502519224985172256241718594617981727851402576348735567120836414187534048262236114076465243160059417185093134326329030894775585168663651993933967367297086362640424879934810316946117804756838628822674518272135744691163082032406165058760057228008232714386210760853782641090329702354978497364217793256270627994692189871902782235814872812468827100976635412238595863174168529328994546750730549432440255,
  874601492111807277062054984386118348185726797851442459105334284331007501524877108499881955278029009745189232257760354372129715766920026414021565028874239209481088252342605221534582918155914832863654568912185861578021016027926856184376544080794614533326621804355222354397120749602389091650605214838161659981932095367847540185695712098187466297841771675728105318870175871888687790474108903855653785938935773188340230,
  441402966224188706988003738616964183517589118970685722296424941800239486807835354478056811054928854700374004806292674710503822807999805608278137155652766013954341744075687317834346956979393312417994696110661740323757355423372009995207398433938185969882804998027470681498928313662219455220726065943819409178558216075010235242151703922774105776173638118645763973771859890737914190739143084499125436137529982712388741,
  497425862713028945888144296405576662842149182705921204236624955174728336370411144357199847063224744425482439707769833140368672228079636602035583956680749016619280478458400775788773487884887867512044729708944220427359669011561601097165664497288684015387916044547476275016075396814845658455329717655771745850627964893505090641952315892668364056591911071156627203386604265737573312183404967438280999840837143681292043,
  867543443787480607297270774031202285001367029222591136624269986917097765218386750559890202541690464055025870441396512007493195839519138305909286349549496048395415553012884794732447689129348098248850375182951681869225474342815259185012676762551765072778118720122601032341616855446203660515347044833213515251454427517273832633466387181398569119887807605885728363870292216515413972601886474319884154553268975521924364,
  137422351987610714911046782750164185486893818669062258183228864892918860413697738135538903809085674049938706073223190067837247611653362222885336169978217007058299916759863915824282139591079422433346588027529135424549836400713286580552082770822317946966346764354188274064647612379911132932427816457214532720355250608632412537134995085433749985160432616336921355975721592122557900834264878950352033065258863065105127,
  730115197392005184789537989622425685548747345975404691798610661402199333116638544389990176688325665178820108324778778785751979067062398730604943519812309338551311461725701857570228607586038848485097667782698436160520827146682730325334639501091674693625844973985781592595206576772814128990266204765842831627420405034847113447232284074356860822211687252860711060879493311429403344346272326252527723248909436704185528,
  197106558800237679237255984118315387417656395794473946057350718066871107927804050807760840591753957798350993219102431419115564158790553491913444933645792408750009267420270926762106247215556255113339491880664870678032700269573950877102610098385707460015072288188536423760158097660076439337332304662675214352691420146800219384727244511252854454870179254224276764460263248212179219912330196494658275995050774246407532,
  148525910788604826237696147984221917853453466503707228151155106249694454444320960599234863535852494289270872060337138580742765840000365791242495377735874072560226965323116126204313627919012527520933007268078688805737435974703577853731884310940538174037904358731568592868268020286350612203739368156427088680137482797014384565379708938888534288698174648206867396473284130640873758176471101387905736844410375443510014,
  742578567318683732762492930122153949648278254930920393917439056371655418536697038488605176824117501113148754070495255620321909727881117089033352422923162800257395107999316530310092875511727622013918251471916253390102031160364091795877426030966493750049117448189678457125709387676539480195232859326542533546808982304940609401087850024152613744435184219362874238295915486029691464480095635389071066969935679948045239,
  84104251279756313102856759237050554287556007537464164911356168759951857207736175063293322651205516013201564440008892775050528469315795277202095295132397332200513596565754101912511647003676732508373850221165157878458468838170232309099381313571892636908529471912127433701871739687862166851930461659785559209760073509498996091121570851172633949999594860502524962678197896964682339966988595773457145445843797038541344,
  66825322833720992356229701539727863102284131095930522255750821589314824995347523568899135551418183495794538943928606380517639257133602088233190494809274902166560185008891437054661013546810466512054817920123078338211458017850480611256508591956857610442893980828253450623106575062126028059092616239605084647365825955921046602045787165773829654710739109764582551878543329236770734613826990564132181783678389461464673,
  156789507440108648524217962853735710128383244796292010763335382407556020293566708890174307074402207410438654132826416769516705410585934011962045027165411578021071963961795675999845946362551460609880482218728796473261891140426118361394429307846373001063735322154021165756550965802952059712105597497655300330767127730285086258090644146748717634928008447266217317060855140530916594730363815592824537788522691460272834,
  168119119514764952532359917493112948481329742787096619338651272363383696559120041148469667152116316806615985109386703555849379221389940665245795084465191801090078054931000310122778049077621539838559941218266360492128834590188346675806337622701488634144577340325053895576239762053636601244380247201169288891868755373442413129039620559063489746022244691224720699443113845774982481225624609574757565085418898862158292,
  60224990744384168197070270221467591685256837733922340194251320231185126996891255808381276862408670984485055202863608470335818050114093270993164217320745260703943299209859936272660880882473278545301767031485564852029939906712808211618928014701805820693827637360978693213809849172478565188670240375385563219550212059913723320708795108916904037399003144314285948910947028156679869274177327839348331908167265960500469,
  165488982041264754576458557768759780852243578068431459804823912786500890092874554085398811287033928918110563573155101549478235358145835532219701352270283225767788035762045073261554752385743475098293456890174377118402429729489105599380281530572238942283355414200826224983306785357038692872929741079234262084924875581427932033234111707645549925421708320371249839553237066014929367691615834387923662066875464168682728,
  614344842016017718609563001893163769570386891736303858146028750877912131994120965615449352869965427786330203780570512114738339106232170295414085843834324325654994639834193037016751559075229012911936484792390324613514283230326228295236047695831171594254642895714105982262860578371414127084842114456279916527566967201553951944650545822376966669055239867434320078582115171075302832363738271509313911672095028532146663,
  700756275191822285661327503775195478522908969002236410109078133740565225213213889380098019655659262786485861686682171087317287365320203886611657735796819030955331511702691885440543405023038854290221436587132629346725008609629301422006370472611635083132552664012634673229462752947421455171816409576966705980600743221737555628035704609665469818327151025427444423017617055872446845809187196840009064840526504639811367,
  68341202461090568196718743598384054093571081499442956230343875334149605738627818260026294898721864114741014966421706573900401504277084992862334109210590791061218754989903509912317269242126391004544742797862732376698042488118631044567448163302403706146326613992998771063687392372091178386327449388521925197406899516219598243135431525362914648041807085416117955522066653623126649586134911121362743496260046580770998,
  98250869324944942073531093477430115838539945169377840212505403949555975134227438929111430691647250764680770551665051603740471469068173326446588672167602964836263379035280125767921329286069436829784604247256184099646801077914212727165753578370419712638506383685509165359186509507143900958792840783805532954220417097104033915797385483675825673025897705162014591346096567565860657568131100366329078001624769794566797,
  614075757088358967200453452253678728147990551193667010372783384622501827067352197988686620233955898661782315633539029608787822057170696970037447920148707771661367198423234623424119207420968114351070109955922064301929999204082998035611410001700351038884660766952000429721506342049960628501256807938492456964548609446545889661700324549781511791015623551871255561320413123891668000207413340321481437221879141506515721,
  174920149805272709621931790992055966396427856701282118491862636285264788101207216568423123412265469503905903803374868840499807055828958817964624332230862966159151525229092816731779151249861127355896058502098659250165072687159214799619963834114621475085282553936673326413095367593174869778854848360175543231978386856353361404631916212313942087374020241584842752217727318197361701574856858839942955717196474328240140,
  743816774305656804134398011350338917709988039123873177416222653878344979445266231370898845376716202034485105099058931536101539841559275188084803090702653752320003521920032136742904084345196580495485360980039899018901129946365782127830317828146509323313021622425931273115355181286480809685060368400598765110781084470883401570830164534949176150164454284226208287876119678082615771119723688284688701197632132468657178,
  54069453936914379180848730173705050364504939669480117716189001728043666741254975261883165442295392857472358494925986724881342088542943373500414656620230337965763049148104463780887481771424985042195670663717231541904756562115695277853655947359520541830823942389694925227648404745553608815388853296099797367879563339396153652472596461781107604524185976061745263075643120088894370141426746908767480734679983501952339,
  183089861867561982713299340427709258515379120696765446273948524023567632286022831890354391445796936016372753686503352160505240063536752812004685439882352742628425219442863360045016641022443103637846865762703348091478032574435653487312572154614644759068434616312383061131056629293400231925569983742962073262457956479288281996654530497720121757548582004117258253728195734408410584137382795698668241179238721709386578,
  85472404286187334966071858942807594446339131757336415750778645736047481371858435890657378542329079660342271509982884335815347986354789599393338745468071301456289166694541009144356332519995497155728327416129538327583120800477022317401906967435725640197415329774627265509561910469239525433229146196322154955754615011013318248517729304765551131098882965995667600209885738132983777306337149797169432174584501780050229,
  711779726051749035049850837786231732431999165143180553849829474154347056339476603272850033702973908808222981017561899279710194674146338284189488977992100772462599714168555893968057451847870863153130874802624761172869894961682275840386516644851378934880098159192350901334763505164249138621098969800460822898730728126543500797502415089266335067732477679048269422665213069313375292744016343419504887650001210646579438,
  873773829532239501979261612628591780494486940199928671126829820298696893711919492391530165497922211247724998331523080909741811508797810065081035413615139146009075941412349737459920196793921855634653227080894632132951775489619766710897769915271115878204126852532651975367219249927434698460900429840398953809819780211642704636865624608616877862262295419812809475205444772567681120854943644565099455794497462472803886,
  33274150068342331572838283]

private def model : ClippedChartReplay 128 497 38 7 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(723745149743/1250000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-339871/400000:ℚ),(-95079/1250000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7460291/10000000:ℚ),(-1664779/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-94093/156250:ℚ),(-3373977/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 497 38 7 :=
  .split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399951197065757541643333756415354796406875664099648322596027858696463990587816865971188966937735493079126070511683909147292479502882266158134503263945600662509268533950387482436423490560784054800401471660355961560180983095236078929711541228945538 (-1541710365327031752228297/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398771948294529998775181949531634982297144258719230432811330025281989255263418672486192595002707248883822308489194283105477599403965336983032848074649726992267276383003684337774828614819120529418907914124387177807975760725269702386407378418696322 (-96323478786730503523791/24606250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399705626596721269674701054579502864764456545889793351999110664380026931473176932176186125401438815988455432436396421416718252555723501311513058923133950302006261998589505150115045260453260421634949595386376109920605023617804017040200517160329346 (-1541599043708715305243043/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397770313548372003474679185692033029344519608656118171247977979595176621558013783748473936570634297317029083682026335333438350749535608261717306675893510717060780868152467427071853192077093364377121043944923186633537039381032647582586199987232896 (-1540721474471501828221683/393700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399777724502777163414089291547473932606668965455369375183423572141673740293085089646794402313184874065472033091107110871241724016666663962014705627500578133055920024558352359146339068264576809826698381820685510646391012074086903088675562799620226 (-96351982175503791719337/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397682743765077889032630983940778962579280541163642751992035790680261472010304467078366615506306398819844160496644489304655237859056892197306303922485390654342823335108687956611981912392872941762970388378699239639150317824215928537299098274300034 (-1540681744120648600464033/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399916971397925905892812302212930430907740098163655416036310520031022890107239690078094796309638133770062342042310169937807985815399927422413544093115332932172401068819461061799243573232065019633346697793124367327292156160132604738768054737166466 (-770847424614177079715733/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397301625065148111470669862720161295282488543841046638702280912761819037233142777609804050174183377218026813887891940430674942068621979850885048635507265903266031544276924927027976609206407328956241195318291190220792446887461850591724213341110400 (-1540508925791209819474563/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3386878059878400216430657186381920979032019209870421059850214299896082814087088012114596000696114955113251974792535721401128701982575736904939476281786021033405899161511268233131672603099155194461493130911374916535390628350532937074751381607497858 (-1535782398078358594994967/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368817846974670150550295798538761104126567696286807786399720530284130776298204648695301698536094170144443488275116992905021197227381867306245921005489615531837388662488726474411335972512104048908300835664744352167421224429962021848192346580603009 (-763796482071047247179931/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389617363557607540146610458499243772916555921527303080480224446927937843951932477868570671755783122397493630318217657584238472763504842729751523728392666978331743312413870575502398248266289103366878228447735941892825895599098758917638501740957826 (-1537024503494874753121599/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373940705344318377760192418550310642136916658979789831374977916673505461911461925728865718293175743106768188782741782349838868111478260707676491384306065824099995643144476744413358253212227799341784122704389892905251683815980520568886656205918338 (-1529915942518513442625309/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3327323027581241423711508804378036475251963092086884403555641673271280415304760833274516338116277031342156976967540863989693135914987598096440744978517838148700258895574643819496543990177005477343133583766876487126058106835940777853430479742288002 (-377194270329100997944257/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400104587444644999207187363613827525524463023248816187503433845483286457172857790728591869362055843918128049653031575949292817652854579401744699488617311391577280192193884667157994342033403199552149963410756420682763819400062542179178113453879426 (-1541779943653241965163301/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399196799792243210819308612804122395490247720987673993338291593356010798347479428125539453742051501900974548183900818160384395736133124485722812411708622342065078393096042253291570271329008758692353561347646779435727158423039310214264233436758144 (-96335517621532993708257/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397666386292171771500269480252286433644611487752866921275175690693698562647333437913395998081364823318628524050863544713754267527465025226556187500802617550903514780505455409463958509732179150659087509035214564593373408086956468689971108017643650 (-1540674339368173543025343/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3326857542870577573236547069250711974211032539501663527093542735108536782267755880788485519200222899145776478393972511919748811810888844407716454298999041676762324111055182376626755748278892973009126892093704227069894052572148330093579278882320514 (-754283006351679516414063/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382624648078163757749300092835234059700610246798854138981065528816896643077024684028858123427377903706604437037144890848910605043668857715869031003923503259815818917937904544641378832016991620730044314144857349859022247470271438552998431034663042 (-1533853662376057996042593/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302274917880373548433673485107834903330855689774154087725482367135084395448284404912360118860130700426147522048307573626391056472958122229953392297159965591416559092362232068394589063498617984620903197622327082982237622940404070645632456288379010 (-1497419019140720252015571/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354522509626242947859159107243873486778818521371618942753837879133688867210502590268124188714317315470810031719240464087678076433197457801461115905318832863457808315580535430604916322532721590361437907639541586741111441092624802977827559150895234 (-1521110707505301471595179/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400016705098174312085959816707190887989184610133311812221842715868953645049877743095529204467308902284244614015276894841663812776860467393660118298646117660301471512776054464494410643803723786792582007377430985736552742313311773354596570533798018 (-385435024990850421998631/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3358515165596449353781571723969318744411011122270624169264313931403247014273171038751182323375652018135255136763144211482933260971152117437977379940079222129846059841113583443491960961366245901715838601318028701888877888808334106734171616342687874 (-304584234297438603272823/78740000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3293940681247215224419394051611404730398910764862730630818077831016680306880289174713315816616976287711430765710930156551289729270701525617275083627896559966271385024720963407546965966312185559772948245830963360970766730206390104232276146382860418 (-746819913334099620005631/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335660467986959412848168036257134181541571038475500331396849276607167151832273583126933806399824070885029228567871361301768602724164150579434127929672847438890109318126943054227863683298684626943973540790430788272011122424050718154011846275948674 (-151255771644055589942727/39370000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3282685098931445201081467072602929452903491512610973236167401814707343859096593135061897348672565164524815345440563730494672722939168400973207483220449265728333144130814222294448765495555631855646915092575425414839111066060963036003535307725496450 (-1488535979058866734016991/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396049444886061513955798346032157338214587296059083318584609242105149584775084793577372972858960547183923568312110605003450711307376252133651507111246095716160527168642122924815517380291796575542902852190397784897743259810583467115779406184374402 (-384985287924235912951167/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3048666834665849089872100313230069522845833907232621127954338788370385563935869821482596780013595976347036366141755165470719258969818125096941653704558068812125755773442506354231852707566812569747040874354122864841433499471006864591725373394821250 (-384478257385247377920813/98425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2811227696667666316686136105876900365500419194542225306974803887123290195125281211529523985568485177033966307070026119538522713281928152765794264342054335320935710998294474830396503453516769883081739516488041793931895670411755250381370780598247554 (-237970989295197229060689/61515625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3139462295988991018750385096610048830275277003488101740726170015356811191401979699699124191828479688249952090680752956291866270558708901052942613953034016163856151949277943662208106969321511077493388753712715379825437087832123382983738551356260618 (-3830299780813615008884697/984250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2744339958295781615979150890627831566086279052389104982723611290777053930051263831527970872886664647427830893901731467868569470654159161719962298848246391516539424990576087006966989785217234332815898793401062131347918814490075642678142779427905666 (-763958809206292780165047/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353600604537034596685642508456379579006913633316666537813539549275642565817381558400639346200396159677878608794093759459850028780524701900314084965224908272720599026193362524062083871842100039836254956036923534126285440692297826884292771755221258 (-7661809452471249360281649/1968500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3394273825573993094457376317453912716737746673643806836222545223895887337103040184098834767913582668766256719974170395979303040549740982146143482674382496734899279027238858638203407144790847318608046563814866205157764093104288637929251212538241291 (-7695679853588442867458199/1968500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3358507559892487092875912328270215654132800222675244556660352554836284929523682298025574040082148449094975268095369383995136213937772638089075191099043622168343334324404773041307346166097002139981671954434936736213549804681559467191982570898694274 (-7633486560249595520277297/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1825463892784314809461581825275481876405746450751666511269539471523246905384259956776949937988737494013127150618020490008240321090727275738136409558495240607301143671278586228095598362668483718143883239455388630879865305050582384737869587860385922 (-1916735807197167593377089/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3117069723036017382715393024745764747424037429043359494865967567932013317453270389497528042499328796808749328030753807515653789104113092841963447345630039427698542221088083996349394502148893066530762168298782979601713964373045636230749443574788373 (-60217749892377549579009/15378906250000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3096333266073948034443016184840818610212715376012983178106761357302025758910890623489697745840441952051990877314538668403361434067220713500604230699459972504661211903500070701195266312615870393438361697566519103733301007019744377728375995880652930 (-1532006243876483884413783/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2083169470867843357227330743259349257892672971206034676874093427447207809060138883542869321944824125814226517315346229779058378168544905659580927125130214832239643079739821391413391191127351824038097889431679245543482588678349307901992607915380865 (-7709354076740927931660789/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3120581161949007310832658938787070979928523486416175586794299623926820746937248945738345808883578942946565530129267991567226714195334182607790642685098420805481324785681251916336759495283201902405871958940147852673716830747265974344950430021791874 (-3851753085395739155512233/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2365096533238014171400280767670779266857947336396518710552410123791867038298734615024255059327402831282713987242641079456386771148943312582100546736629227557286574088573784817518380136985178398305831781662788801361091428511565473981456819131850882 (-1527775706572871685836451/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1685173427329513566752905385309414012212786343514404996639579150250764510813815995194560998507063802066382354012171819273077695006574745191758147086363614543002429745074129517691808845894440480016919842831536985903431156893894276986857306162270483 (-6151944952356357367887/1587500000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2596088300359024051294674765477509215821717197995764997409034799824151994267678367383428619953280675007362885238668947823209615927620373310697287023190667731964416556036173643334196793670971684283470693756920612426674459962046798437923008669032578 (-7647434343710319292479129/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3004198002694562064205543872523201153887101168058031988466782844042159437933808216023955006264786286628031852602598684503452164361441251678825457716660853237492270150257492018501451854089651563234516794348712083913927775236183166148235661680169090 (-762935803148714267154207/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1996028993096517729695706332479286385711032072308839512615507677464576699150048776316845363132870910553413865206380492592198224371203210880779590667954613045594382513470171930265786270552971824345830104968253381489850769510005460654612682057744514 (-1924685908014249343573311/492125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3338986713217848498316959942619874979715037646614347182142698536813456466926641472297488238883408127715521747755294768164231978050308609827354391608867528648785364086065168177710941034792754923847780594034828814866814534690532770101321540400582786 (-7570330005141645555961221/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3082426028003058878373851653000614981108539105712177547940355126042752778895080657749039084833949294130759292622010134718958301276714432157440904463301828214003970464627873051332448287549486175961856667219829077292588103730972288484003615285276802 (-7694082500167875181324737/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3067880588019535833068510652400807011632568799431765586865723914832799261408714872861647622859683455755290333530760809588844060618013231832413845493205629750361568589303987981569192283919364878899730399376536646318175823416195751320014365833953410 (-1536610001204911917664227/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3371067416250100235992806797126683216623054050732515900128291306444343018780485630130414120955732519499232292912568274477134756373797136374586555141038110641800830493610532250180585037035140842426695174883224862864898273013078610835496122570293378 (-955383126894226638806133/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2766277178794397494536282265859152390907099881758386938583652894664904926460745718584715992012940931625298467298561396366318957612257848533513273409880408669304005463488527093450306936788636855497518085657246960035535275872123332551480057786318978 (-7682869810657329687312351/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2777948652463486690132395995877752232244501326651334686089676139659554599778410169044391077217969744988944962934216837682951985708789887447010916036673793148951661226328106308194214882313781609182702626689133147369983707814684677397112706161324162 (-756315590994251347500783/196850000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090132325214546415738822191256755002048043072075817374356932746456908483074348461466902060411991373755384007788315560594155684823129261349242622969743341647142840298988121170795900906518059390150557956679661331085198422681356742629879341652103298 (-3842751617265272627636823/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2434060003665309576270643999657629885342473051402462177663603305091094625987216560750708918718867812651523955032321307027068695058844761366848771847187072827653893556776109962452143116937961507334638834522913089967401038592857860411253826114486551 (-1541086655514159810079611/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263121196679238435815069456554507165816779380463178503195952451494883932305706712090068192084666149700603189440037286900756697069657591161307326234733958901628353520056995678085654858993232639784501316471059482463092831340264420825861875338027137 (-7611680852400777215367543/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2206040816540932378899804738772274587012614694797426131096998906751384624097671215612945733187363927035541862741815916667225346095590740624888855364514380253226768757610263523349466989143635522281691799317618559225652578451386804893913895135051906 (-3839592446317575106307373/984250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3373138746374108367626062452085998485952041015281709745784866548957368397863980929975025133388503729037799812536181924967394263467628165891874434606587517653910397341716028735531883741406702316432786097684588884026330821085736383515118893634814080 (-7647761326604933812510899/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3098623572750054031718764802694563030609081940991993777071248384587072871538788853665514661813780695774762356870366104435869875823712928235088180157298606525793006744623443227602112456942643093060215764417229934359357492080312780442760801498505345 (-3844474407789622665532893/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2756596628372150522310242591214066172834944894793618464881109383097099884242953749952777979121305575749796666602137796507003675088315353159997126401394834905583116463545811535854562760133623411914898543095834883257029953093421630703125223787581571 (-7603287540722311800531783/1968500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357926348665708608842614525298024248152593435694831916330528771480037830810182606211847203493616673010129127770705551764454883217785821090693473603110695373876254384544566835540733194138862801103467934147808505297403548769317834216427670843650325 (-3806635473900367480293759/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364808312592930761254674548668706175311981669117220004075182180505459252271353128308137339323826956162475275984616423287726533083878276201432834764954911124753964009500749774974063092639025354105833963047687707477788664025041202237639015084884250 (-3814437144485095069369419/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2214002686243104908800191348735388463796588928712255372577545105544036799359140886380850059915577965692984366426472716771552054935371092731433320721542516330436028112584234587023070982542311774532334785533871161784979780745530655621037142345261339 (-3835135899074714042140983/984250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860651488488936595181488060278429770530211114453707711453842842702426698862142365431796885465812887223843149214255285837463860175795257239897816239672291979712088730304947681732711976432329834493507228576107961631446861598646350924380584457212177 (-7687114402922754385503957/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859181879876084122305074113305967766742101993971491622274110148497215477771246674297805439296204961198216717284368989641550804963635508985900652436886007336917536761804650194904173892776432186195910146765944686464057564207925067671120964110905630 (-1541009238021699224419947/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2954639496144202500657516888387064897497217688755336530046485474430218628342803225274759699509593747065433407231316275529487388516321792033904367079165135730593550375971379838097682510143085467325605913977439383002637742484665242575890549983457561 (-305582095085558838877437/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2091069010263227184301225969741207769269608705890863187402273097056658216626467631976337238549213914130953399092732053082487084989780648675718007574313115814133140348581806239021754304368374647331943020885053709275885914062371531745431981090803996 (-3855282814524118855309419/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2326526315393619231879511160729765934459571203526210162185910415108353495978101864597143571411181973609439347089992809845407298653664878567093013186547633191990376279126588531636285296058434650650852196648864420129193421531483026214444918112702731 (-48177067303585283831739/12303125000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3298942525573679076529699538558764369632126348496650374191736394656794920030251860961836406572032427872755667689726729271490420073980525485785066026050283207156742258467172191841064090514477554695820541715643021284877348333853443291793365484040323 (-3829373165796518472286383/984250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2870909864036883384121575177366943175057255733791719328250332712983688673015597481144615620345057511058518550645684710949328406540498908756147044823140817115584101207735692713254900824737444736058374108610385277001739249550166203168408698470482199 (-3817536136872811896688479/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2413202636847780830105380147771188420288914094166562404029193844975640823981533457948622389720801577441502570371893524934801618308759727017622210836551619991342955379306462708209581243326856043714520094552968096804969293545502401020954394407092355 (-7663650860262336806458953/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2524768806847755647737829690180231009354061343616404801681030820367701135902638423254833421946069085237675354822539251504115314316642754915138132461905846196817230570121941566607750529209439313515081678805828483472358123257643589087450378968129667 (-7562487650658043120294383/1968500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3233043138012949380193209828605055955719937632789039583240628690304303284843186086706601620116187710948545925297345795884354500239349526655552013526861019389787545759965678483927371910799477360619062780216065830338559851271786173910715994282443029 (-1535425336485118705515897/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3318129059884074772094285351181684603288965968386553248575347163740111294183912193856533447922531646326592767923600980002250548393344898373615935624398164500285557725421253243876994389729438532028330965059552450501744034765540863603688308808790146 (-1528224435007577712822339/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527932883883882749265578613644868463332027621238751010657520248706627519972645688001534754287834416564789709763195520239871659187292438711766381284379330348479882077132872777434643636580402421274455729046886171280473123424126625342843284497326363 (-7681067693777040488421429/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2502237247468946732234567721537427275130767722597896091016446675757464583166607225847085981089547095385241980780976026566038209175199350475349446276109253905235108175530199137487635217160917444076896001996988688647173541367835134180964260691710230 (-3835918139931531294001581/984250000000000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3008428336913596667830097978064228357919616425061559035649500637460883843019057444802931871331336886219033635513968631411669103929091134788071709294486541314662334576266359538157737629204026015844318911414863680905229458419999295064357752218185858 (-7661041264831578571771011/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2084286024675242988669804573328424968221161389409011466900118688067555588457791523834204525414173051186709884979586928747710221456717397192874624904834177521284203673476781516647363942038230865227213423846702704599510876988250726677512610095124751 (-76329556498692426301677/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2891411481865644987189348184249936116574273089060772239968576524098518351539499749936239497597141545057074514270061468240574926259185013040351760171025715451586357459526644665278046184734169779162677710234497491809035630213162972538984196386222210 (-1516908039809712456712317/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2751391123089238482734386728750380718652141376541372575032168578788900909372772818631670560397263247589184877317237765784217089946529575716470787846695905841472755699280013816028890949629363099672378507680305745981361847865555414575409995454242946 (-770940288901369927579917/196850000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233739554817214401721490519337203532333681915159112433766191211715263363880175478828637402469630972940546563546033642418915876336806281288785179583028800833082754428288569825246573781507788649311308236028025124027770578777718317945677810235310209 (-7632068374527992586486423/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2461149828129207910704682139034587730237938329623849486246333690733700627471612662985832831406611208655558659658863526746174662359233137940833910410731439925115112780267879298651061290472159196264884342187073385538696602215766059654410318422962467 (-47658526131404354503281/12303125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 444791179763468215510785880527954129022259844715229335240899414632063066198107259742123001823067724175684191693497819169288008680379395254932195684458965105132787235291086248285129354102403018912494131026252870973411777501265253806863696826269826 (-7617727299871128774246813/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2645235213299741898596404418224661087935742147338761163498330878901990934473402762868611285303070222233465843241120057087615227020286874194932316874863736004673465191618546647948937852791397656398867067799809689325415437917314388981724126229246081 (-1533655299925446422635143/393700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146611501432156861405435970815800434809382333884385522385694311384548721138125088960131173106345850448992608717225328292181418146118885008518462094642913759328236660029204317717035760312260622157491267948604484286197466966614252045841242793996418 (-7579841134463277368628069/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1724282347808677851164431969171224976800074079406596205583207195731973570610178356601059855310299221310103364958165420433214778614694803944465275274342393247083083956852437787385457741816685491783699334593697769067716472314631644650437293650563202 (-385284322671408751665219/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1991408814455542396857975148144180161217434076441143184881142946706286540949875415456664047256261988382623162942089057863233595465479998111132155088005032789604609683345751083143793182542839699087791218471542183733068448030283424335356568605380738 (-1494140393128052437969707/393700000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤497) (j : Fin n) :
    Fin 497 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough497 : ∀ j : Fin 49,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h497 : j.val<497
  · let offset : Fin 49 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough497 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 497 38 7 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399951197065757541643333756415354796406875664099648322596027858696463990587816865971188966937735493079126070511683909147292479502882266158134503263945600662509268533950387482436423490560784054800401471660355961560180983095236078929711541228945538 (-1541710365327031752228297/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398771948294529998775181949531634982297144258719230432811330025281989255263418672486192595002707248883822308489194283105477599403965336983032848074649726992267276383003684337774828614819120529418907914124387177807975760725269702386407378418696322 (-96323478786730503523791/24606250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399705626596721269674701054579502864764456545889793351999110664380026931473176932176186125401438815988455432436396421416718252555723501311513058923133950302006261998589505150115045260453260421634949595386376109920605023617804017040200517160329346 (-1541599043708715305243043/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397770313548372003474679185692033029344519608656118171247977979595176621558013783748473936570634297317029083682026335333438350749535608261717306675893510717060780868152467427071853192077093364377121043944923186633537039381032647582586199987232896 (-1540721474471501828221683/393700000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 497 38 7 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399777724502777163414089291547473932606668965455369375183423572141673740293085089646794402313184874065472033091107110871241724016666663962014705627500578133055920024558352359146339068264576809826698381820685510646391012074086903088675562799620226 (-96351982175503791719337/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397682743765077889032630983940778962579280541163642751992035790680261472010304467078366615506306398819844160496644489304655237859056892197306303922485390654342823335108687956611981912392872941762970388378699239639150317824215928537299098274300034 (-1540681744120648600464033/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399916971397925905892812302212930430907740098163655416036310520031022890107239690078094796309638133770062342042310169937807985815399927422413544093115332932172401068819461061799243573232065019633346697793124367327292156160132604738768054737166466 (-770847424614177079715733/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397301625065148111470669862720161295282488543841046638702280912761819037233142777609804050174183377218026813887891940430674942068621979850885048635507265903266031544276924927027976609206407328956241195318291190220792446887461850591724213341110400 (-1540508925791209819474563/393700000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 497 38 7 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3386878059878400216430657186381920979032019209870421059850214299896082814087088012114596000696114955113251974792535721401128701982575736904939476281786021033405899161511268233131672603099155194461493130911374916535390628350532937074751381607497858 (-1535782398078358594994967/393700000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3368817846974670150550295798538761104126567696286807786399720530284130776298204648695301698536094170144443488275116992905021197227381867306245921005489615531837388662488726474411335972512104048908300835664744352167421224429962021848192346580603009 (-763796482071047247179931/196850000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3389617363557607540146610458499243772916555921527303080480224446927937843951932477868570671755783122397493630318217657584238472763504842729751523728392666978331743312413870575502398248266289103366878228447735941892825895599098758917638501740957826 (-1537024503494874753121599/393700000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3373940705344318377760192418550310642136916658979789831374977916673505461911461925728865718293175743106768188782741782349838868111478260707676491384306065824099995643144476744413358253212227799341784122704389892905251683815980520568886656205918338 (-1529915942518513442625309/393700000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 497 38 7 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3327323027581241423711508804378036475251963092086884403555641673271280415304760833274516338116277031342156976967540863989693135914987598096440744978517838148700258895574643819496543990177005477343133583766876487126058106835940777853430479742288002 (-377194270329100997944257/98425000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3400104587444644999207187363613827525524463023248816187503433845483286457172857790728591869362055843918128049653031575949292817652854579401744699488617311391577280192193884667157994342033403199552149963410756420682763819400062542179178113453879426 (-1541779943653241965163301/393700000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 497 38 7 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 497 38 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3399196799792243210819308612804122395490247720987673993338291593356010798347479428125539453742051501900974548183900818160384395736133124485722812411708622342065078393096042253291570271329008758692353561347646779435727158423039310214264233436758144 (-96335517621532993708257/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397666386292171771500269480252286433644611487752866921275175690693698562647333437913395998081364823318628524050863544713754267527465025226556187500802617550903514780505455409463958509732179150659087509035214564593373408086956468689971108017643650 (-1540674339368173543025343/393700000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 497 38 7 :=
  .split 0 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3326857542870577573236547069250711974211032539501663527093542735108536782267755880788485519200222899145776478393972511919748811810888844407716454298999041676762324111055182376626755748278892973009126892093704227069894052572148330093579278882320514 (-754283006351679516414063/196850000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3382624648078163757749300092835234059700610246798854138981065528816896643077024684028858123427377903706604437037144890848910605043668857715869031003923503259815818917937904544641378832016991620730044314144857349859022247470271438552998431034663042 (-1533853662376057996042593/393700000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3302274917880373548433673485107834903330855689774154087725482367135084395448284404912360118860130700426147522048307573626391056472958122229953392297159965591416559092362232068394589063498617984620903197622327082982237622940404070645632456288379010 (-1497419019140720252015571/393700000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3354522509626242947859159107243873486778818521371618942753837879133688867210502590268124188714317315470810031719240464087678076433197457801461115905318832863457808315580535430604916322532721590361437907639541586741111441092624802977827559150895234 (-1521110707505301471595179/393700000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 497 38 7 :=
  .split 2 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 497 38 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400016705098174312085959816707190887989184610133311812221842715868953645049877743095529204467308902284244614015276894841663812776860467393660118298646117660301471512776054464494410643803723786792582007377430985736552742313311773354596570533798018 (-385435024990850421998631/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3358515165596449353781571723969318744411011122270624169264313931403247014273171038751182323375652018135255136763144211482933260971152117437977379940079222129846059841113583443491960961366245901715838601318028701888877888808334106734171616342687874 (-304584234297438603272823/78740000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 497 38 7 :=
  .split 0 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 497 38 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3293940681247215224419394051611404730398910764862730630818077831016680306880289174713315816616976287711430765710930156551289729270701525617275083627896559966271385024720963407546965966312185559772948245830963360970766730206390104232276146382860418 (-746819913334099620005631/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335660467986959412848168036257134181541571038475500331396849276607167151832273583126933806399824070885029228567871361301768602724164150579434127929672847438890109318126943054227863683298684626943973540790430788272011122424050718154011846275948674 (-151255771644055589942727/39370000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 3282685098931445201081467072602929452903491512610973236167401814707343859096593135061897348672565164524815345440563730494672722939168400973207483220449265728333144130814222294448765495555631855646915092575425414839111066060963036003535307725496450 (-1488535979058866734016991/393700000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 497 38 7 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3396049444886061513955798346032157338214587296059083318584609242105149584775084793577372972858960547183923568312110605003450711307376252133651507111246095716160527168642122924815517380291796575542902852190397784897743259810583467115779406184374402 (-384985287924235912951167/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3048666834665849089872100313230069522845833907232621127954338788370385563935869821482596780013595976347036366141755165470719258969818125096941653704558068812125755773442506354231852707566812569747040874354122864841433499471006864591725373394821250 (-384478257385247377920813/98425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2811227696667666316686136105876900365500419194542225306974803887123290195125281211529523985568485177033966307070026119538522713281928152765794264342054335320935710998294474830396503453516769883081739516488041793931895670411755250381370780598247554 (-237970989295197229060689/61515625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3139462295988991018750385096610048830275277003488101740726170015356811191401979699699124191828479688249952090680752956291866270558708901052942613953034016163856151949277943662208106969321511077493388753712715379825437087832123382983738551356260618 (-3830299780813615008884697/984250000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 497 38 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2744339958295781615979150890627831566086279052389104982723611290777053930051263831527970872886664647427830893901731467868569470654159161719962298848246391516539424990576087006966989785217234332815898793401062131347918814490075642678142779427905666 (-763958809206292780165047/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353600604537034596685642508456379579006913633316666537813539549275642565817381558400639346200396159677878608794093759459850028780524701900314084965224908272720599026193362524062083871842100039836254956036923534126285440692297826884292771755221258 (-7661809452471249360281649/1968500000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 497 38 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3394273825573993094457376317453912716737746673643806836222545223895887337103040184098834767913582668766256719974170395979303040549740982146143482674382496734899279027238858638203407144790847318608046563814866205157764093104288637929251212538241291 (-7695679853588442867458199/1968500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3358507559892487092875912328270215654132800222675244556660352554836284929523682298025574040082148449094975268095369383995136213937772638089075191099043622168343334324404773041307346166097002139981671954434936736213549804681559467191982570898694274 (-7633486560249595520277297/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1825463892784314809461581825275481876405746450751666511269539471523246905384259956776949937988737494013127150618020490008240321090727275738136409558495240607301143671278586228095598362668483718143883239455388630879865305050582384737869587860385922 (-1916735807197167593377089/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3117069723036017382715393024745764747424037429043359494865967567932013317453270389497528042499328796808749328030753807515653789104113092841963447345630039427698542221088083996349394502148893066530762168298782979601713964373045636230749443574788373 (-60217749892377549579009/15378906250000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 497 38 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3096333266073948034443016184840818610212715376012983178106761357302025758910890623489697745840441952051990877314538668403361434067220713500604230699459972504661211903500070701195266312615870393438361697566519103733301007019744377728375995880652930 (-1532006243876483884413783/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2083169470867843357227330743259349257892672971206034676874093427447207809060138883542869321944824125814226517315346229779058378168544905659580927125130214832239643079739821391413391191127351824038097889431679245543482588678349307901992607915380865 (-7709354076740927931660789/1968500000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 497 38 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3120581161949007310832658938787070979928523486416175586794299623926820746937248945738345808883578942946565530129267991567226714195334182607790642685098420805481324785681251916336759495283201902405871958940147852673716830747265974344950430021791874 (-3851753085395739155512233/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2365096533238014171400280767670779266857947336396518710552410123791867038298734615024255059327402831282713987242641079456386771148943312582100546736629227557286574088573784817518380136985178398305831781662788801361091428511565473981456819131850882 (-1527775706572871685836451/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1685173427329513566752905385309414012212786343514404996639579150250764510813815995194560998507063802066382354012171819273077695006574745191758147086363614543002429745074129517691808845894440480016919842831536985903431156893894276986857306162270483 (-6151944952356357367887/1587500000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 497 38 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2596088300359024051294674765477509215821717197995764997409034799824151994267678367383428619953280675007362885238668947823209615927620373310697287023190667731964416556036173643334196793670971684283470693756920612426674459962046798437923008669032578 (-7647434343710319292479129/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3004198002694562064205543872523201153887101168058031988466782844042159437933808216023955006264786286628031852602598684503452164361441251678825457716660853237492270150257492018501451854089651563234516794348712083913927775236183166148235661680169090 (-762935803148714267154207/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1996028993096517729695706332479286385711032072308839512615507677464576699150048776316845363132870910553413865206380492592198224371203210880779590667954613045594382513470171930265786270552971824345830104968253381489850769510005460654612682057744514 (-1924685908014249343573311/492125000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 497 38 7 :=
  .split 2 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 497 38 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3338986713217848498316959942619874979715037646614347182142698536813456466926641472297488238883408127715521747755294768164231978050308609827354391608867528648785364086065168177710941034792754923847780594034828814866814534690532770101321540400582786 (-7570330005141645555961221/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3082426028003058878373851653000614981108539105712177547940355126042752778895080657749039084833949294130759292622010134718958301276714432157440904463301828214003970464627873051332448287549486175961856667219829077292588103730972288484003615285276802 (-7694082500167875181324737/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3067880588019535833068510652400807011632568799431765586865723914832799261408714872861647622859683455755290333530760809588844060618013231832413845493205629750361568589303987981569192283919364878899730399376536646318175823416195751320014365833953410 (-1536610001204911917664227/393700000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 497 38 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3371067416250100235992806797126683216623054050732515900128291306444343018780485630130414120955732519499232292912568274477134756373797136374586555141038110641800830493610532250180585037035140842426695174883224862864898273013078610835496122570293378 (-955383126894226638806133/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2766277178794397494536282265859152390907099881758386938583652894664904926460745718584715992012940931625298467298561396366318957612257848533513273409880408669304005463488527093450306936788636855497518085657246960035535275872123332551480057786318978 (-7682869810657329687312351/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2777948652463486690132395995877752232244501326651334686089676139659554599778410169044391077217969744988944962934216837682951985708789887447010916036673793148951661226328106308194214882313781609182702626689133147369983707814684677397112706161324162 (-756315590994251347500783/196850000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 497 38 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090132325214546415738822191256755002048043072075817374356932746456908483074348461466902060411991373755384007788315560594155684823129261349242622969743341647142840298988121170795900906518059390150557956679661331085198422681356742629879341652103298 (-3842751617265272627636823/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2434060003665309576270643999657629885342473051402462177663603305091094625987216560750708918718867812651523955032321307027068695058844761366848771847187072827653893556776109962452143116937961507334638834522913089967401038592857860411253826114486551 (-1541086655514159810079611/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263121196679238435815069456554507165816779380463178503195952451494883932305706712090068192084666149700603189440037286900756697069657591161307326234733958901628353520056995678085654858993232639784501316471059482463092831340264420825861875338027137 (-7611680852400777215367543/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2206040816540932378899804738772274587012614694797426131096998906751384624097671215612945733187363927035541862741815916667225346095590740624888855364514380253226768757610263523349466989143635522281691799317618559225652578451386804893913895135051906 (-3839592446317575106307373/984250000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 497 38 7 :=
  .split 2 false packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree40 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 497 38 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3373138746374108367626062452085998485952041015281709745784866548957368397863980929975025133388503729037799812536181924967394263467628165891874434606587517653910397341716028735531883741406702316432786097684588884026330821085736383515118893634814080 (-7647761326604933812510899/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3098623572750054031718764802694563030609081940991993777071248384587072871538788853665514661813780695774762356870366104435869875823712928235088180157298606525793006744623443227602112456942643093060215764417229934359357492080312780442760801498505345 (-3844474407789622665532893/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2756596628372150522310242591214066172834944894793618464881109383097099884242953749952777979121305575749796666602137796507003675088315353159997126401394834905583116463545811535854562760133623411914898543095834883257029953093421630703125223787581571 (-7603287540722311800531783/1968500000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 497 38 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357926348665708608842614525298024248152593435694831916330528771480037830810182606211847203493616673010129127770705551764454883217785821090693473603110695373876254384544566835540733194138862801103467934147808505297403548769317834216427670843650325 (-3806635473900367480293759/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364808312592930761254674548668706175311981669117220004075182180505459252271353128308137339323826956162475275984616423287726533083878276201432834764954911124753964009500749774974063092639025354105833963047687707477788664025041202237639015084884250 (-3814437144485095069369419/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2214002686243104908800191348735388463796588928712255372577545105544036799359140886380850059915577965692984366426472716771552054935371092731433320721542516330436028112584234587023070982542311774532334785533871161784979780745530655621037142345261339 (-3835135899074714042140983/984250000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 497 38 7 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860651488488936595181488060278429770530211114453707711453842842702426698862142365431796885465812887223843149214255285837463860175795257239897816239672291979712088730304947681732711976432329834493507228576107961631446861598646350924380584457212177 (-7687114402922754385503957/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859181879876084122305074113305967766742101993971491622274110148497215477771246674297805439296204961198216717284368989641550804963635508985900652436886007336917536761804650194904173892776432186195910146765944686464057564207925067671120964110905630 (-1541009238021699224419947/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2954639496144202500657516888387064897497217688755336530046485474430218628342803225274759699509593747065433407231316275529487388516321792033904367079165135730593550375971379838097682510143085467325605913977439383002637742484665242575890549983457561 (-305582095085558838877437/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2091069010263227184301225969741207769269608705890863187402273097056658216626467631976337238549213914130953399092732053082487084989780648675718007574313115814133140348581806239021754304368374647331943020885053709275885914062371531745431981090803996 (-3855282814524118855309419/984250000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 2326526315393619231879511160729765934459571203526210162185910415108353495978101864597143571411181973609439347089992809845407298653664878567093013186547633191990376279126588531636285296058434650650852196648864420129193421531483026214444918112702731 (-48177067303585283831739/12303125000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 497 38 7 :=
  .split 2 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 497 38 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3298942525573679076529699538558764369632126348496650374191736394656794920030251860961836406572032427872755667689726729271490420073980525485785066026050283207156742258467172191841064090514477554695820541715643021284877348333853443291793365484040323 (-3829373165796518472286383/984250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2870909864036883384121575177366943175057255733791719328250332712983688673015597481144615620345057511058518550645684710949328406540498908756147044823140817115584101207735692713254900824737444736058374108610385277001739249550166203168408698470482199 (-3817536136872811896688479/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2413202636847780830105380147771188420288914094166562404029193844975640823981533457948622389720801577441502570371893524934801618308759727017622210836551619991342955379306462708209581243326856043714520094552968096804969293545502401020954394407092355 (-7663650860262336806458953/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2524768806847755647737829690180231009354061343616404801681030820367701135902638423254833421946069085237675354822539251504115314316642754915138132461905846196817230570121941566607750529209439313515081678805828483472358123257643589087450378968129667 (-7562487650658043120294383/1968500000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 497 38 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3233043138012949380193209828605055955719937632789039583240628690304303284843186086706601620116187710948545925297345795884354500239349526655552013526861019389787545759965678483927371910799477360619062780216065830338559851271786173910715994282443029 (-1535425336485118705515897/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3318129059884074772094285351181684603288965968386553248575347163740111294183912193856533447922531646326592767923600980002250548393344898373615935624398164500285557725421253243876994389729438532028330965059552450501744034765540863603688308808790146 (-1528224435007577712822339/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527932883883882749265578613644868463332027621238751010657520248706627519972645688001534754287834416564789709763195520239871659187292438711766381284379330348479882077132872777434643636580402421274455729046886171280473123424126625342843284497326363 (-7681067693777040488421429/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2502237247468946732234567721537427275130767722597896091016446675757464583166607225847085981089547095385241980780976026566038209175199350475349446276109253905235108175530199137487635217160917444076896001996988688647173541367835134180964260691710230 (-3835918139931531294001581/984250000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree46 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 497 38 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3008428336913596667830097978064228357919616425061559035649500637460883843019057444802931871331336886219033635513968631411669103929091134788071709294486541314662334576266359538157737629204026015844318911414863680905229458419999295064357752218185858 (-7661041264831578571771011/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2084286024675242988669804573328424968221161389409011466900118688067555588457791523834204525414173051186709884979586928747710221456717397192874624904834177521284203673476781516647363942038230865227213423846702704599510876988250726677512610095124751 (-76329556498692426301677/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2891411481865644987189348184249936116574273089060772239968576524098518351539499749936239497597141545057074514270061468240574926259185013040351760171025715451586357459526644665278046184734169779162677710234497491809035630213162972538984196386222210 (-1516908039809712456712317/393700000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 497 38 7 :=
  .leaf (decodeClippedLeaf 16 2751391123089238482734386728750380718652141376541372575032168578788900909372772818631670560397263247589184877317237765784217089946529575716470787846695905841472755699280013816028890949629363099672378507680305745981361847865555414575409995454242946 (-770940288901369927579917/196850000000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 497 38 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233739554817214401721490519337203532333681915159112433766191211715263363880175478828637402469630972940546563546033642418915876336806281288785179583028800833082754428288569825246573781507788649311308236028025124027770578777718317945677810235310209 (-7632068374527992586486423/1968500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2461149828129207910704682139034587730237938329623849486246333690733700627471612662985832831406611208655558659658863526746174662359233137940833910410731439925115112780267879298651061290472159196264884342187073385538696602215766059654410318422962467 (-47658526131404354503281/12303125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 444791179763468215510785880527954129022259844715229335240899414632063066198107259742123001823067724175684191693497819169288008680379395254932195684458965105132787235291086248285129354102403018912494131026252870973411777501265253806863696826269826 (-7617727299871128774246813/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2645235213299741898596404418224661087935742147338761163498330878901990934473402762868611285303070222233465843241120057087615227020286874194932316874863736004673465191618546647948937852791397656398867067799809689325415437917314388981724126229246081 (-1533655299925446422635143/393700000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 497 38 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3146611501432156861405435970815800434809382333884385522385694311384548721138125088960131173106345850448992608717225328292181418146118885008518462094642913759328236660029204317717035760312260622157491267948604484286197466966614252045841242793996418 (-7579841134463277368628069/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1724282347808677851164431969171224976800074079406596205583207195731973570610178356601059855310299221310103364958165420433214778614694803944465275274342393247083083956852437787385457741816685491783699334593697769067716472314631644650437293650563202 (-385284322671408751665219/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1991408814455542396857975148144180161217434076441143184881142946706286540949875415456664047256261988382623162942089057863233595465479998111132155088005032789604609683345751083143793182542839699087791218471542183733068448030283424335356568605380738 (-1494140393128052437969707/393700000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 497 38 7 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 497 38 7 :=
  .split 2 false packedTree60 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 497 38 7 :=
  .split 1 true packedTree59 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 497 38 7 :=
  .split 0 true packedTree58 packedTree65

private theorem packedTree66OK : packedTree66.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 497 38 7 :=
  .split 0 false packedTree33 packedTree66

private theorem packedTree67OK : packedTree67.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 497 38 7 :=
  .split 1 false packedTree30 packedTree67

private theorem packedTree68OK : packedTree68.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree67OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree68 from rfl]
  exact packedTree68OK

private theorem numeric310Clipped327B0S5Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped327B0S5Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ))
    (hk : (453871553/393700000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(127/40:ℚ), (16/5:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient5 (453871553/393700000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (13947/62500 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped327B0S5Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-339871/400000:ℚ),(-95079/1250000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-339871/400000:ℚ),(-95079/1250000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (339871/400000:ℚ) (95079/1250000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell5Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7460291/10000000:ℚ),(-1664779/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-7460291/10000000:ℚ),(-1664779/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7460291/10000000:ℚ) (1664779/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell5Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-94093/156250:ℚ),(-3373977/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-94093/156250:ℚ),(-3373977/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (94093/156250:ℚ) (3373977/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell5Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩

private theorem physical310Clipped327B0S5Grouped4Support16Ordered (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ))
    (hk : (453871553/393700000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((4607388153/1968500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped327B0S5Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ))
    (hk : (453871553/393700000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped327B0S5Grouped4Support16Ordered

#print axioms solution
