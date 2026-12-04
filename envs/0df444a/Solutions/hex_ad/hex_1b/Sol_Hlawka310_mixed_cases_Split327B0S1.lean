-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split327B0S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:52:36.896528+00:00
-- url     : https://prove2.me/submissions/e8a31935-6514-4974-945d-95dcbbd09f58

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

















private theorem receiver310Coefficient8 (K : ℝ) (hk : (291254637/257300000 : ℝ)≤K) :
    (0:ℝ)≤(4001/20000 : ℝ) ∧ (4001/20000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (4001/20000 : ℝ)≤(2*(291254637/257300000 : ℝ)-2)/(2*(291254637/257300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell8Anchor0 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (3/4 : ℝ) (2148431/2500000 : ℝ) (35109/500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(217052691741/400000000000:ℚ), (5445865598127/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5445865598127)) (right:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5445865598127)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1085534774569/10000000000000:ℚ), (544722706453/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11085534774569/10000000000000:ℚ), (5544722706453/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5818199454713/5000000000000:ℚ), (11645789004351/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11085534774569/10000000000000:ℚ) (11636398909426,11639738617645)) (right:=powerIntervalFromScaled (5544722706453/5000000000000:ℚ) (11642436125751,11645789004351)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8586794760117/10000000000000:ℚ), (8593723950027/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(127179311567/312500000000:ℚ), (1021099799649/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4084399198596)) (right:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4084399198596)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(814151080927/10000000000000:ℚ), (5106775373/62500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(174773705891/2500000000000:ℚ), (351089742643/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8593723950027/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(351089742643/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell8Anchor1 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (1 : ℝ) (1911923/2500000 : ℝ) (1529921/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2000499999999/10000000000000:ℚ), (2000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12000499999999/10000000000000:ℚ), (12000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13075840654571/10000000000000:ℚ), (654124111807/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12000499999999/10000000000000:ℚ) (13075840654571,13082482236136)) (right:=powerIntervalFromScaled (12000500000001/10000000000000:ℚ) (13075840654574,13082482236140)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7643809347109/10000000000000:ℚ), (477980740597/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2000499999999/10000000000000:ℚ), (2000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(95571503743/625000000000:ℚ), (191240094313/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(477980740597/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(191240094313/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell8Anchor2 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (4/3 : ℝ) (6312193/10000000 : ℝ) (310279/1000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1836255379391/1000000000000:ℚ), (9214352441139/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18428704882278)) (right:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18428704882278)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(3673428886471/10000000000000:ℚ), (36866624117/100000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(13673428886471/10000000000000:ℚ), (136866624117/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(15842355670149/10000000000000:ℚ), (62026481017/39062500000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13673428886471/10000000000000:ℚ) (15842355670149,15856163529203)) (right:=powerIntervalFromScaled (136866624117/100000000000:ℚ) (15864908852489,15878779140352)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(629771338943/1000000000000:ℚ), (6312192585629/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6120851264637/2500000000000:ℚ), (3071450813713/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24571606509704)) (right:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24571606509704)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2448952590981/5000000000000:ℚ), (4915549882267/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(154228015223/500000000000:ℚ), (1551394876057/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6312192585629/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(1551394876057/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords : Array ℕ := #[272876542013944142238704160811581453085817180176581386680903649537013355371000178386469964958378135826428336483669305457016927304362249921273996760040041003322000838855459385373526632318807857877723637982780266673790589297988841378391929423992303031129642598973201347768059017907512053378338898824779468134872431779197505913468536949703810681724311204658092691167812235917386269700739061899412958412762879648951040,
  835921382206214486924683880312038580934135851794611726730062593887534361353391995000714424674715485074109286984070606194994470951491989180749819425758375262465140960440790138224348036248824724208364210013671967564318152200562611428431077393092071378666996943530116226022876792921616396057795505994540701743861035436534771640720576877038668779970688071197770875650166982414848882264653874625004357858739942411356076,
  831892262198175795679952976726077912956558759591511485075236961133028003281414578570029801471203801725852722582286284407506007931315518614678873562281724037347816568458778239932633897875499907614760082317082804478058211839473059691315007443829251908874531052853802420327629657470460429266499979294769875600056461253991009203540644254631583985508459348486042752138704708354613583530932756666881750003014687434603969,
  209141063743565947157766329352010344018234691831558101177387717478431569822230659415151336906723754419728873443827940010724592124003120184295022062657006013885429022409322405381546419277023414379656011886744943804203649091439333782784881217229537290440295598806986123715952198387564148978167829190632298854405600249617480176111885808470045610614185963903469755668794140887544924446970403618273363082354794953822388,
  370643500362643810841808429338577769659022754784774330452268806894001133664518229571120622660597953225657319938919769803935680772833700887112077047349082360986201127899961842756441594848571976473285059606430705221401904736381992690645026853891854108895683560693045103462679476903149072390886693453365033439738624807178668017617003550994439048838579540631983396214989811799783310291777894537263689145750158625108081,
  177672819342097208597452181618659541942802556253206163013593606401262586349116198615101789107620171139155814920278653299060960150592545283444862613251571327506413087054995691995289798686603589851783218472258501023178755048286619526919572496258189680680558063888363385690003838161321800050024549520213572593189706519527806297983927275420497521548712577827499222344644359123880351485858694162297476718877989771662271,
  606695327984334494287840283071442671112887606414194472795708345183593480401998905585467334157967559559142326249466676459191337729483272948248139676689542151233584277201233484042518151144383315772480001507713430536785274160920408788935195756381825693777240382792164356818637238633682187011804364359816088955640726230739751707357837403008067261827678692375370591442303440944773823855901192850715898256199480021672670,
  159166894435649582193666249642500291795131544404556736697394780559459396616142317412583861694749139200124794670021043536457537863710852255178345594193419047583273489655394957923647343422955208700436631648039017033523450127210577758799715908920630545553796254083305390624920864299806272019655995782655764528913841751242050162364876635047485424271212307748535167190229008083424096095357716282879750110906759132015081,
  824266143384972822178680286115980579118652852257694108068731645634006205063791944413103256715916468205753583075660268277548275797095045049133800161759990744376176524096088509201922549325254260985782024008280944587659112307612774205983650838473262396840036551792812303589900881411951126188938199204608563273137230192779077851919367486917281825580623518948181704473098137392237007664010448935060019175032197800945866,
  611330129629086509829590881196380739431471032693407196448372457179948802242194893261637914524332209456755855624283065295086610350831574894182567981622714338693115427583831023790661117212641498557784432058706980238374512439821733593108184116618913537182200298511186379346299013879003708587417359149837583060051192023108419114005624760159799762787477742864730872232484463980338726452910283255763971652507421256219985,
  161050603025470762553917801551943884141447872129556740643586611639091407720397897664298431431664489961118943188222523680488818225079711127156958660475840213129812697216105540318530997117295287085514518473714456269183820002433435234334160173626136841479921261332415063440708144809300292853476681636315894674261552650404126653763950080271139924237218434988937847737171978440134490591198698938753577618969861700660725,
  616940647860300930050329289927569530593616115855630919520611053147487556370455164151114977180470627770160189109208466946964872475126672354773267022371672047661100829852349549640200132645902135357039890564422575274319591179678312981517664732954857784860999399767076396666255923133709037316579798702918628052766917269345365844428780315109048077540840961201336212647803024380793196759406185807758832703002093880633317,
  15040710384733367117397482320974955242012407612887604249506566892405304125683256204982081479527216288517884683246328812678911009762542466529038588089534248603184102511267768729809562876440428616254500631471163461410519156388938367169265950747093740044821790195141411467129291015622983880373894811975994035633400104200079421551908496142247654836043093905653513036130211427756490401616653714950369022563289021550625,
  93287272421480761915390678478815452694265492317067493761650088319076677994394555913390946747330934924876895690220071061506027338937972055926415411057583735155410050737733728137958707162582002418416241594145335090356784733266753574373275329164942010349029360726917955080447445071935462792428705719548669797201516762880028071421546512535812402565807666786258676367771946230057770112709539008928225225749056805742796,
  683062827401891751089238553394669805320023686205722825569196945758182884187120005137635861128942321724611319036149902344127204095375236161405831704621393009712785857056881334062815411691548434608926607401811389101072076244617348462369956092781702067988150913096890882566059166147084361078274502568700481764125308597601630886351679704433399887321463043051115833098165320835958772103684499642597130530899656501633861,
  268810958786747687617430062873287237265359725528213428163305891655662550667037998173020869007318384599652937144247702772566964006768175347422117395238760081446918980063787975355065517823082724327628365521751049122626760110676030200185039916127813506632639587793850405493408300879934644483579346002993088787698144075085845292528745569297109232845122118078408328214642927255557740692275506381474170814085635921520022,
  25668896979889901698154149692658024157813665079681240275661641930387165171765883776846986734002216954405169429374810868703937064545414713575372964290506919602299464401713316359454375364793661742485079435707421905771390982699973392992536424778205681237439955961745562605135172212517151566715800881261796480377866316264874900433129969330632397414685848135412097481368047042829220968992951259339194316746310085864386,
  19513077843758713447034314284927132817600735935187267944456846384914839876937015507936911456412550708318063219148866141261107025764749512578908676034680851426157105029365268239881544557169158391992685915149304552778709268814255801719045359534861294287483035521076030838290445885705488339343301614715374984681953314437789151590977312796047601426361018703387873960613849452488529691524954157071766558060993067786509,
  259867499822121494268690175458895547656796985660007785278180079717922026365833785652891616707645767675927671913883806126752651459185591009946034083322085835829248998799391286458102854385109583597853216699831458167193684698380540572170368676481347267870479972528367482290105847748979010664065679122029427321665860955873189588655544382257258932188560234303656849599253183028644771976389771611794683231615025012616387,
  108157718144940548299088846923154772835692822278840601508206850497440972147396955123955050749771056118417547195129187193285483671404909036784337470346710473988856266464451988349683412958869238366488502313703330917076129888402732966188343942791186855016762480408983909111022311071325036892837005878767720340088062825451170064941680308058389626530318321597247743403144741086218072976858951975391541264591617510333375,
  79524981401013520433180648978681918703156157207504817672785111732639005628701945366814016735032018755088264802060412059917271858981376920405234964099139338695921800525074153231067966379306416139879008543716109725011826116148122368097819880098034633077392444614801739351337353116605989646046342987619409028239301502117952642924860462910866992341825799716487072326594208970026995054173540473486122607659848497811967,
  191822067928331636113290815520060318709060221982917230579694674015987700731565941194438217719806624205770388210703479140473784938114414157453398231194160198285794954808030749197565728330446673109995542026297858905315869309478401039210021919741090913418819315426872692581780126117342094483051208304983850523792420290638989527716297393908899594754494071224525266317324113966814493096499541395179629591776546340148508,
  183215471452606503078224684122778765711660138714737625766462697042281796720913518335325676612209365202298950729846699621344892139528884161125578942200433853464452306260267476673294980295624311614427016500222012208059067566972834281407560053206989757774048261071732777909781121858901178370007741112981075882859926066071761370724798309098235078551664843980731024536584497242673112728353089503425160183725532264360449,
  133694520889136675205674310463068425984238593581508662636215827297796834704913030857187369787117201593204051076208125651432690157106677138104132309255624704748528443938364927721885075271263367120996743482076429381930763412056707110758409172245289411619580935167846680503475605257916552678122499066640433547118647097143217191409830841158687550427245626153506265027193535114807618023230232470665521922659473581582655,
  631714243141077775090489251077465651900744921995357537236457023575111728210325303745846753645035808593412541443007317150774532893141242297033123907540366940250860066424793390084540661843300808465679155287996416159776822024666588784385546660718433597540893866961654127286689992943279736147386419660895208682660537105723338356193160316051489720346138959754420530094953965299874721004473362461054125526846737160747980,
  218553492909490131343258110469315563691839344321906721081696606224694846907697512857584770906095881572481941710079706280914203716810670165255272506767883274578048765799232662090502903552333018139339086529313903169268674785018256334773195462689254779567668540600276794098800074097414996687779583710046577861510405514347386264718213285304845840385378041776138428301461153928287735875437354838474804115384799374449560,
  179860437708039353132535261469404308901407126404134199739839778917752206187380662455814892635475637513024924387754541213112876020721961812017850824765204726824794620476708677331902697838168139789947899190042941716933141973608996356069079681460003590764148821803178743270215130362674921706322027758705380279485451276167358937673699920748918081377845082714745214298878690280377795249163237031794111408550667141794774,
  156125027721537444765816806580765169828201147575345801445565141844605762252604286169817842839436284179168821301565801233155966536698062754160662512502054540340759131621470131436215892283968628633631139180661519161266755419120654662871382073051541858528721562172357023466065354552630773618945360707404340235076635997784612011875429774682005045760992311208269484081969314928189016323658322632199085606176116983008343,
  38377477238116842300151802817001730869940917851871035610803693130576957892470128598952294993093942264380359452560090179314744707103318980038644303725950973579146061907229633304758116411690930881807338175335867447893361151382250615191607025916266587551751521379320034089172338767164081147013222811519144211392652525747905030827723222137251390986354920799888555693009241746208659655663462391491545347752070755725887,
  155978511349467082290098963273090358125077876406075748148987893597346068154890038433184004113349300472664675800302849549479481919052618152145158469012782543349498760603917500899229606286833345315990006316458056532846032464392659446616242316422910834211090927105050356882225684245462493982658777254007974186850375742489875852203741676793787565532344267055431224574289274762864553094412695621708140278293811339583632,
  696182498076646602165506002430389639863096449388859361459495260350474757637777504409346974564748772531668781140588137805062771435949813259452511433796860845201240913904562014922522232998619575884106809806030269327819087922475067278549899855998097006392641142470182580255918718297074591061718099838847061128227054274725292834058881333381741608452137037479622344390609354888244802638824399417995911884645572751048067,
  727231807666843333404518738573097119885029754445758665158954641313975067214229828586379687689563078773791106880128112384127149245192813634921171078239698369310723723052035426044875195034979343250577097938750031993793506988139063573079150390105917673836503365722415592842649548489883703914779095106622907746162081041408279144538542646062886582018841138883891107014554740246202138160605987202232923644278015754559218,
  24298822017272012341081678429377732810306478988468282514504272613300112080949]

private def model : ClippedChartReplay 128 515 39 7 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9733058154889/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224395364683/2000000000000:ℚ),(1272337765939/2500000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(181615926707/312500000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2148431/2500000:ℚ),(-35109/500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1911923/2500000:ℚ),(-1529921/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6312193/10000000:ℚ),(-310279/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 515 39 7 :=
  .split 0 true
  (.split 1 false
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
  (.leaf (decodeClippedLeaf 16 3292147818866574157828827889724898825386719135010729072084227706175414555926225079662420117545538512852432190152294378173449462683299524334478136075071246302291038262313431146263108299664691668820755457732112235490663210479942172690555052707553410 (-4878135135636517958550597/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281935598481030422057944144121504944308881847941477885745018941964499091405233689386552572228211783819165459945601390317841672283599061547014649134150651953758097023318750316999941947494054042374342633050592796464626691627469483869848329785311360 (-4863003142478117946925989/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267321941584227561116950137149289176412160622059632166984180253593976707647523003929063732968652441757643519657421897776171616328805421160347226338957395868613444803895716726395273606158572771614581644458228690758045870315600513302328350937534594 (-4841349413848649393854743/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3224046580008700215828312207090907295017270946139914036318279485171125166932582888639020961973670613346173698575291831648169366789351216158644930142023242292539458989446509379391904292049498060015471830490939017672319946796508706078473613448036482 (-4777226225583578654033427/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289323003111651934423365854823804597339926490526214349997492561215522446410542405843140507936008183604071669964998878069284358860162558063019245847774838521610712650672920477679380645793226503535891019425188036882330233746688887425993929476042882 (-4873949419920370293964299/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288778231541871389649019522199549336605885252075896105030009478323083285770402723870184351315991258642834893979710461917471806654868975471235651970761711808935470647668781892208276264302206907465445185399966857982900773850025152842565269742846080 (-4873142234801042611742691/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292141176899073129650670114042902716885395825830312598252710433595461956567562666495751533450869232523453829106629189487996156959873036510225631721876261981251786346526732926629274725170117914117615191638050468763930346529420892038449957766541442 (-4878125397583861185002991/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3236268243009295484025167663847026164664565142680738881561446189945738382858494934905138789267673921789407131200327337558197095353501156648993251865777395834224548399236628165457030058533234392331086260021582958270272670476028699209015274760700033 (-599416971035603508706719/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276047116610444895381238047181722123890003204355144208528935719133056256899149542659104071259857780609964062631664814572800399615058451524244428940837719141676424661770251303893834774586673750410910579438265138024606145742463859088687159762567298 (-194171117986263868865571/51460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202621025430081817822124106277426196164653827839990641491717607209024269404728208954458961820903977206185844186016770498528139416339311894841791400217873363178914645566292140167199887600930098310865662803324532751178322754402586423783816832995458 (-4745478857806144263732759/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3253785794144687002001143192425920984961980853125644163149612196743886585704407435990216624093005518543673003549772380025692852270050660169489481224873889473281000807038979824791621825587162046715006611102648266821031489661710980915874027045650562 (-964258449895325254526637/257300000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280308238302368464097497603297833852682099441352622891113729020988253581633331920150857018396399634503681349922381852524845917310451640819973279359823060773450838610731473174929957013516519045556176257208130234158394634043012708944351629996314754 (-2430295877647635438013089/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3277896370597519364621679417624310078609853792187266769606214259956056196884790953050351183716474294979872633183070304307591511782703983604895669080319120498830089577608174988037000749141670170421329160294082740984868995316888208983598585382617218 (-194280721924967627247387/51460000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3197803723612434220558151974998292295611658185524353531634580665460580660341235981343282756931478175668402525956407624485563774058018167162675786312945236529523300257632197211740702974398859224198006965588911419684906363492861955277279100626342018 (-473834093641624716857673/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237200280354810626358865242324447280289550196231982230005561781856748242557821926709156085066612597070580489188742791907923907898723989015148984091121026146317912187794277416553744700020106713195522163460233756121167658294238726082500580904026242 (-1199179185214891300458339/321625000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279263391697053759536370573363738948882394699569485985405377675988626928020717023280971510814037821946910682354820593240907695886957249124576526922455249733247033109390237636907879487192739580289551756602862378247487133797626330288150353629958274 (-4859043663758180651188329/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3199689208881056807338659069888616478069055600443371214374577671554549242190359537705528392839060914216346362797226164202985564199754466971687105152658096257085948258509397151304964777799231844185233766201608222644585011533682077111490667114995842 (-485314908336996061156089/128650000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2537302538133196337616659498500571332267720886470547143021935562146607499268412799721068094334966517594557814903748289073570164136028136792315885376727921247693549705576700913820649187960178827749278554523434526349091182771826112049208888565457026 (-964225887456572990764719/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291692883163118664883430418060293685375013444827293889091388226380331793908065746828521534178140821218094744886106214453707224891717024116320553859936076771302655482306361594643852184821889366374937476996815634775053332902185359178206564146495618 (-4877461097261092995696813/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2852144612794601770891927874366394691354457591696242036286115630962858954398565385463703270122475009443878830291263157923086732373845122807675093904551966670551941455561317478282275333894390721459899967382245245599740704720761228682395017373540482 (-2417769103132965811328223/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3010190307633622368677497484223879807029438611943123983485881396562163912382200088940885043841792859182006591622696136920556621729644192161139201236449238799752427026051378343731186249596661957414602657683874769587983368604389851415009402209083653 (-4856523770350371417142233/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287428687933291861838306109153937597472837339111709348602861986974818369253233011293071626124948134897259901413752310410915218040113757134636383308983378500007624776543185392483900966001664259275622146553489235739079458894093132718707598302269706 (-243557135866753496112813/64325000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255938833492428894139869550520849202803488671540600180053447581820117517247837133805216190503053876567572078955094552750025518387712407386435314070477913791854702643861748075785516900074542004812121049606129333379142782566314457773017266356453506 (-30153015817464045413151/8040625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1948689945568914986028778328476710951630858555294232034614253574720410095117853819407269920211929481475612978956071749858195145052018089518604653770103950697907877708400404238813798822738847072597894428994206476508676651521319070769072831117668482 (-4873176619590733117414203/1286500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110474197213163740489721787020773376747678118098437738591633853612939657751193617790233356401839728592522081780547776235714355653525446185312615129461314952189791822914645525586382404608395862581030358028049394667284613867544994524400295860498562 (-4789299895516691813741931/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3001171661831563783743271019202178898040546265202402145341890765399692273761155577442765455580556162338421393270329931937988467312419912505438320355162007683018211728351410010303867545731695219369436210173876105226305156398342317410527040832000129 (-485529573924142246813779/128650000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3248149941461540323667872231957688496077250363656102329901906681876528896182009567299342268657356429673307657715004489974379335608501061759836532235645507909405315339638486553517807364025718703657955406607213924706005084198846389695911645139509378 (-481294137148225970251269/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2359009339327942341985329326963215313191548421959474697569739839665739450721968100156805359716009062592309886011837016453236632348263138373888414903156426118276866803645789132675628935398344379172284968405462215805262593426532165274971237989646466 (-121382032518152611622169/32162500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2449670216156651641009745767714036229581540306075158139807343502087033097980582980043924841165837230010589850930274460972769778769294475807244768150905197043128966856379781461129484676303773873911651978559393170298907503242972910136695817925369986 (-97432682723667158945319/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1568562149050055506106682411319258081882563351988906099820831994409634713512723666739088303056099306034027009466015596061008919522677176485833218605853331908536993091569680614260696458345069448133612629988692029040399228044582057322538451159134481 (-2432424115541615013184293/643250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2890566753834110447411541938894947645035866802288259836970179245975001633391930558413072393304801013556275909259548595535224475213491241082941202311852304309862817645030695070665398749939381237135340941655436341810037372894111311941979999649620098 (-4843415433213419636908077/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2951363990335638170901427936613062401494992139154824335829980666808789791123676858968020335790440037706298385254799284961473802991320863694114198910357464747224088936367725139872864168700982534598842879848096453255581040193764308862969029782630530 (-4849369231876472447399991/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2059766850009877297619927346163056690977550360618341290095317905479622136472781726872116766113429781676152922975030293802565126969112204115024892911176366113288732555227177651223586073963304935545433822958780759382180920592927067211088015967191318 (-2437430586691522781303697/643250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3242363797984340767542852694142488087679263188191739323114290878753301725039242281975991599515634518102922300183079422372322570835560789953753945905725306740940831370715260688709277824179207040904709532151451224474154392102794361199323965305778306 (-2402183826645043929385383/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3114010536992551799272096966783749128008951985815675308180033248710440972176629703161666955365140131890947222150827189025166461993883271343917337221728519152883731782670558728094055539636121599336523070445076005837117931125530210031717388808560922 (-2439046747272083955107643/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2806122732539875229339783327260775908444384562103123136463409883538965502923600313030492948692357518066208201920784722901932117335364877827502388304836154299485163879756901496481778423109585685935311194696540425998909198963466172837531920805585026 (-2431460125442088596850399/643250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3130160129338878825499642621358328816894022914450455658570800383447648957775680972060195753146040238522283475471621724037436343843228296081462482729496279102511543604211755833271298413995253495219524611250231736841305835834845835801972421802152066 (-4838361802186825937706351/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2333790075240986342807673152394009387543768959843539582151196701649672818800989964732177417483962674891579388976899036079362865307309728471764131883716955988619047374383063211256621447242257406580076760680416726680828251959214877301127267769749634 (-975547225601886658757403/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2822122372702256887558402466960859915772754377462251891417892729502359204371767617966803147304971426079263595257582851450366398658135685074008051895581760279153185321309219012215482502111364797516177582427853767522654366244713337106278384689987714 (-300455570294473239027693/80406250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3239622775207661776833814719511248564737893449819427535052157431502810912140030895351540322604312390503737536605034250090849501995688796397584909347036644551949881631215564232600955659297045908725454368423569558765617937409217657612454599426801934 (-4872551844102062201506287/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250227887506118069248075540470076150303149717917567411757758733580315260464507295719055650481466062285457729899188062299561666907735531111765354789430239525756589775031579545711256185669739608187937535229637662941608515907575229378484734092161296 (-4816020228074529929339793/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1674124371132643606892872363042366401493451815650935798400468961467568562857068344040301075658922363359678175079960641056476205128195692769343338023151363971324455327035925192408690593441665488548228657133716058376518289715673208056135036797006098 (-2424351996337717355404899/643250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279145373050978187905364630131772818116324666184444944799884045173801383031047491077979011791900508806976846133064697754349565246610599280736801562038734113436797503788786119845465249614870629056741379020884717313863595424828958362978345781379200 (-4858868821963906092797757/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2632139701798330937510559972178747127557280030076277696013775750775095533883531840736101172754514135101689459535117248222531413056222217921543895077670159701197033714499360396816635381792334308219892259564010995655764733710194121361319134339653761 (-4861297486913184596490603/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2878435291356878353111565349539838896286110873850629138816342713168837843867584296308561548146022244669210941670245666266075857376461093823419119849669354044226537611334210815011165702054836460578715646389583695337094960286470950782474524840194327 (-4830632302069034825860767/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258710305131888447122504327581921665505245754533643034242824136059562139984129377545919067867452285579244020613650008934637619857229109350458466425264224578329025208506047857108887029784019480637055273767970445113560675193916702968832430642397462 (-4828589134512192360743151/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265113760882757877634870846417932626759224575620649856793617176944702788661604638254372391916937247558080540896019545022738765748393724074056099522979324892379701610233971548295243881409462086344914875343339318949532515651666183678022679726145811 (-2419038701484230885595207/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392364206149364350908107725834466807043866052347179094217976507645257115233758394775304925008173087192332617595876859058228578423784429895806807313356409254707529808784681237815845591615578687347810857405770625420923228181671148054269271626662164 (-37988770079273271070401/10050781250000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2667926909212665319695957402878576356298427053050518699718026687320366651992283860355424132958447880293640846654569271996920808882253269189088108579030762898703266433041147487501571151663586665271672278578554415868425083936262359522097870757699712 (-304447606601643074614797/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1913026435031696854518392366912502788210796678874291963417184490352551553251361385223018139193936311298472720384412018169238233132380129656750102526939446919591598374088330776094714307482617859710722367371355447994100148332440094040935044732399889 (-4868862294361003120992381/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2054235054817586981095265559356902655000953206535580195639338031115579575945142800931956335060601310947187862904160818986480989341027708231953224340469398707799895514451377227250639925495860173030297004047816664530743389409309543066377333867159683 (-4845254757996680385785019/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3003212829609035029548789554828285326849047437675290318677050761725028843605318412627298002160725104031412533804563368189979341026271295479913199146386020363361064817755159808185736546487412549930083643303843238607714028079514964038834977092800792 (-1219345986463288891581627/321625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2585042942826410198398476195035705950885763360340281864599032267626552197625033130933074131191728104458558012619368112778625639614332704422418734011363385279000416058813014912329541738201499691172684064053343465693705965571919190698463015456350483 (-2435686133345050687553451/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1296165789105911633772212934672708425321206445400831770206843778924858233287484422717559252531047549243977712728008839116866583057830417527936117132999263998122211454687913257261282505448488630841182436586802689763124990045087485038785463864996116 (-194795021751777115123341/51460000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3056009386480636667491716650583013696323254810904624991634921626824764763343697524655334124308691575434271393475190754282758812048018027897010663426904942508272649821126905232815405769249672081372029137785372378587881716131480310008321986328195203 (-974701647155918868254919/257300000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254072570859163857351237677626117941491299289845986296903270924125355720821315504261720432740635301634298219003902683190082700085647254514756319077940585935531856891871049047950738304145997725474786454519417021682224336725007451900174302410240131 (-301357317856963038562647/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2768235647564742380741877511751599485192995467451528327815197934480782860455225083590495792829485931184331732989499647829240881300202128716487644013299478716797950944096381765214741999743705687662175493693908387499366737207598096874398003169558659 (-4867915541975506515856983/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2291169012581685512559855457903547039171651901453114895619228616144331528630953975528351017247719626872584684759642540240436104155121038245880773462643998800109880452954432448750796197061900706246549237118463563516089916839031170915207930098282627 (-4786899770957232995713617/1286500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3278557597997492426483808515518811120892285869877965657094026115985093071085843877042520586027884035762850039513070079753942315771239678782123231265825525388002789889704161237326231522737855692672670820682851655287616913981797438871669441760686358 (-2428998906254430148151907/643250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2839173735859837135517276342791286397774371008166529171459310782314116446252024187104975675351085429102993308733772268119458002810183683444881509116250672641926155861609787669167746824485413199387849177449313066190581186586138051255538663489786134 (-972726551089658946199521/257300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3136842860287987444118726395753623071575892398975923666594316903847414695983086244455294369779603686235179506749953075749081020926051431457696523788303184150367938821361222391080043266722219777779652268494072168741664076354189166398287127569604883 (-968442024992510381428467/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1144919020576879401420530144226760890344829684072560893300912205114520718083836904468836201032790752259244064492930672249672920741202666570547554267629463803861206015490871486288251783764205131504478851268518682836237940993521498767656529745821988 (-78015653792333025372693/20750000000000000000000:ℚ) true))))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3229769585724238508082139670717067910357082651822873010306430431993257622814318489595898762810221753667194826036596605528446463527180978942824692755236209102446089467932339349617070459464988150757776802032975233830279373870635060448512792058908801 (-957141247449944527364247/257300000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3162867365258507166082997286450578594866466227996119378341763713282576229649147747972290349022914381429964006645344469304385238685278760989774346496136611365759628031389311116290364230532772768326709082634337488692505483319968274811678880143691906 (-2349488487531216428374731/643250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3035735887676886785762426032206754487393168793795428011569157495541458480195876000437889381094474180533115658397041079823364700744476690134125702294669097263027593385411731618933021415902700045073370819128212938371702507225557610562898131360305421 (-4858790076968897743346703/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1958873826893119248414879618140411496212170502915410371994662627580002502977101943760667201030881289505239416079907644690986059167489367757299367195903463185169121009525841589901695480713842534289535218749079920607345112830542502443368500030939265 (-970037323723163326503507/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2407579260644764575035007180582688414618696789269697834182628589509236778443654426750565606162403816855775471975202632308546610474926936127263476116584087275118675601910040575028633193365794902076467027526796918247841451529587300558147585816023308 (-37847849410840926134961/10050781250000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2089296204019748610086363483104876958664096513076859621442008164837160136605043989315368141278938857193758978342186863165483246158116501330209868713569343160661807938580812977252810109804583707861799554357080045781861195139518578082701563767136386 (-970091323661421341288961/257300000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2905307858366148901474356166941722749561577794183304064922018151078238494514070610861071301892762452744167835841379929977760391334701812343768632580039003120531095481547778024475693927222458652713194327151988287365008187709284604056203205188817025 (-4799368999343445221109177/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2810231662011755483992275265892967092224113752939761122558440277514073315549724924995502640479294056823357676924440580176989253771350288466063722825020784309418162540342879715060333802594310287974853253053208532266984763087356066059714691596038273 (-4797296083537705877017713/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703935683174686270728970161233155622804584003823846465254223736431580088690615520937880014472643044204987862389557713477366977382399822260911888382771732025887004747370008046400018156486380003324677582923457094128694020135277774939673055124980002 (-4839070433697173027902671/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 884933606683658610499568802964839544114273674215806712364561237850125460888564886884476878559604477175979520351684452356248151252699020455052982281278753179598669695555921060688830981880434562564864329098048597790416373983846374600235528537133341 (-4794729637472465800405923/1286500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3234399584058344242141232914715454160551410711722793884133472610131390381392558674205705977833953246604990613608744271303220532510558555809987091201752077369014436634105209515908215825462337556342172727215561170118827624307319310028514746617507969 (-4837816977036880078238607/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2926588175255400766871129551233070784216803238868565995230074962631192670926520972732087890141020018636663976894678433854027242266078064854243983294718053928753476462332315612900815272644662395492307776056669296542480995019671874122852481892143393 (-2418446394032865309496779/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 668355950918162077879872504506959777309735808712741395520023787876325509295054574846187774657638191290677181106860425968173611372219197619253239887959924831264749986247945536359004860754583661742421100472403533045532903812903297483320135527026978 (-606351838022867337384279/160812500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2590926267404582984782787386949067728981982054430919574722172196458103867694116460966497287002327135691486638336281875679848927754767780804517574418413796872407605560980334598737033593679557512512778951186977973916659883325409226361608299557572893 (-4850835902801979188923413/1286500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3097417912390409314874055774244108075762783672597981511256992667043541229395783624625646116317096147123315299892978643754555593356924018769962885842417784087744411621501646844368108834558025764564370300806468081385519243565777973037182586377441410 (-1201672359662621566556787/321625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2931063220394735839458718149810957655550202884606502340834344964274445396795902193909001638016328580028099822207212808283051968719481248205125031051745694448960252229246109974548241355370075840079003021415151064527131027304079416964031842088571169 (-4826762254257846558936891/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1093660378721586310953088263349074494982215951413225350574463857038162998683062541748111709369144510078347637531014701766146927927191544689873688988312779178110946345575927473336993412672983450516498245033915881925606552203967880751067010926080290 (-193182644894683859964657/51460000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2123141065714261246992411484030413231308550064473153249820832298612000162452582132680787864164996332159772870564759412049586878411568841809894490028258152483471271326343168248588899558601899156932187435330924531362040754772454797698481143849529474 (-297111758660689648196433/80406250000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤515) (j : Fin n) :
    Fin 515 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough515 : ∀ j : Fin 3,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h515 : j.val<515
  · let offset : Fin 3 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough515 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 515 39 7 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3292147818866574157828827889724898825386719135010729072084227706175414555926225079662420117545538512852432190152294378173449462683299524334478136075071246302291038262313431146263108299664691668820755457732112235490663210479942172690555052707553410 (-4878135135636517958550597/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281935598481030422057944144121504944308881847941477885745018941964499091405233689386552572228211783819165459945601390317841672283599061547014649134150651953758097023318750316999941947494054042374342633050592796464626691627469483869848329785311360 (-4863003142478117946925989/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267321941584227561116950137149289176412160622059632166984180253593976707647523003929063732968652441757643519657421897776171616328805421160347226338957395868613444803895716726395273606158572771614581644458228690758045870315600513302328350937534594 (-4841349413848649393854743/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3224046580008700215828312207090907295017270946139914036318279485171125166932582888639020961973670613346173698575291831648169366789351216158644930142023242292539458989446509379391904292049498060015471830490939017672319946796508706078473613448036482 (-4777226225583578654033427/1286500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3289323003111651934423365854823804597339926490526214349997492561215522446410542405843140507936008183604071669964998878069284358860162558063019245847774838521610712650672920477679380645793226503535891019425188036882330233746688887425993929476042882 (-4873949419920370293964299/1286500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 515 39 7 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 515 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3288778231541871389649019522199549336605885252075896105030009478323083285770402723870184351315991258642834893979710461917471806654868975471235651970761711808935470647668781892208276264302206907465445185399966857982900773850025152842565269742846080 (-4873142234801042611742691/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292141176899073129650670114042902716885395825830312598252710433595461956567562666495751533450869232523453829106629189487996156959873036510225631721876261981251786346526732926629274725170117914117615191638050468763930346529420892038449957766541442 (-4878125397583861185002991/1286500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 515 39 7 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3236268243009295484025167663847026164664565142680738881561446189945738382858494934905138789267673921789407131200327337558197095353501156648993251865777395834224548399236628165457030058533234392331086260021582958270272670476028699209015274760700033 (-599416971035603508706719/160812500000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 515 39 7 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3276047116610444895381238047181722123890003204355144208528935719133056256899149542659104071259857780609964062631664814572800399615058451524244428940837719141676424661770251303893834774586673750410910579438265138024606145742463859088687159762567298 (-194171117986263868865571/51460000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 515 39 7 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3202621025430081817822124106277426196164653827839990641491717607209024269404728208954458961820903977206185844186016770498528139416339311894841791400217873363178914645566292140167199887600930098310865662803324532751178322754402586423783816832995458 (-4745478857806144263732759/1286500000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 515 39 7 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3253785794144687002001143192425920984961980853125644163149612196743886585704407435990216624093005518543673003549772380025692852270050660169489481224873889473281000807038979824791621825587162046715006611102648266821031489661710980915874027045650562 (-964258449895325254526637/257300000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 515 39 7 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 515 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3280308238302368464097497603297833852682099441352622891113729020988253581633331920150857018396399634503681349922381852524845917310451640819973279359823060773450838610731473174929957013516519045556176257208130234158394634043012708944351629996314754 (-2430295877647635438013089/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3277896370597519364621679417624310078609853792187266769606214259956056196884790953050351183716474294979872633183070304307591511782703983604895669080319120498830089577608174988037000749141670170421329160294082740984868995316888208983598585382617218 (-194280721924967627247387/51460000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 515 39 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 515 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3197803723612434220558151974998292295611658185524353531634580665460580660341235981343282756931478175668402525956407624485563774058018167162675786312945236529523300257632197211740702974398859224198006965588911419684906363492861955277279100626342018 (-473834093641624716857673/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237200280354810626358865242324447280289550196231982230005561781856748242557821926709156085066612597070580489188742791907923907898723989015148984091121026146317912187794277416553744700020106713195522163460233756121167658294238726082500580904026242 (-1199179185214891300458339/321625000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 515 39 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 515 39 7 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279263391697053759536370573363738948882394699569485985405377675988626928020717023280971510814037821946910682354820593240907695886957249124576526922455249733247033109390237636907879487192739580289551756602862378247487133797626330288150353629958274 (-4859043663758180651188329/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3199689208881056807338659069888616478069055600443371214374577671554549242190359537705528392839060914216346362797226164202985564199754466971687105152658096257085948258509397151304964777799231844185233766201608222644585011533682077111490667114995842 (-485314908336996061156089/128650000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2537302538133196337616659498500571332267720886470547143021935562146607499268412799721068094334966517594557814903748289073570164136028136792315885376727921247693549705576700913820649187960178827749278554523434526349091182771826112049208888565457026 (-964225887456572990764719/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291692883163118664883430418060293685375013444827293889091388226380331793908065746828521534178140821218094744886106214453707224891717024116320553859936076771302655482306361594643852184821889366374937476996815634775053332902185359178206564146495618 (-4877461097261092995696813/1286500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 515 39 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2852144612794601770891927874366394691354457591696242036286115630962858954398565385463703270122475009443878830291263157923086732373845122807675093904551966670551941455561317478282275333894390721459899967382245245599740704720761228682395017373540482 (-2417769103132965811328223/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3010190307633622368677497484223879807029438611943123983485881396562163912382200088940885043841792859182006591622696136920556621729644192161139201236449238799752427026051378343731186249596661957414602657683874769587983368604389851415009402209083653 (-4856523770350371417142233/1286500000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 515 39 7 :=
  .split 2 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3287428687933291861838306109153937597472837339111709348602861986974818369253233011293071626124948134897259901413752310410915218040113757134636383308983378500007624776543185392483900966001664259275622146553489235739079458894093132718707598302269706 (-243557135866753496112813/64325000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 515 39 7 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255938833492428894139869550520849202803488671540600180053447581820117517247837133805216190503053876567572078955094552750025518387712407386435314070477913791854702643861748075785516900074542004812121049606129333379142782566314457773017266356453506 (-30153015817464045413151/8040625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1948689945568914986028778328476710951630858555294232034614253574720410095117853819407269920211929481475612978956071749858195145052018089518604653770103950697907877708400404238813798822738847072597894428994206476508676651521319070769072831117668482 (-4873176619590733117414203/1286500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110474197213163740489721787020773376747678118098437738591633853612939657751193617790233356401839728592522081780547776235714355653525446185312615129461314952189791822914645525586382404608395862581030358028049394667284613867544994524400295860498562 (-4789299895516691813741931/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3001171661831563783743271019202178898040546265202402145341890765399692273761155577442765455580556162338421393270329931937988467312419912505438320355162007683018211728351410010303867545731695219369436210173876105226305156398342317410527040832000129 (-485529573924142246813779/128650000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 515 39 7 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 515 39 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3248149941461540323667872231957688496077250363656102329901906681876528896182009567299342268657356429673307657715004489974379335608501061759836532235645507909405315339638486553517807364025718703657955406607213924706005084198846389695911645139509378 (-481294137148225970251269/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2359009339327942341985329326963215313191548421959474697569739839665739450721968100156805359716009062592309886011837016453236632348263138373888414903156426118276866803645789132675628935398344379172284968405462215805262593426532165274971237989646466 (-121382032518152611622169/32162500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2449670216156651641009745767714036229581540306075158139807343502087033097980582980043924841165837230010589850930274460972769778769294475807244768150905197043128966856379781461129484676303773873911651978559393170298907503242972910136695817925369986 (-97432682723667158945319/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1568562149050055506106682411319258081882563351988906099820831994409634713512723666739088303056099306034027009466015596061008919522677176485833218605853331908536993091569680614260696458345069448133612629988692029040399228044582057322538451159134481 (-2432424115541615013184293/643250000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 515 39 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2890566753834110447411541938894947645035866802288259836970179245975001633391930558413072393304801013556275909259548595535224475213491241082941202311852304309862817645030695070665398749939381237135340941655436341810037372894111311941979999649620098 (-4843415433213419636908077/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2951363990335638170901427936613062401494992139154824335829980666808789791123676858968020335790440037706298385254799284961473802991320863694114198910357464747224088936367725139872864168700982534598842879848096453255581040193764308862969029782630530 (-4849369231876472447399991/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2059766850009877297619927346163056690977550360618341290095317905479622136472781726872116766113429781676152922975030293802565126969112204115024892911176366113288732555227177651223586073963304935545433822958780759382180920592927067211088015967191318 (-2437430586691522781303697/643250000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 515 39 7 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 515 39 7 :=
  .split 2 false packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 515 39 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3242363797984340767542852694142488087679263188191739323114290878753301725039242281975991599515634518102922300183079422372322570835560789953753945905725306740940831370715260688709277824179207040904709532151451224474154392102794361199323965305778306 (-2402183826645043929385383/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3114010536992551799272096966783749128008951985815675308180033248710440972176629703161666955365140131890947222150827189025166461993883271343917337221728519152883731782670558728094055539636121599336523070445076005837117931125530210031717388808560922 (-2439046747272083955107643/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2806122732539875229339783327260775908444384562103123136463409883538965502923600313030492948692357518066208201920784722901932117335364877827502388304836154299485163879756901496481778423109585685935311194696540425998909198963466172837531920805585026 (-2431460125442088596850399/643250000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 515 39 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3130160129338878825499642621358328816894022914450455658570800383447648957775680972060195753146040238522283475471621724037436343843228296081462482729496279102511543604211755833271298413995253495219524611250231736841305835834845835801972421802152066 (-4838361802186825937706351/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2333790075240986342807673152394009387543768959843539582151196701649672818800989964732177417483962674891579388976899036079362865307309728471764131883716955988619047374383063211256621447242257406580076760680416726680828251959214877301127267769749634 (-975547225601886658757403/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2822122372702256887558402466960859915772754377462251891417892729502359204371767617966803147304971426079263595257582851450366398658135685074008051895581760279153185321309219012215482502111364797516177582427853767522654366244713337106278384689987714 (-300455570294473239027693/80406250000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 515 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3239622775207661776833814719511248564737893449819427535052157431502810912140030895351540322604312390503737536605034250090849501995688796397584909347036644551949881631215564232600955659297045908725454368423569558765617937409217657612454599426801934 (-4872551844102062201506287/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250227887506118069248075540470076150303149717917567411757758733580315260464507295719055650481466062285457729899188062299561666907735531111765354789430239525756589775031579545711256185669739608187937535229637662941608515907575229378484734092161296 (-4816020228074529929339793/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1674124371132643606892872363042366401493451815650935798400468961467568562857068344040301075658922363359678175079960641056476205128195692769343338023151363971324455327035925192408690593441665488548228657133716058376518289715673208056135036797006098 (-2424351996337717355404899/643250000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 515 39 7 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 515 39 7 :=
  .split 2 false packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 515 39 7 :=
  .split 2 true packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 515 39 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279145373050978187905364630131772818116324666184444944799884045173801383031047491077979011791900508806976846133064697754349565246610599280736801562038734113436797503788786119845465249614870629056741379020884717313863595424828958362978345781379200 (-4858868821963906092797757/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2632139701798330937510559972178747127557280030076277696013775750775095533883531840736101172754514135101689459535117248222531413056222217921543895077670159701197033714499360396816635381792334308219892259564010995655764733710194121361319134339653761 (-4861297486913184596490603/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2878435291356878353111565349539838896286110873850629138816342713168837843867584296308561548146022244669210941670245666266075857376461093823419119849669354044226537611334210815011165702054836460578715646389583695337094960286470950782474524840194327 (-4830632302069034825860767/1286500000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 515 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3258710305131888447122504327581921665505245754533643034242824136059562139984129377545919067867452285579244020613650008934637619857229109350458466425264224578329025208506047857108887029784019480637055273767970445113560675193916702968832430642397462 (-4828589134512192360743151/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265113760882757877634870846417932626759224575620649856793617176944702788661604638254372391916937247558080540896019545022738765748393724074056099522979324892379701610233971548295243881409462086344914875343339318949532515651666183678022679726145811 (-2419038701484230885595207/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392364206149364350908107725834466807043866052347179094217976507645257115233758394775304925008173087192332617595876859058228578423784429895806807313356409254707529808784681237815845591615578687347810857405770625420923228181671148054269271626662164 (-37988770079273271070401/10050781250000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 515 39 7 :=
  .split 0 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 515 39 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2667926909212665319695957402878576356298427053050518699718026687320366651992283860355424132958447880293640846654569271996920808882253269189088108579030762898703266433041147487501571151663586665271672278578554415868425083936262359522097870757699712 (-304447606601643074614797/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1913026435031696854518392366912502788210796678874291963417184490352551553251361385223018139193936311298472720384412018169238233132380129656750102526939446919591598374088330776094714307482617859710722367371355447994100148332440094040935044732399889 (-4868862294361003120992381/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2054235054817586981095265559356902655000953206535580195639338031115579575945142800931956335060601310947187862904160818986480989341027708231953224340469398707799895514451377227250639925495860173030297004047816664530743389409309543066377333867159683 (-4845254757996680385785019/1286500000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 515 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3003212829609035029548789554828285326849047437675290318677050761725028843605318412627298002160725104031412533804563368189979341026271295479913199146386020363361064817755159808185736546487412549930083643303843238607714028079514964038834977092800792 (-1219345986463288891581627/321625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2585042942826410198398476195035705950885763360340281864599032267626552197625033130933074131191728104458558012619368112778625639614332704422418734011363385279000416058813014912329541738201499691172684064053343465693705965571919190698463015456350483 (-2435686133345050687553451/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1296165789105911633772212934672708425321206445400831770206843778924858233287484422717559252531047549243977712728008839116866583057830417527936117132999263998122211454687913257261282505448488630841182436586802689763124990045087485038785463864996116 (-194795021751777115123341/51460000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 515 39 7 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 515 39 7 :=
  .split 2 false packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 515 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3056009386480636667491716650583013696323254810904624991634921626824764763343697524655334124308691575434271393475190754282758812048018027897010663426904942508272649821126905232815405769249672081372029137785372378587881716131480310008321986328195203 (-974701647155918868254919/257300000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254072570859163857351237677626117941491299289845986296903270924125355720821315504261720432740635301634298219003902683190082700085647254514756319077940585935531856891871049047950738304145997725474786454519417021682224336725007451900174302410240131 (-301357317856963038562647/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2768235647564742380741877511751599485192995467451528327815197934480782860455225083590495792829485931184331732989499647829240881300202128716487644013299478716797950944096381765214741999743705687662175493693908387499366737207598096874398003169558659 (-4867915541975506515856983/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2291169012581685512559855457903547039171651901453114895619228616144331528630953975528351017247719626872584684759642540240436104155121038245880773462643998800109880452954432448750796197061900706246549237118463563516089916839031170915207930098282627 (-4786899770957232995713617/1286500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 515 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3278557597997492426483808515518811120892285869877965657094026115985093071085843877042520586027884035762850039513070079753942315771239678782123231265825525388002789889704161237326231522737855692672670820682851655287616913981797438871669441760686358 (-2428998906254430148151907/643250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2839173735859837135517276342791286397774371008166529171459310782314116446252024187104975675351085429102993308733772268119458002810183683444881509116250672641926155861609787669167746824485413199387849177449313066190581186586138051255538663489786134 (-972726551089658946199521/257300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3136842860287987444118726395753623071575892398975923666594316903847414695983086244455294369779603686235179506749953075749081020926051431457696523788303184150367938821361222391080043266722219777779652268494072168741664076354189166398287127569604883 (-968442024992510381428467/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1144919020576879401420530144226760890344829684072560893300912205114520718083836904468836201032790752259244064492930672249672920741202666570547554267629463803861206015490871486288251783764205131504478851268518682836237940993521498767656529745821988 (-78015653792333025372693/20750000000000000000000:ℚ) true))))

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 515 39 7 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 515 39 7 :=
  .split 2 true packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 515 39 7 :=
  .split 1 true packedTree32 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 515 39 7 :=
  .split 0 false packedTree19 packedTree44

private theorem packedTree45OK : packedTree45.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 515 39 7 :=
  .split 1 false packedTree16 packedTree45

private theorem packedTree46OK : packedTree46.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 3229769585724238508082139670717067910357082651822873010306430431993257622814318489595898762810221753667194826036596605528446463527180978942824692755236209102446089467932339349617070459464988150757776802032975233830279373870635060448512792058908801 (-957141247449944527364247/257300000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 515 39 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3162867365258507166082997286450578594866466227996119378341763713282576229649147747972290349022914381429964006645344469304385238685278760989774346496136611365759628031389311116290364230532772768326709082634337488692505483319968274811678880143691906 (-2349488487531216428374731/643250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3035735887676886785762426032206754487393168793795428011569157495541458480195876000437889381094474180533115658397041079823364700744476690134125702294669097263027593385411731618933021415902700045073370819128212938371702507225557610562898131360305421 (-4858790076968897743346703/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1958873826893119248414879618140411496212170502915410371994662627580002502977101943760667201030881289505239416079907644690986059167489367757299367195903463185169121009525841589901695480713842534289535218749079920607345112830542502443368500030939265 (-970037323723163326503507/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2407579260644764575035007180582688414618696789269697834182628589509236778443654426750565606162403816855775471975202632308546610474926936127263476116584087275118675601910040575028633193365794902076467027526796918247841451529587300558147585816023308 (-37847849410840926134961/10050781250000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 515 39 7 :=
  .leaf (decodeClippedLeaf 16 2089296204019748610086363483104876958664096513076859621442008164837160136605043989315368141278938857193758978342186863165483246158116501330209868713569343160661807938580812977252810109804583707861799554357080045781861195139518578082701563767136386 (-970091323661421341288961/257300000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 515 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2905307858366148901474356166941722749561577794183304064922018151078238494514070610861071301892762452744167835841379929977760391334701812343768632580039003120531095481547778024475693927222458652713194327151988287365008187709284604056203205188817025 (-4799368999343445221109177/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2810231662011755483992275265892967092224113752939761122558440277514073315549724924995502640479294056823357676924440580176989253771350288466063722825020784309418162540342879715060333802594310287974853253053208532266984763087356066059714691596038273 (-4797296083537705877017713/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703935683174686270728970161233155622804584003823846465254223736431580088690615520937880014472643044204987862389557713477366977382399822260911888382771732025887004747370008046400018156486380003324677582923457094128694020135277774939673055124980002 (-4839070433697173027902671/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 884933606683658610499568802964839544114273674215806712364561237850125460888564886884476878559604477175979520351684452356248151252699020455052982281278753179598669695555921060688830981880434562564864329098048597790416373983846374600235528537133341 (-4794729637472465800405923/1286500000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 515 39 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3234399584058344242141232914715454160551410711722793884133472610131390381392558674205705977833953246604990613608744271303220532510558555809987091201752077369014436634105209515908215825462337556342172727215561170118827624307319310028514746617507969 (-4837816977036880078238607/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2926588175255400766871129551233070784216803238868565995230074962631192670926520972732087890141020018636663976894678433854027242266078064854243983294718053928753476462332315612900815272644662395492307776056669296542480995019671874122852481892143393 (-2418446394032865309496779/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 668355950918162077879872504506959777309735808712741395520023787876325509295054574846187774657638191290677181106860425968173611372219197619253239887959924831264749986247945536359004860754583661742421100472403533045532903812903297483320135527026978 (-606351838022867337384279/160812500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2590926267404582984782787386949067728981982054430919574722172196458103867694116460966497287002327135691486638336281875679848927754767780804517574418413796872407605560980334598737033593679557512512778951186977973916659883325409226361608299557572893 (-4850835902801979188923413/1286500000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 515 39 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3097417912390409314874055774244108075762783672597981511256992667043541229395783624625646116317096147123315299892978643754555593356924018769962885842417784087744411621501646844368108834558025764564370300806468081385519243565777973037182586377441410 (-1201672359662621566556787/321625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2931063220394735839458718149810957655550202884606502340834344964274445396795902193909001638016328580028099822207212808283051968719481248205125031051745694448960252229246109974548241355370075840079003021415151064527131027304079416964031842088571169 (-4826762254257846558936891/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1093660378721586310953088263349074494982215951413225350574463857038162998683062541748111709369144510078347637531014701766146927927191544689873688988312779178110946345575927473336993412672983450516498245033915881925606552203967880751067010926080290 (-193182644894683859964657/51460000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2123141065714261246992411484030413231308550064473153249820832298612000162452582132680787864164996332159772870564759412049586878411568841809894490028258152483471271326343168248588899558601899156932187435330924531362040754772454797698481143849529474 (-297111758660689648196433/80406250000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 515 39 7 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 515 39 7 :=
  .split 2 false packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 515 39 7 :=
  .split 0 false packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 515 39 7 :=
  .split 1 true packedTree48 packedTree55

private theorem packedTree56OK : packedTree56.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 515 39 7 :=
  .split 1 false packedTree47 packedTree56

private theorem packedTree57OK : packedTree57.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 515 39 7 :=
  .split 0 true packedTree46 packedTree57

private theorem packedTree58OK : packedTree58.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree57OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree58 from rfl]
  exact packedTree58OK

private theorem numeric310Clipped327B0S1Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped327B0S1Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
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
  have hCoef := receiver310Coefficient8 (291254637/257300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (4001/20000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped327B0S1Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2148431/2500000:ℚ),(-35109/500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2148431/2500000:ℚ),(-35109/500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (2148431/2500000:ℚ) (35109/500000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1911923/2500000:ℚ),(-1529921/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1911923/2500000:ℚ),(-1529921/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1911923/2500000:ℚ) (1529921/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6312193/10000000:ℚ),(-310279/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6312193/10000000:ℚ),(-310279/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6312193/10000000:ℚ) (310279/1000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩

private theorem physical310Clipped327B0S1Grouped4Support16Ordered (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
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
  exact physical310Clipped327B0S1Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped327B0S1Grouped4Support16Ordered

#print axioms solution
