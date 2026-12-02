-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G2S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:10:38.04381+00:00
-- url     : https://prove2.me/submissions/e4f2ba3d-4f0a-4bba-826d-1c0caf4c08a5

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

private def supportWords : Array ℕ := #[843387590707659493870559618096274761262433492723140679460878255036092741260684369162320344545938703248303071757183697107556289432362342239146014125577281849059877266873728645745911078558611356454517808398146562704260725365352575022478736868989983577904736216882110620980364070456857639010833858453421601373646486674079278707433184047815672194164714787409485271318183292499835162410645348642739018935056905913649808,
  1001096477855887806409625367224267926325930526271735667503542113819813651875675060000605092490421604785909413708190812114224372149116957738720512535993539498106782263228697434223114940666706036598879424559093309471070952312150383715996274929589626332696765035356722068797209312864634173746936046977013297397079198532912840729780621341762256000154924161976684143218534457860298249005812964310690749976209244668613311,
  858874912938998369790281038665922688735514711766503964193126879515244566904057224015484119527079617756584052705119544798528858758228408848828462243951553830912106211242309854515462317740882505342543483423702755404943591014271475181498389575769224858714806930120299090809581999934411906634714094372472707299480510769805504659810983438157900559621968030187317869299607122483100217741455935609712126719907626258246659,
  535806526298666702767824085532251180101316824299818786948192580104837815543728239991271124092531781142030611266873132716949471245982344550464833841783263905946071429079307645952871789316516608872138920276866631164037319424424295916751506749216141132379018129250241932852764417936368496919402633745195497765894504870372666741462412995173067237655795817429314844620404678172318722599172958242462052364840673074710643,
  571785760230382061533237804160111934271879992639610342075230777570068215542866387958964156556356902492366890535318560366916060596155528644561595699992439004561950509817726672678258817075168440732385462898220923605056209692920472243516073141845792078975678613057558078353984475937171541666094555917561546095869900469239709151655750866891072497013815700358397661226774447449296877776286753640339063227369447255814687,
  1066688296950842439882826664592107108458721630199617982202650208435378661245089316977232047683735473030217268182369268618669411042830052497442173229352653021389950179210829752001948335358197751532484620760281304538431709022616294883321347053849575777084297344036737738201327710171649882990461581550456125447424113535475451341507582870456069061293001773336598342929211726411080099635296815494975555027297236987836844,
  1082251431654000865023357671130825003484672400434625001657100445236354039492111981917304144250845918997202954117889524471213708912620880856300644871155386412010778364412863788817852925894486358627913834433203075648552233684034619205983997722530861756788638975459249803595082045393511861491370175980012332427879648715184037836244148367188739799903020546661524807889328400423147663758067443893136762288799008267764036,
  1142517023820802431279475245674459352325211942784057421018896097507354256122462314465218731007470109574901417920490157930599358186258207375142541219537557416172658314034492600493874208491406100370364909540542022929026143796193185297399283914562096739518629808198594732447937575399773800047581879561164249371633711875484411795160918321964893013609879676638128044896261713583671943302472904720462532342968695873521154,
  726877846715266103593625429487535696373868430847797848467707955572276635442018975894600484517302343644944610900602609601690791991745636309274355572337140152865780145826023179476205280682123618624285041812136355297745370800161174933625970088562296620442276899918610704902065653317535863664332684316721817888295530576643934093173918781601784588071092011635061998537632782190783476419924296646853351220255990535089477,
  753268602242368983058681172401681556405213307275158973587447900948296011635296819169434033105542819856907880257088557384314029681610404319902144220914045958744030847484051536687972584717582797054614967472436139574802882038868082900882117286056154273858894967403341080973594409880186011491353890957913026789687583166821988560562966090530897042478873533085624488459387144446314503719500162443019087827365181578018524,
  1067686907901119759287789831342386117878743887962188261524338366519575342663117096522278915083303879897801826797074651823520429550842019874204821105430094557546573019390941354113079462258528627629310352908704542945039499535875491948828833956153780048873853596550840543997506478624977581182718600836173332185908949700587999437494240890170910697236584223347813448781386315850548310533071590375482794526775773086992635,
  622453719437801523714539237299764987940280953585383473795174712243079606055823628799187245411541332176929045762123907835211221539090880770566095915898299956514371542108665146623476540255628921544526935017116094211568229099899870896420714656196521788812262393415027946878303825478684373121621859922631831271766284269681778724530875601086655091921374413524875908294036368964922031579306249200201302661714152837223960,
  729823509320100080479772258063893798095373470705125902339999302122217070343623671633111816887763171873314468541604826093690927113992423744410623729407880611964946173660412254842787367246399969202716619618467303337542712117121899921613124017560743564674650781656314521319945155772321934508561687208645794565543535461246952645474407045882246410473681036344445546179395265803058005175692012757319926748607996772483540,
  949770528329424818559665965421102922608969408797441255688522977713541977642452459412780274041987719728512744611535051683840109415949442116223477679666865050929215271484363869136196864157289490280063878320529428129002263629961635986122644083848038683794825557052799780667066145136973934092378786649762123141350205676549504516644136091343642524192470917014213862871475076227092093145393801494338330569954778201481343,
  1126490133128486802398132870907701136076572037281434391248172181851926951260426929837921004519680625777770987685354188127739527479328812632140479140097677879182211893892848604073028882982604879049135974759674801820365220834082764722789920490066252198600822292298212859540549417120853667118907449286821805635803020099314919209414379862295179440698083184970093565334593155148794694204589442295526628118139227739996016,
  702379412648672302314167658900752118025447530139183091987844932304597417079668507572048881131960605453457988386320759750306639894703248199507766772281039607961464971444259845313440385738490378194260968921298548645262602767962986183774471175640453772999659222648864071646740298739901449492213689362734423314669245797175389659643735232344806444070642307453652832806512557934988633961024681595218413191013566490831814,
  1181808456282475333373448782173886731610489630368060616860417812384213812685735476171929939656848624089870128314746189761280008530759933893361814304152087818233813039054199768245946180303648630040367968942279998911689216547965524612502437655310399878053494715695292375563057748523555247044391636647843980843203747855561044448979135780802222650355184092174833931842224391608359011974913291244997185064312768025353084,
  686058376383832294705325277905874723958251838529095280355438964345375349033327647107971286885802406855421164204885965324857950224437611691209032495028056560342040920369699938721856093684957174947973774364242369363131285532087337210329825138777364714280920750757349187831869841000498049488201854297355684221814423438296903643526406464345415880380523468857831611599808528398079140709305493445329417341793506830124801,
  646634078999746571670235292475271329424148104228068178399531452546137896033587096137124037229241853235643864046661385758920427961147400338204763490656794672089446695851103626425046956437543586199334956599379050038763662129857232891748424933192309694876874075958683436517725992715166647826545044153326776265175355744044921396338614479299640848229042401834651107826149731061666969142583461057036887322583964952616897,
  999943091876160618010530827438368809027589442606541565212099867529242084575712927077529720096642310873970119454108235852549452946479343061404446682443398390622889452807882939533712643940035079211222070076058510457327531783217108760870978167287695657012684272760891446960429106386161627673291289802875482713457196028535907260206640539324625308570379697992961872649196432767426441980743378250503958692641062015904583,
  737024215762068314253201030568863703952792925397081576016845348856354349583350768373301488485587817631383933627359498049490730127535878693002836794415111097820400824282713801781021260293215051610557617517142646888150445536155229231480290360924724759535866928812403392107582476470902698400037698308276806607671025441104570454054154475960095234333469584787980127553095295832220759910745430962832281294545495829226396,
  949172793670535185519594807591831930672792803548814668334476328979826063441988758143034597601658414968948503439564827823031294900176606601849563996187216297319901176930652575377203298323016618372097946434028489494782128372352235392867803435353882271052333104946024314438514371567718714301790463539640102566546985140596147894980905029747530944413177131408436138640186638118237045070634145946167863414397949407251583,
  1197680955908948278048381798285513928797591591420759723952200499419419877533006381945175148998727381089948897188201795279853902862770497473149748483841407772468895884371999018494387333644244616645041039713815216377801184030428556697306154328604169109526838040303069680022552725590170628648171445658449494706162404824858562398308534653882584222093501870735222021404301301776006496608430462995033018110525826047816629,
  670809953893201868395995485592738240742610292625922596834627611027992298430482351375535334896286272000382747335224632251112205279584316046420988944805011543278733898847820083644266979758573276426443055169926212412637480561374212579034760563174574131175863775707315317546605746355617886106128258800089923879679398802760367640123888210916359508917320661810318829495489767031885359997950684547372497025386256985493819,
  628823980164567348157594314734993462736695194457815130653075330968646983769571896792236863552529811200296482520242233388422311158511578210832937322767850279490777363389557244302168293632357641062388108915943558846832728436492255781114872175493557895601459758853350404506839195158148095583238955211537524710654846949648571956391637718541342823094485732252108747284076572217812163705393434120666628951650153635107770,
  762860650670649311286824347749765636748871926537641826359826133845655063113558711526587530072897375510561657102644291985033244890612502005209690941952757275427722980611379855632096223851884225124811050367018507155577394105433730908948381288890083968661834638576147790105924433017816256295310462153426588781147463599966669866887961084712199980826379997812752079254089198141433410247771867842704165986280460847696345,
  801026650793095664362108332684169262668080570182609220664974537850630926988282003474479989099876844070884935805178173974222289369681067908363206775353016662783257063076162763140243226072873078541917707007631822882525382203524204675547067609292304389202637778900349950866095159891747182060975544530613959999493810395316245508242993441395998902522347965998057039391885608957953660090089116426228118515871054408078737,
  1072038698681373169083067900856766010913417515919215072593790598959425020459397826473026655723176021363406788687934281794309128253397687155336026962779690353266924938733066064241006786851666334449829546948131417287049801340326050623582216774724379224172443054596978781404951603805595813533001270476128157603578251828744621598656973624687909511437042730392918460972023505174992408458814458482956407841682595475146770,
  1077658351863710477643802110924709794407430118283974896459435785159149664539811065025862994910146390261237924925962337889035794323862907101599310109125729484645607772372501794822693463853829894007232543661119708386033356323950506474089376367355984412158645877854423617306444100508233196680197385166260757135940881246892562939009366762346065250138435699539772386068004522129136600043693204473177444447185521283702776,
  1167689964079558891031149848470984506248257419884679091780186083074345458813036896208794282119375918503936825483351734296951915878595215947459377906992990302091757164004388184711544761932640881671286748500115764537827872062686612018548710504010088821510228006017162579794479098553503304735042817556595528877614574011191219186228260001266793302621622284391491788366728071824024615107067002088474338741719171138366883,
  661055883655161696463101308925221997078854372628627550681890628054925656385703524145736536652095263627322600065774522889366851761111990182346563363490305232194365015139877203438662112580925975617982317790487881312789037523673486348552895424128324682768773439479241681304365692294573562927063772010996133981943367375207507895082983843400628266995446704040751797838218849709050998733637988749666905021940838432275974,
  1219912540031798734253254268463879849400008104351356382336295228327536627005647276002376577962538166839965132986696999914213356023373389306588893064211446570409408631517840271843819386763507846972340973978850729319949028364761726942587967041066298539530808835845160852943617991375151645713222235190425556998272302446214747844459564520801073313549862086578099977547420557062226793828920810336311760059382861596841567,
  701768668391679490837451460689304190414598343973876008897242948076429572256935009782340754959162107753034374847467123912362426495400929520102020578377837053490960361188827684453889936326155361765445004552472955100610130453697908714254874936025631548294065404928839410709933724100642280276820529531092568683607871628660908710645255085562409063208579223605374465531804534549187783823518154941776235475836726454382286,
  704409311278006157774802469363250441248561375392752455697224366277494457258990079511431402633748796507472756549205919196787780047613153980456262438093145296247159845216593741388498597452097519128174122780281570756852587743678065881661610628083773440966093812750678803657227531423411401049124032992400642518233910557347216694048742536372142112363486881610533784410723529671944552523172813237832650424214060498562466,
  727721656374954471490866737533937386424127600273586621179282481219350780280491987921328589219739297466810188028605911717108953669528995037675344846802371010602274259118250926340844118949801964013897173896806111040297848532626446206240683680239947053169975158371912026786036518436490213681441591134064848790880565431712763809822045600415713037693787236726043157256777360147803915763895483685567935685690950783256981]

private def model : ClippedChartReplay 128 560 40 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 560 40 4 :=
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
  (.leaf (decodeClippedLeaf 16 3312110030793419999288516667164154571322370919619472342357824212337961674681575298575059473129632701281499054431179047693697622875654666780040930604720517517900837468175075382028033444321962682822891162499810884339256098635995385530671247691108608 (-59129084248716540032991/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312110030793419999288516667164154571322370919619472342357824212337961674681575298575059473129632701281499054431179047693697622875654666780040930604720517517788199120118497839779965318748765688749818934145007692393717904400666084826017070513148160 (-5912908451435084366409/1550000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3300580903604313923604843434211239950481262485639312476225927896625381024098317457290339635144686324308036138711244837681909259671877848899097748422065302935569841225868378834371803218504666177336821823204224728706394598472812870250007237694607616 (-29461630931524356008277/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300580903604313923604843434211239950481262485639312476225927896625381024098317457290339635144686324308036138711244837681909259671877848899097221896783402295440235591826857138686741637100738172516561902033717113163446639013794423454179376287469824 (-58923261916287243110889/15500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3295129567383052598658302102421446603015695237222651381428333162036010579228342872684219774444530411058775833914583231464773449278247465256738008130317554472938439378680482967793547397672301083629637054032823900565041283984838823641983613225042048 (-58825942598159091014703/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295129567383052598658302102421446603015695237222651381428333162036010579228342872684219774444530411058775833914583231464773449278247465256738008130317554473667208962984082753380952417267594840855905585144413364306936236869737254455231520522272896 (-7353242835861247021491/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311465681804980456716648436104803582772562200350043415409136899179473059849103791933179845153549575332712731927188172332625471898329335883159970127680440637745643983626593738322768078637740137028701857594381204018601443761326641917906957640630400 (-29558791041394556205927/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3273621183562651308153487735807381487422197175115489601859267813825052081485654119625829240098557080136819183514095147685383604004272733906917172623684047888817823383371169363843560528887285718361848752939694947642702496987927680707059176781852930 (-11688393536407558911441/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3287412512788905702594208645619153064794744999536694154158608762703093797250006818319158473955930641545725341699992491958931126454525328538506120021104596899221174386394921728770110944148017355083662242856536989599670186044707838825765320677679362 (-58688174950109078722227/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3308728201410969421661680754921944045375907514150108359880555041450754978400715081491855909827631076561976915873848391215412417641128434247853380463095589414576929865584368127899794876202423532359785113479930668121808310184605324183813763934470274 (-7383588771790244541057/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304595517137672260050337912609060553762092199603487084872507604685515182352460715636775087279911017500128086571357420055173650041464327124798555408102681993147240472037532665396987413655474974523931459353653353373816461049916448629123675147681922 (-58994932338142272318297/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256924397281926168362344938845066957177398791871298970472794111144094913288203416078666075786236271709624474582360985952662495151057218179095039185947909739414956606398279461410298477506182741638108715679478424575416257775520259629770129000648964 (-29071944490455553967613/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261917359604790267989393087085055748770071686054544448023374038751811436312743340295880972332006364727813681550880932921166326436363723766330325455739121992225325725997492304653616742423254116339267580030058702189275133711726518027006474619212036 (-29116512736042763549739/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3245626723125048743858753904898055228150522047714655546604897639388639258262209665046775015859838892201279401793100878549894511064178708600050122708159946467202290623906323904513568833636102667469305014113045619085067540822099218031245298496704642 (-11588439663590264539083/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311960052562542934205824214822687018751290554467564058618396436385914376674150327672952701633093872817901725475965569741353092558546670028257925402514832636540291326395192724563283888600010135894434615987910767147367050968433012514189246049308935 (-3695400473019608218839/968750000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279621823519752508905769529978337229797613046692840449245811857131483031129876199628079847589818272567833074310036578273090141723926394725680638152431898094057754814701577572908121525178544296193662832095931380055951599486007207981150861808652553 (-29274546379613714780337/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304314913545932508488999908774961792438161892235742874157960978614732576021374697816865390253077806066485437770188844284427378849715812157458068475408849309656107739138478878162693520591221086023779135466689939745628555490550776387974688846401803 (-58989923864803745817429/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285069122466650893880151195906736350779122360717849855989017918972804933535775664933324874162255257670347010943916169349180952985360846932772077019185173020791865173526995575233625038022089526026895053114801644280756814415182994263315277115052293 (-58646340760513840176699/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258910371611805964604835961456373833528773457796105178687345935964983472047968852797982360822534838657999720932665877561773784426712851173866110830995637317069429220080618026193507273034501961358844805489978075164379438278642761501281347569074306 (-58179343429393913074317/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255810500261527193772129264967234375830356419998905014425937423899817770327594061618233031533993606779640167949554473495398771445753037455265006542699031290885353926059076696763168114744387832005329214177123574736424308973649420164143986108432513 (-14531000639980075200921/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284255390283456863889632257398313342684736269597632520201720327002291179239056190295695761781099117834184766737856566555741654064494686238587220141685193511746374782076247468711936708749985721884577389414120294464861135931474475435473736911311115 (-5863181241901384449747/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2794903563834172634692902206410839503823411094240995665685853361008200533972063672509582991346248319529828655057938701708400713297405332987605779159021688141109070957020765165587187234972975130939138201405271617243963528830223324896453701533192459 (-29507998649658867237567/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3154328217416194839875385732717770687391692445468283914759122077634357877925281383152654987200453205202224599984330584173847284083051283234097041577810314727711330736279290265649768992773341004749329540818032306833009109710056071194440310639317259 (-29245037525457881972373/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2576895931535999342242675873234023224776390439557682654787691946326975540081279639250225560335346937082146676068516087209827738621690880666847414212770852969314231719522412717553863339395456233790587562482266952247366897641099273838402438674460802 (-5906303201547754568967/1550000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3219781368948549486082728712858214705266773620019403717654256878449553898651886730077209096273565108712020387015968293788336049678349787087166427506983937832031576726675506133687366616723736829658544766661172868389083689126414138146964365004787975 (-14370199330474155424059/3875000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3249644618571760602865805776832475150645372901867824371229151341923208890897253159901305207718992256667116686753199146986146387393463265441647208284055095922047440950230189488455671319310734875639396846241970674052431873144041601794799642150981893 (-29006964220331506849689/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3205379447556921486724892974572319355051922081499347228815305441924755161960097207616748520066051346719761025678895451804960833183955268361520085685308202052296027015258649040853000315585694815317427221839164830444346529295860105850116171652538497 (-28611843902082557004693/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3049355072733661736899251992699207800181360074014514137755574874647247430640102850083679577358036948104025538997337215792087688209235625593662370006746141710607391493795065753006051505936054581151769291361912930032251899674612725200760965097857291 (-59028099536150592484977/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2541097289518789857696764295384946463160518561984561172556646929926924546025716693199219319171395162967908654409372547319237973235656284356931731958647605510370543121291481067509253380376632457178682393925343477694985588038923782883398249207763074 (-7344563401418617960287/1937500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3313065249907861437700214294604009114498451254680503819528913075785795243925964043101319348615269508307175461394291361643304904383475105210071590899436219075034271582351556841665848718298722543095713927164129489695959731641869932008277174624211207 (-59146137092511235641909/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3304642010910183204461335786927457225502848115487539994890088791509461992659143396936262725756191236603210048509157406623541930523928467556895879308252967591257815152669285956027816985213562543868289813437264980019456130754056375856999939172749576 (-58995761702295521822427/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279547641859187211414052387229925432751748699240976999794374851630093575448209233201623651045334023357963121956150020864682301781294766234418990829909691753804316546764408123347499780016181403105017103822128120246476689821415565647556803178287376 (-58547768475069388190811/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3270208176003340157469998171202147519433929017055708760474812403511334330832040385639657507850921515682617247769852279131282971085666352866725526469595351935109557994607121756461259707703087698064190884843987930934632684022734461013614161155346706 (-29190517965663239614203/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268078084002143324241622081713064164525520868166888219172777874191554776827400603845517857450798108251921702797043036269029687549359152418292783474573995232844910986735319380037292632970049057000819174379921428315075232982542031315958774468047124 (-58343009214412993152549/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2538484521832218874384669932797059671704927407583060185030475620210762396164576427442078153676146128976721166640720194789033358753331244381081535527510930387137432318282107149605029632939835131768819732111245155372375299148673568954846967339585813 (-11805167523420865167573/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2478379404391279112815608600769768396489208145109183185158806032235524414583670620761054362475852505223869357250622956111061182527331053039380469723148735601632475497338017083268277592293645299236829932340377654611533342299439168364723774966571282 (-914980524166720437327/242187500000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3256930414123074296447313412615699796661017577155822185405083580873821812556822276261105421058992160862856484179930901937772482190996195321055500298849007587272243233501397137772500934275711711306987839479461397695269295474177986206709160947495184 (-29071997829849023496369/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3211133605402388358060676924618363071310338530303677432266527541763189362872685129663983271361975662475008687211856336580693594994403345932641526728930671413995060831953650727099247048036344947928449242940073354438362302500360686467043729739120914 (-2349001564304905680969/620000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313971943589144790345432372078981272295964875889576135832556770086656893111156810196884922207403550186742903784186169866240157774571019834279120649058359100871714198843947355886186519158484128343168005161213141839441983524369110290999092020007182 (-59162323963367763360297/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264423204638052207448698131929121551501559131846371489888669070620018002054216031904298678324664689955857906106718533330440159094376290039381512186286311803961623131282119377259310285928876656342601142580291782422774666020926681736019951775629441 (-14630029022810315070609/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1914903663423071829667826796644776291756500926992280141106819924656601507263942723783069754127507447189641744291891814546058447001620582973186615509198110354771767426445134063724256441526924184266312626341249335763836525975094647208699722762080535 (-5904243013339881458427/1550000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3203518029652892318622592354627641738652000501315701748232133026783466733982156938859828333792779536830759757643786362519501842083658990887990832426713930221316071784945340731664307051355624582325407180385229026329502564394466346113819452805501199 (-1164525357451940249877/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2872714030785741496685819534949924244580832803562238176197171803253318699133076457981597786456390964957456171210355182090579148126015366179636672896761500870714453977942545827032863943951701766527952926631204957738595838285267952586233161213038863 (-58734100270459036355661/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3102766910218284717994703394386257984721997128391535125646736506746879578397566555456463060151012398302613088791634595160724947343781863745576759601388187217178191433375477278750166103235435469675002858326479790075259241878472899860122852600500355 (-11817020456899779206997/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2434284736589242376810032098438489298654769125917828602599519699894165201173208690659107505868484000192676344994116340622108046402756465984715436633238774675793291620543034963298505210378025877939388048448720950564606872611814256501736481586606211 (-58484476519029222148917/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516419370156053232957951294664968186667412742914768497498035961929825354799436177721815285278536078895870758740491693727913151459918010769925243433111392623321274726897389836293655851371353790456302402784491563489798470036973397230584204349714563 (-11702321500059936583353/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2855498858476723161057222998272471589172109445344460365532657746001158000719082350720081178459400134983921429904702990478758169385623347003403569252307655191346835732529653771052731164930528941342280365891878181397876593427849463333914044496281731 (-58776572631542000633787/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3083690971178521221528872539864344279102024550839813105358967261706446597683044239642415377688869849442086041080142240794606612214519421279391153965217867586525303208629400371122309918052976860972497976727710454182904331075323277015165924132770073 (-14655267990032533796457/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1906721045977467358640768884126968992742864057968877103279398186557092516301304136318032893938836057521709902839372116034054732716606962459134816154886507813391412862831980260661646076509398052361070765412172480565162253873185518011895671816020254 (-11796126001120293850611/3100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2276859583843382269185527973706204861056924983032067753747228630487814810260658307051857932010020969489455323488779931420106888479473510001812881713282690456416075899874201792399686580932729925750997897621342900126302850239451927365983107321909535 (-7346001883997794805541/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1291710305212042072934773565758083193441640141002714390576539989542164157812590316621279305363360145065595094409666360543157953387253476136780031605959782661675116265722068447913673198499073675993569902590148589678260332885912682456416311210397978 (-58687332776332676207979/15500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2872449706526113368518605047666649831870754634581708741379872229381078584237267639235427461444679987848495616312891532069966064302051096324172618284558010810004511060772251697203679437044179722749166879075572436732539192811280236742400645271445635 (-58846465778558802932337/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2338924342166578319486054621281231173893995375496087681497352400724103697397241863319912308159495318358489278812330146810872814442149143758934605094053382965383869691998043983449748411255313866167512039739776548586076340462943323862145801646633091 (-7393445011142868050079/1937500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262884768683116177747420472737755603255846850773802505415563754510195910990661769533037291562394491660005318177781959010014297696490905028491789603624149994288504599598130236724198625640836899009083600916501397660682347248362157364111099712225411 (-14562574180075172687979/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066236036866163904014000997059336298626657880543490520144853005529977384739747809664420824234389345150881859750087468222316418831432743027754226660166778516794307129640733177845624911594596239910332131156027933568566087472878331445495462462157083 (-58784230081105004586651/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2751208039208579626625570833420102900487850468974712910964239020586867958402456871984922449313406111281732442780776170891924087968729376155252814504135502371443071263745521073237274612913007711605812238927698162681464115533844561820832274835087491 (-11602781219734860238863/3100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280038366046357115363076922616963014275507759100603082971983366479323925258778377274232314804239410216969486534010772573383314199966408171871406480131786859306624903997322077336109911160302757670676251474064502708881223080107515578703545731465504 (-58556529224339086297293/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3271781332517804052120623384265263638482862778816118708105124291097854586564336070836099291705151474671103460664913956802652024934769232982461695427851418736205230145208894205357833324298124238383336372223841468316573359592216611765790435584291097 (-58414812266958346572933/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838845153820497539033675725106641345363709711879848485237557267192203780775879102287542525129377880150406495304994389319016730994197455811724970467463082495767398575951382034914895596804272916480353320115068003803656308433717810086929335165346079 (-58608713356800447455049/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3190351722591994750991301274352551154356843999852103190918040846788614533751838816223487470538389431279141314411546422393892820972660966818676145533121046975070371020448862678757529974076327520295281788690551665732435662651189131342974525562990723 (-58821802606535549524383/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2633103855010234760526507291521830986104154054335853863469910456486355094257808194134108291338640792286846456494630313462496255210762706482900014902055601084957695644122703549298796944003317781264647516809440286476513546534462399826758916798693659 (-29560619061458057486259/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2656096679496824707109946575659043850552590059283663344927508277949724225349880157221603522228397271214765843179320832149744132639545446549143563893776292873555612138296373330474925276833023576193652354136049342246016121521275121714248338159521923 (-1163813892282162623751/310000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3004838835347265460509274481940057577249680238919405455555189954748746053535220299908398360840869720838051955784330279448032783409771193070939096554389476576956289846504226125967228491737807836570474388550866174573655184377629083961032171737436441 (-29569795940083201587123/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3092747593406529440085251295466317040838355631129325125337368585692140643484439189444978973746112668262697618513428447195115438382381440697694016024598753194348109097140795911290050518595323600736017195601787434373234721176953672270671180150927647 (-583061599383781872897/155000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1816316210484207493968033638412326261850281135700937870082144702286506890603852881648069770915834962021787515559349064613350074521211343968142413086772340249675915379882592159669741266357971308294784636898686986932611700608982876936155669606310170 (-58460749867073523464523/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2825087086525612779315562909260912124667791017493913822408042982994781690743528627755562005364396365348088922688415458469413184723377207709649726928278680407711407199181959359989302456098506452007055266998354538567384846292579157438791170655420697 (-58926790857689333484699/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2414506025293957700145871067903747687221458433530727937520569483576277455731770320470173004200918508328356124775032150126803034763591676220906292981610092423140350745930630401063203260440517780761257457486187982791390580689433714206849462362394911 (-119076202633551228609/31250000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3060702079778569577828358894239274758369037346433165670847386891626401668296483674487304091404778126948752704942604674625517317426762424001557368331775260715897363474984073434040200700440262003171385722400487350036520114481195510205173917476020500 (-14791401354649396739883/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271374479449672428717174929816383464015615035862579768418144767716810107048982926808781248625857421397348216298109235186874619930173560111861109001865357535207621187355051091196041888534801579366610045190745903956535085750354961460939275275559201 (-58401857318451081422763/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729272913813854760791436140281616747284132684258231027823760546549318716775210475037539360534688338749655534985579062069550664766223538480498317592558441666305189511521360160965805671007553713942907508525511131918029660142814003425726762118226209 (-58665032330597684139807/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1950346165747544138596632896395714980845615789684669629484646450015557163200819879250923972943700360983888097669321627910374593284051745910382671889459415949833220180972436657926457936611564368472828795598290968002123826714992209488700131471425666 (-58790562799326387479097/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3179904220275309606782928021281238449955888103575405979047030019177198983729795358542518054323579689839662942251476514999906171886356685997885397784634722126336798317509682053879376687690884911297586978249381181400489436301698947611665263149932821 (-29520096219322690973913/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1430778726787360522422793591002975354157375018950217932063970890607386783543709742105019464947163888016528761777940596375246677405122658814107317410849670788765448436850194635901546903423895512137066721328262221763841289051327211446794616851812629 (-7392750638579738114133/1937500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2586172988944263074887973451931561436689173580715114700833218644443539626855066349956561722311791894755791616041288671080303745615368938120004120358913743587711101441018295587909702971747855286483961265341171331904509984827689805354820022385795364 (-29512957162484590815057/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1913569669832525387344938777254635712603835637115463497150650424028803295621839505855862630573911263626596836385307763935648957452659195107493739857652230364456030890860743413281847024474733172120087228598504753442355990174708600376509883118887201 (-29444013592246016116761/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350687839644228263242156385643103599149776877980572432553072536796946293406533118586130363549677920919456423371897739999323697451173685421430870136814061308030452131955456847382143426100451937773076591447365022944870585021918127517812629251240225 (-29468814403602374764779/7750000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2411639925152800320902341588550478043946324504454132899419876634067357241606883603222470809155809338196866896627398734490886472917180061843107890764188630088696149750320302644917516149195827495417267269554791717970153690234562932957567326060589348 (-11792139718616369028693/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1696828335150246175543908148968850514132070749337719673643337517938629640642600354834463508584463740597873136286015525768629015455530421251280734641797548214620903563188244478360118655922173884266154005890769981569584674984171751332813435672400164 (-58826784461384726553807/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 941924579055923723989042256384532061684620664829555880051756663140161318788646133897546727947290257232053131407317341059093732353310870002573542558310830141927502893891154309084911612990240496735874698305969569106048890100562935983810222287991073 (-29501858934275247031419/7750000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 948614889662063538546384984483626961360091329342266196520972189725969398875777034886983788628774203866026363011286379824369700464847607441347311855564417508497402237027717471788095386765128838029754257241602009530283814133900259712767522378342530 (-58841764486518195968463/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1301787029460555372537843233609974643621692370154278375944119252806064957777585689078985449831761152785787833044423525087927869987964343009965602959861171648641884004055866540241381063173551816416743705911543764951684509861715842481463264092963109 (-2353828990740731853393/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 793802296227322925826172124949556730039777096297348673328698238921658660732835866325120800000892270352324223164223328247292375605166667696190914251204678179194038833976251152245749891836972640595917905228574578077185361105967389388156458287407397 (-58478963050827652329363/15500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312888365196870397675800279593388212419768214677255214937030347135568710755580220943182545479746898428107411531401659457679047976949769611686297553877695366024411094163087513176934587112152662247213369950368756509428767470542392731359809508299046 (-59142979386224030028471/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2692641982848928501075562131470782332338851380181738360882502106127007197825371875783841003801615402188129787809735361752396310324268801910338622789556340092777990854426702792580322246213865374636545718318027483804213442261132382449617231888625794 (-5783677996380837214113/1550000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267208194634897706781645154221197318871435396274736771098600353088643488855509630915091252111701937775874550565118716562475224416843367482894273158284636905898975724615162447150008577614160600966563777552190000719830896584665430992448692075286822 (-7290935042603579712249/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2900176430556076919863877323547979816685804267072356981284199739966577216109707878945845383713960654531314195397279569777878118600127864125614055486219960065763490457873589392578091523694100144211769722605603762341963900411803016697816348007559462 (-29441250129666054800331/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2678365633713476063689133240257129774837991944231350743837502883735423582367084987670168759414615184646498789581634754244825954022479235959091229018427941901977101001073991062218353733051660813160383590644218261998693272014969393696429044783857957 (-1837549371778689725457/484375000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288534718780414358457252130798279760069060902492777031335557252270059837217814286995343754275159993850299471776042785707522574165384854890702326492391011429741957176201392643848426515156518065605646745692266749713708103044664673100040207611961638 (-3669263073391462853841/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396951878219980321081320844419163856205667185553618059218425500448964233296639605021853757717235701408989811755144733003154178295993027872615853305109669505559532244966381658978274823997813769046739510783140867751559749315412520344855241628086402 (-58983525500625312535077/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3298724356476453186784601988983870905739823923536313621529313530035572946202556430715273918438935865780168240291650960226473184210520480477362740161357651926194891797243476186516144960284658867301694108701456579495030015747197542947557858302652710 (-3680632399824826934889/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222898703092233236026930136252934138486462008100081594998843846589616584488065510523013821888218460805365287439920055932644738377945536875871452876038383169733057095529405247145451082906448191097432657805342739341604319800289339780471247230865702 (-59128446448554582908493/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1246486763404064120767124869295973263868981023218927727706562832347928110220598264893370747682613041314538789523783100416928218923998481311291897514191178968840870828138000458023426761686033521812666678387565011991082633125066639267180221286514818 (-29520154125242435051949/7750000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2924043468200521441891214337175210271704239756564576365425402371681464909588731029059210925587331949323468898216240597640624820542599661721824508411794537363294660446408515991192710295395819271014949462332974857996917816455029508570643743386390800 (-14753025598242095769951/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2448116360418340057314198230595770609843956409827605822875117992425987223760253112200947074247243894766290385994775522414393567495697975086702105133992913622725979458468245872810781292394303850221498507453267394628532251042604729109009785606918416 (-29128314109589574262347/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2404487646171732720648542307279270396993503720362603602578144316927578653558521352528584118915829272731905751940498058274626537346160775956835426495809056614794752586443958292074139738953503893125271729278084009475353340022456523470094093233139843 (-29037809171306104998801/7750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2927767293791971052455357166389243740771061400110569140423589687491704439321014498127670896150409826331192584197453370014389685904544421483205862824376751394381177404920030503340987079759886896346793219575739559737953408641065079445354341762355476 (-29282481336075015731571/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2701844754408901058036161669425761601196338268856124470887594497280544389713768066329144699328383983806785259173742260264332399111217260901919149435671102416824142021895545561692575163086536726948826493082122077244875632519570329052089198624395541 (-58493432333555613450879/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311799756398671460012595606510535005041722351702297460475223246696321477399395422072392830827956786860084575506274799157447826859227324782420986199785800147397652013454950596524327981107728467391800082412960036700159554958371894665718844835483943 (-58567936344378592347603/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2157091703997102908672758660230228532419556598653871800700434657037654342420233249109696666141323378552531320427956940890359030074689783764158466660959166674745279609886063822351992724042373288552159371038117413480587341085006555790348839463440658 (-1456954324289022914997/387500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2291325085794504944567177631028694361546707628906911239906889862334617242691799192597879041653295114790851726598140445083408514444103952992767146240271789571400302391060919323581562380585359566557512892351122496025238191755681839279311417537745172 (-1167080705098316498223/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1767868006477716486000213689615161752803414203903080804435998181142727392761285582199233115655167575542097434518834245597701070218831390035444282283784140887711728458290045734911651153335838112848675240439380464620155535449280952148864396822651009 (-58976859091362083144307/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1849641852648623382058673513324965534651298438164812313525117403110754109133678978693610362021579898614426135612107921175870905154875630693902127153010823678916583124422487084048603919742687188772985560652606099176611250336397968379734742627012882 (-3577506823138400435769/968750000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2477876646521812459484207823268953496173111742931739900847931276851717156947752601290290390453616028434198530823797749340567940080543010945498905875135763137050230914221002761348356461915792969560259572036178799802310159522489580828707561656570132 (-22712928633214713639/6054687500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294213169545746317402910269717993147782642552463051423237913334767832066662211840177604834407452461734735892529305786168730920813168089462162485043897686737921507543026425322942109284506385473958093002180307803059916835525878860389339390856773909 (-29481425113815036790077/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1849641852648623382058673513324965534651298438164812313525117403110754109133678978693610362021579898614426135612107921175870902495163259414625704191869494609759726195176946180256348491096921021163109177197691720797631512078343296979879646183575826 (-57240109771517182095981/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2574097892026533758771947771826229575703417739757849077331909711508686882422066671201451059679551861379808102764046667534570427647931502207040265491681540828201476735562562058911773603358200767543610354712977761746464248287305795928240237904032020 (-29313506504662254906057/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2423960748821154306079402361524333354732980180620395905154436133952195225439112461841408998639275974873340738861793738461185018849136333934451274706089535338536352646506219692028730905332679472380023375055922566438112980999086039523193519358476417 (-58703676538953404618817/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 376820930923496126598300704766864396509265131699404692717324526209249231085748711131818280674218714147881696262701567674497052754114934084141990516395445050591039391862863692979026540068983290280972409920333100608025964453821367640681952663015719 (-58231759664550289468053/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1272701046316607920788657734507882167767689935953314354923546038651378481045616007470409365635203484537006506696628729431379458100146992147920322826788323188768538970189139319689022454107631533624261115990985974154923105613883269733573474168361234 (-57852466353985312876473/15500000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤560) (j : Fin n) :
    Fin 560 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough560 : ∀ j : Fin 48,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h560 : j.val<560
  · let offset : Fin 48 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough560 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 560 40 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312110030793419999288516667164154571322370919619472342357824212337961674681575298575059473129632701281499054431179047693697622875654666780040930604720517517900837468175075382028033444321962682822891162499810884339256098635995385530671247691108608 (-59129084248716540032991/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312110030793419999288516667164154571322370919619472342357824212337961674681575298575059473129632701281499054431179047693697622875654666780040930604720517517788199120118497839779965318748765688749818934145007692393717904400666084826017070513148160 (-5912908451435084366409/1550000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3300580903604313923604843434211239950481262485639312476225927896625381024098317457290339635144686324308036138711244837681909259671877848899097748422065302935569841225868378834371803218504666177336821823204224728706394598472812870250007237694607616 (-29461630931524356008277/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300580903604313923604843434211239950481262485639312476225927896625381024098317457290339635144686324308036138711244837681909259671877848899097221896783402295440235591826857138686741637100738172516561902033717113163446639013794423454179376287469824 (-58923261916287243110889/15500000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 560 40 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3295129567383052598658302102421446603015695237222651381428333162036010579228342872684219774444530411058775833914583231464773449278247465256738008130317554472938439378680482967793547397672301083629637054032823900565041283984838823641983613225042048 (-58825942598159091014703/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295129567383052598658302102421446603015695237222651381428333162036010579228342872684219774444530411058775833914583231464773449278247465256738008130317554473667208962984082753380952417267594840855905585144413364306936236869737254455231520522272896 (-7353242835861247021491/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311465681804980456716648436104803582772562200350043415409136899179473059849103791933179845153549575332712731927188172332625471898329335883159970127680440637745643983626593738322768078637740137028701857594381204018601443761326641917906957640630400 (-29558791041394556205927/7750000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 560 40 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3273621183562651308153487735807381487422197175115489601859267813825052081485654119625829240098557080136819183514095147685383604004272733906917172623684047888817823383371169363843560528887285718361848752939694947642702496987927680707059176781852930 (-11688393536407558911441/3100000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 560 40 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3287412512788905702594208645619153064794744999536694154158608762703093797250006818319158473955930641545725341699992491958931126454525328538506120021104596899221174386394921728770110944148017355083662242856536989599670186044707838825765320677679362 (-58688174950109078722227/15500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3308728201410969421661680754921944045375907514150108359880555041450754978400715081491855909827631076561976915873848391215412417641128434247853380463095589414576929865584368127899794876202423532359785113479930668121808310184605324183813763934470274 (-7383588771790244541057/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304595517137672260050337912609060553762092199603487084872507604685515182352460715636775087279911017500128086571357420055173650041464327124798555408102681993147240472037532665396987413655474974523931459353653353373816461049916448629123675147681922 (-58994932338142272318297/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256924397281926168362344938845066957177398791871298970472794111144094913288203416078666075786236271709624474582360985952662495151057218179095039185947909739414956606398279461410298477506182741638108715679478424575416257775520259629770129000648964 (-29071944490455553967613/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261917359604790267989393087085055748770071686054544448023374038751811436312743340295880972332006364727813681550880932921166326436363723766330325455739121992225325725997492304653616742423254116339267580030058702189275133711726518027006474619212036 (-29116512736042763549739/7750000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3245626723125048743858753904898055228150522047714655546604897639388639258262209665046775015859838892201279401793100878549894511064178708600050122708159946467202290623906323904513568833636102667469305014113045619085067540822099218031245298496704642 (-11588439663590264539083/3100000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3311960052562542934205824214822687018751290554467564058618396436385914376674150327672952701633093872817901725475965569741353092558546670028257925402514832636540291326395192724563283888600010135894434615987910767147367050968433012514189246049308935 (-3695400473019608218839/968750000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 560 40 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279621823519752508905769529978337229797613046692840449245811857131483031129876199628079847589818272567833074310036578273090141723926394725680638152431898094057754814701577572908121525178544296193662832095931380055951599486007207981150861808652553 (-29274546379613714780337/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304314913545932508488999908774961792438161892235742874157960978614732576021374697816865390253077806066485437770188844284427378849715812157458068475408849309656107739138478878162693520591221086023779135466689939745628555490550776387974688846401803 (-58989923864803745817429/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285069122466650893880151195906736350779122360717849855989017918972804933535775664933324874162255257670347010943916169349180952985360846932772077019185173020791865173526995575233625038022089526026895053114801644280756814415182994263315277115052293 (-58646340760513840176699/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258910371611805964604835961456373833528773457796105178687345935964983472047968852797982360822534838657999720932665877561773784426712851173866110830995637317069429220080618026193507273034501961358844805489978075164379438278642761501281347569074306 (-58179343429393913074317/15500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 560 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3255810500261527193772129264967234375830356419998905014425937423899817770327594061618233031533993606779640167949554473495398771445753037455265006542699031290885353926059076696763168114744387832005329214177123574736424308973649420164143986108432513 (-14531000639980075200921/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284255390283456863889632257398313342684736269597632520201720327002291179239056190295695761781099117834184766737856566555741654064494686238587220141685193511746374782076247468711936708749985721884577389414120294464861135931474475435473736911311115 (-5863181241901384449747/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2794903563834172634692902206410839503823411094240995665685853361008200533972063672509582991346248319529828655057938701708400713297405332987605779159021688141109070957020765165587187234972975130939138201405271617243963528830223324896453701533192459 (-29507998649658867237567/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3154328217416194839875385732717770687391692445468283914759122077634357877925281383152654987200453205202224599984330584173847284083051283234097041577810314727711330736279290265649768992773341004749329540818032306833009109710056071194440310639317259 (-29245037525457881972373/7750000000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 2576895931535999342242675873234023224776390439557682654787691946326975540081279639250225560335346937082146676068516087209827738621690880666847414212770852969314231719522412717553863339395456233790587562482266952247366897641099273838402438674460802 (-5906303201547754568967/1550000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree13 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 560 40 4 :=
  .split 1 false packedTree12 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3219781368948549486082728712858214705266773620019403717654256878449553898651886730077209096273565108712020387015968293788336049678349787087166427506983937832031576726675506133687366616723736829658544766661172868389083689126414138146964365004787975 (-14370199330474155424059/3875000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 560 40 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3249644618571760602865805776832475150645372901867824371229151341923208890897253159901305207718992256667116686753199146986146387393463265441647208284055095922047440950230189488455671319310734875639396846241970674052431873144041601794799642150981893 (-29006964220331506849689/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3205379447556921486724892974572319355051922081499347228815305441924755161960097207616748520066051346719761025678895451804960833183955268361520085685308202052296027015258649040853000315585694815317427221839164830444346529295860105850116171652538497 (-28611843902082557004693/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3049355072733661736899251992699207800181360074014514137755574874647247430640102850083679577358036948104025538997337215792087688209235625593662370006746141710607391493795065753006051505936054581151769291361912930032251899674612725200760965097857291 (-59028099536150592484977/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2541097289518789857696764295384946463160518561984561172556646929926924546025716693199219319171395162967908654409372547319237973235656284356931731958647605510370543121291481067509253380376632457178682393925343477694985588038923782883398249207763074 (-7344563401418617960287/1937500000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 560 40 4 :=
  .split 1 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 560 40 4 :=
  .split 2 true packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3313065249907861437700214294604009114498451254680503819528913075785795243925964043101319348615269508307175461394291361643304904383475105210071590899436219075034271582351556841665848718298722543095713927164129489695959731641869932008277174624211207 (-59146137092511235641909/15500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 560 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3304642010910183204461335786927457225502848115487539994890088791509461992659143396936262725756191236603210048509157406623541930523928467556895879308252967591257815152669285956027816985213562543868289813437264980019456130754056375856999939172749576 (-58995761702295521822427/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279547641859187211414052387229925432751748699240976999794374851630093575448209233201623651045334023357963121956150020864682301781294766234418990829909691753804316546764408123347499780016181403105017103822128120246476689821415565647556803178287376 (-58547768475069388190811/15500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 560 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3270208176003340157469998171202147519433929017055708760474812403511334330832040385639657507850921515682617247769852279131282971085666352866725526469595351935109557994607121756461259707703087698064190884843987930934632684022734461013614161155346706 (-29190517965663239614203/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268078084002143324241622081713064164525520868166888219172777874191554776827400603845517857450798108251921702797043036269029687549359152418292783474573995232844910986735319380037292632970049057000819174379921428315075232982542031315958774468047124 (-58343009214412993152549/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2538484521832218874384669932797059671704927407583060185030475620210762396164576427442078153676146128976721166640720194789033358753331244381081535527510930387137432318282107149605029632939835131768819732111245155372375299148673568954846967339585813 (-11805167523420865167573/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2478379404391279112815608600769768396489208145109183185158806032235524414583670620761054362475852505223869357250622956111061182527331053039380469723148735601632475497338017083268277592293645299236829932340377654611533342299439168364723774966571282 (-914980524166720437327/242187500000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 560 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3256930414123074296447313412615699796661017577155822185405083580873821812556822276261105421058992160862856484179930901937772482190996195321055500298849007587272243233501397137772500934275711711306987839479461397695269295474177986206709160947495184 (-29071997829849023496369/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3211133605402388358060676924618363071310338530303677432266527541763189362872685129663983271361975662475008687211856336580693594994403345932641526728930671413995060831953650727099247048036344947928449242940073354438362302500360686467043729739120914 (-2349001564304905680969/620000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 560 40 4 :=
  .split 2 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3313971943589144790345432372078981272295964875889576135832556770086656893111156810196884922207403550186742903784186169866240157774571019834279120649058359100871714198843947355886186519158484128343168005161213141839441983524369110290999092020007182 (-59162323963367763360297/15500000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264423204638052207448698131929121551501559131846371489888669070620018002054216031904298678324664689955857906106718533330440159094376290039381512186286311803961623131282119377259310285928876656342601142580291782422774666020926681736019951775629441 (-14630029022810315070609/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1914903663423071829667826796644776291756500926992280141106819924656601507263942723783069754127507447189641744291891814546058447001620582973186615509198110354771767426445134063724256441526924184266312626341249335763836525975094647208699722762080535 (-5904243013339881458427/1550000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3203518029652892318622592354627641738652000501315701748232133026783466733982156938859828333792779536830759757643786362519501842083658990887990832426713930221316071784945340731664307051355624582325407180385229026329502564394466346113819452805501199 (-1164525357451940249877/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2872714030785741496685819534949924244580832803562238176197171803253318699133076457981597786456390964957456171210355182090579148126015366179636672896761500870714453977942545827032863943951701766527952926631204957738595838285267952586233161213038863 (-58734100270459036355661/15500000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 560 40 4 :=
  .split 0 false packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3102766910218284717994703394386257984721997128391535125646736506746879578397566555456463060151012398302613088791634595160724947343781863745576759601388187217178191433375477278750166103235435469675002858326479790075259241878472899860122852600500355 (-11817020456899779206997/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2434284736589242376810032098438489298654769125917828602599519699894165201173208690659107505868484000192676344994116340622108046402756465984715436633238774675793291620543034963298505210378025877939388048448720950564606872611814256501736481586606211 (-58484476519029222148917/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516419370156053232957951294664968186667412742914768497498035961929825354799436177721815285278536078895870758740491693727913151459918010769925243433111392623321274726897389836293655851371353790456302402784491563489798470036973397230584204349714563 (-11702321500059936583353/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2855498858476723161057222998272471589172109445344460365532657746001158000719082350720081178459400134983921429904702990478758169385623347003403569252307655191346835732529653771052731164930528941342280365891878181397876593427849463333914044496281731 (-58776572631542000633787/15500000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 560 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3083690971178521221528872539864344279102024550839813105358967261706446597683044239642415377688869849442086041080142240794606612214519421279391153965217867586525303208629400371122309918052976860972497976727710454182904331075323277015165924132770073 (-14655267990032533796457/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1906721045977467358640768884126968992742864057968877103279398186557092516301304136318032893938836057521709902839372116034054732716606962459134816154886507813391412862831980260661646076509398052361070765412172480565162253873185518011895671816020254 (-11796126001120293850611/3100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2276859583843382269185527973706204861056924983032067753747228630487814810260658307051857932010020969489455323488779931420106888479473510001812881713282690456416075899874201792399686580932729925750997897621342900126302850239451927365983107321909535 (-7346001883997794805541/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1291710305212042072934773565758083193441640141002714390576539989542164157812590316621279305363360145065595094409666360543157953387253476136780031605959782661675116265722068447913673198499073675993569902590148589678260332885912682456416311210397978 (-58687332776332676207979/15500000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 560 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2872449706526113368518605047666649831870754634581708741379872229381078584237267639235427461444679987848495616312891532069966064302051096324172618284558010810004511060772251697203679437044179722749166879075572436732539192811280236742400645271445635 (-58846465778558802932337/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2338924342166578319486054621281231173893995375496087681497352400724103697397241863319912308159495318358489278812330146810872814442149143758934605094053382965383869691998043983449748411255313866167512039739776548586076340462943323862145801646633091 (-7393445011142868050079/1937500000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree32 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262884768683116177747420472737755603255846850773802505415563754510195910990661769533037291562394491660005318177781959010014297696490905028491789603624149994288504599598130236724198625640836899009083600916501397660682347248362157364111099712225411 (-14562574180075172687979/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066236036866163904014000997059336298626657880543490520144853005529977384739747809664420824234389345150881859750087468222316418831432743027754226660166778516794307129640733177845624911594596239910332131156027933568566087472878331445495462462157083 (-58784230081105004586651/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2751208039208579626625570833420102900487850468974712910964239020586867958402456871984922449313406111281732442780776170891924087968729376155252814504135502371443071263745521073237274612913007711605812238927698162681464115533844561820832274835087491 (-11602781219734860238863/3100000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 560 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3280038366046357115363076922616963014275507759100603082971983366479323925258778377274232314804239410216969486534010772573383314199966408171871406480131786859306624903997322077336109911160302757670676251474064502708881223080107515578703545731465504 (-58556529224339086297293/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3271781332517804052120623384265263638482862778816118708105124291097854586564336070836099291705151474671103460664913956802652024934769232982461695427851418736205230145208894205357833324298124238383336372223841468316573359592216611765790435584291097 (-58414812266958346572933/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838845153820497539033675725106641345363709711879848485237557267192203780775879102287542525129377880150406495304994389319016730994197455811724970467463082495767398575951382034914895596804272916480353320115068003803656308433717810086929335165346079 (-58608713356800447455049/15500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3190351722591994750991301274352551154356843999852103190918040846788614533751838816223487470538389431279141314411546422393892820972660966818676145533121046975070371020448862678757529974076327520295281788690551665732435662651189131342974525562990723 (-58821802606535549524383/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2633103855010234760526507291521830986104154054335853863469910456486355094257808194134108291338640792286846456494630313462496255210762706482900014902055601084957695644122703549298796944003317781264647516809440286476513546534462399826758916798693659 (-29560619061458057486259/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2656096679496824707109946575659043850552590059283663344927508277949724225349880157221603522228397271214765843179320832149744132639545446549143563893776292873555612138296373330474925276833023576193652354136049342246016121521275121714248338159521923 (-1163813892282162623751/310000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 560 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3004838835347265460509274481940057577249680238919405455555189954748746053535220299908398360840869720838051955784330279448032783409771193070939096554389476576956289846504226125967228491737807836570474388550866174573655184377629083961032171737436441 (-29569795940083201587123/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3092747593406529440085251295466317040838355631129325125337368585692140643484439189444978973746112668262697618513428447195115438382381440697694016024598753194348109097140795911290050518595323600736017195601787434373234721176953672270671180150927647 (-583061599383781872897/155000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1816316210484207493968033638412326261850281135700937870082144702286506890603852881648069770915834962021787515559349064613350074521211343968142413086772340249675915379882592159669741266357971308294784636898686986932611700608982876936155669606310170 (-58460749867073523464523/15500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 560 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2825087086525612779315562909260912124667791017493913822408042982994781690743528627755562005364396365348088922688415458469413184723377207709649726928278680407711407199181959359989302456098506452007055266998354538567384846292579157438791170655420697 (-58926790857689333484699/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2414506025293957700145871067903747687221458433530727937520569483576277455731770320470173004200918508328356124775032150126803034763591676220906292981610092423140350745930630401063203260440517780761257457486187982791390580689433714206849462362394911 (-119076202633551228609/31250000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree42 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree41 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 560 40 4 :=
  .split 2 true packedTree38 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 3060702079778569577828358894239274758369037346433165670847386891626401668296483674487304091404778126948752704942604674625517317426762424001557368331775260715897363474984073434040200700440262003171385722400487350036520114481195510205173917476020500 (-14791401354649396739883/3875000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 560 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271374479449672428717174929816383464015615035862579768418144767716810107048982926808781248625857421397348216298109235186874619930173560111861109001865357535207621187355051091196041888534801579366610045190745903956535085750354961460939275275559201 (-58401857318451081422763/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729272913813854760791436140281616747284132684258231027823760546549318716775210475037539360534688338749655534985579062069550664766223538480498317592558441666305189511521360160965805671007553713942907508525511131918029660142814003425726762118226209 (-58665032330597684139807/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1950346165747544138596632896395714980845615789684669629484646450015557163200819879250923972943700360983888097669321627910374593284051745910382671889459415949833220180972436657926457936611564368472828795598290968002123826714992209488700131471425666 (-58790562799326387479097/15500000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 560 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3179904220275309606782928021281238449955888103575405979047030019177198983729795358542518054323579689839662942251476514999906171886356685997885397784634722126336798317509682053879376687690884911297586978249381181400489436301698947611665263149932821 (-29520096219322690973913/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1430778726787360522422793591002975354157375018950217932063970890607386783543709742105019464947163888016528761777940596375246677405122658814107317410849670788765448436850194635901546903423895512137066721328262221763841289051327211446794616851812629 (-7392750638579738114133/1937500000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 560 40 4 :=
  .split 0 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 560 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2586172988944263074887973451931561436689173580715114700833218644443539626855066349956561722311791894755791616041288671080303745615368938120004120358913743587711101441018295587909702971747855286483961265341171331904509984827689805354820022385795364 (-29512957162484590815057/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1913569669832525387344938777254635712603835637115463497150650424028803295621839505855862630573911263626596836385307763935648957452659195107493739857652230364456030890860743413281847024474733172120087228598504753442355990174708600376509883118887201 (-29444013592246016116761/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350687839644228263242156385643103599149776877980572432553072536796946293406533118586130363549677920919456423371897739999323697451173685421430870136814061308030452131955456847382143426100451937773076591447365022944870585021918127517812629251240225 (-29468814403602374764779/7750000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 560 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2411639925152800320902341588550478043946324504454132899419876634067357241606883603222470809155809338196866896627398734490886472917180061843107890764188630088696149750320302644917516149195827495417267269554791717970153690234562932957567326060589348 (-11792139718616369028693/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1696828335150246175543908148968850514132070749337719673643337517938629640642600354834463508584463740597873136286015525768629015455530421251280734641797548214620903563188244478360118655922173884266154005890769981569584674984171751332813435672400164 (-58826784461384726553807/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 941924579055923723989042256384532061684620664829555880051756663140161318788646133897546727947290257232053131407317341059093732353310870002573542558310830141927502893891154309084911612990240496735874698305969569106048890100562935983810222287991073 (-29501858934275247031419/7750000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 560 40 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 948614889662063538546384984483626961360091329342266196520972189725969398875777034886983788628774203866026363011286379824369700464847607441347311855564417508497402237027717471788095386765128838029754257241602009530283814133900259712767522378342530 (-58841764486518195968463/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1301787029460555372537843233609974643621692370154278375944119252806064957777585689078985449831761152785787833044423525087927869987964343009965602959861171648641884004055866540241381063173551816416743705911543764951684509861715842481463264092963109 (-2353828990740731853393/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 793802296227322925826172124949556730039777096297348673328698238921658660732835866325120800000892270352324223164223328247292375605166667696190914251204678179194038833976251152245749891836972640595917905228574578077185361105967389388156458287407397 (-58478963050827652329363/15500000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 560 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3312888365196870397675800279593388212419768214677255214937030347135568710755580220943182545479746898428107411531401659457679047976949769611686297553877695366024411094163087513176934587112152662247213369950368756509428767470542392731359809508299046 (-59142979386224030028471/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2692641982848928501075562131470782332338851380181738360882502106127007197825371875783841003801615402188129787809735361752396310324268801910338622789556340092777990854426702792580322246213865374636545718318027483804213442261132382449617231888625794 (-5783677996380837214113/1550000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 560 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267208194634897706781645154221197318871435396274736771098600353088643488855509630915091252111701937775874550565118716562475224416843367482894273158284636905898975724615162447150008577614160600966563777552190000719830896584665430992448692075286822 (-7290935042603579712249/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2900176430556076919863877323547979816685804267072356981284199739966577216109707878945845383713960654531314195397279569777878118600127864125614055486219960065763490457873589392578091523694100144211769722605603762341963900411803016697816348007559462 (-29441250129666054800331/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2678365633713476063689133240257129774837991944231350743837502883735423582367084987670168759414615184646498789581634754244825954022479235959091229018427941901977101001073991062218353733051660813160383590644218261998693272014969393696429044783857957 (-1837549371778689725457/484375000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288534718780414358457252130798279760069060902492777031335557252270059837217814286995343754275159993850299471776042785707522574165384854890702326492391011429741957176201392643848426515156518065605646745692266749713708103044664673100040207611961638 (-3669263073391462853841/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396951878219980321081320844419163856205667185553618059218425500448964233296639605021853757717235701408989811755144733003154178295993027872615853305109669505559532244966381658978274823997813769046739510783140867751559749315412520344855241628086402 (-58983525500625312535077/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3298724356476453186784601988983870905739823923536313621529313530035572946202556430715273918438935865780168240291650960226473184210520480477362740161357651926194891797243476186516144960284658867301694108701456579495030015747197542947557858302652710 (-3680632399824826934889/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222898703092233236026930136252934138486462008100081594998843846589616584488065510523013821888218460805365287439920055932644738377945536875871452876038383169733057095529405247145451082906448191097432657805342739341604319800289339780471247230865702 (-59128446448554582908493/15500000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 560 40 4 :=
  .leaf (decodeClippedLeaf 16 1246486763404064120767124869295973263868981023218927727706562832347928110220598264893370747682613041314538789523783100416928218923998481311291897514191178968840870828138000458023426761686033521812666678387565011991082633125066639267180221286514818 (-29520154125242435051949/7750000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 560 40 4 :=
  .split 2 true packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree48 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 560 40 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2924043468200521441891214337175210271704239756564576365425402371681464909588731029059210925587331949323468898216240597640624820542599661721824508411794537363294660446408515991192710295395819271014949462332974857996917816455029508570643743386390800 (-14753025598242095769951/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2448116360418340057314198230595770609843956409827605822875117992425987223760253112200947074247243894766290385994775522414393567495697975086702105133992913622725979458468245872810781292394303850221498507453267394628532251042604729109009785606918416 (-29128314109589574262347/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2404487646171732720648542307279270396993503720362603602578144316927578653558521352528584118915829272731905751940498058274626537346160775956835426495809056614794752586443958292074139738953503893125271729278084009475353340022456523470094093233139843 (-29037809171306104998801/7750000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2927767293791971052455357166389243740771061400110569140423589687491704439321014498127670896150409826331192584197453370014389685904544421483205862824376751394381177404920030503340987079759886896346793219575739559737953408641065079445354341762355476 (-29282481336075015731571/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2701844754408901058036161669425761601196338268856124470887594497280544389713768066329144699328383983806785259173742260264332399111217260901919149435671102416824142021895545561692575163086536726948826493082122077244875632519570329052089198624395541 (-58493432333555613450879/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311799756398671460012595606510535005041722351702297460475223246696321477399395422072392830827956786860084575506274799157447826859227324782420986199785800147397652013454950596524327981107728467391800082412960036700159554958371894665718844835483943 (-58567936344378592347603/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2157091703997102908672758660230228532419556598653871800700434657037654342420233249109696666141323378552531320427956940890359030074689783764158466660959166674745279609886063822351992724042373288552159371038117413480587341085006555790348839463440658 (-1456954324289022914997/387500000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2291325085794504944567177631028694361546707628906911239906889862334617242691799192597879041653295114790851726598140445083408514444103952992767146240271789571400302391060919323581562380585359566557512892351122496025238191755681839279311417537745172 (-1167080705098316498223/310000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1767868006477716486000213689615161752803414203903080804435998181142727392761285582199233115655167575542097434518834245597701070218831390035444282283784140887711728458290045734911651153335838112848675240439380464620155535449280952148864396822651009 (-58976859091362083144307/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1849641852648623382058673513324965534651298438164812313525117403110754109133678978693610362021579898614426135612107921175870905154875630693902127153010823678916583124422487084048603919742687188772985560652606099176611250336397968379734742627012882 (-3577506823138400435769/968750000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2477876646521812459484207823268953496173111742931739900847931276851717156947752601290290390453616028434198530823797749340567940080543010945498905875135763137050230914221002761348356461915792969560259572036178799802310159522489580828707561656570132 (-22712928633214713639/6054687500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294213169545746317402910269717993147782642552463051423237913334767832066662211840177604834407452461734735892529305786168730920813168089462162485043897686737921507543026425322942109284506385473958093002180307803059916835525878860389339390856773909 (-29481425113815036790077/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1849641852648623382058673513324965534651298438164812313525117403110754109133678978693610362021579898614426135612107921175870902495163259414625704191869494609759726195176946180256348491096921021163109177197691720797631512078343296979879646183575826 (-57240109771517182095981/15500000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 560 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2574097892026533758771947771826229575703417739757849077331909711508686882422066671201451059679551861379808102764046667534570427647931502207040265491681540828201476735562562058911773603358200767543610354712977761746464248287305795928240237904032020 (-29313506504662254906057/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2423960748821154306079402361524333354732980180620395905154436133952195225439112461841408998639275974873340738861793738461185018849136333934451274706089535338536352646506219692028730905332679472380023375055922566438112980999086039523193519358476417 (-58703676538953404618817/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 376820930923496126598300704766864396509265131699404692717324526209249231085748711131818280674218714147881696262701567674497052754114934084141990516395445050591039391862863692979026540068983290280972409920333100608025964453821367640681952663015719 (-58231759664550289468053/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1272701046316607920788657734507882167767689935953314354923546038651378481045616007470409365635203484537006506696628729431379458100146992147920322826788323188768538970189139319689022454107631533624261115990985974154923105613883269733573474168361234 (-57852466353985312876473/15500000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 560 40 4 :=
  .split 2 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 560 40 4 :=
  .split 2 true packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 560 40 4 :=
  .split 0 true packedTree69 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 560 40 4 :=
  .split 1 true packedTree68 packedTree77

private theorem packedTree78OK : packedTree78.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 560 40 4 :=
  .split 1 false packedTree29 packedTree78

private theorem packedTree79OK : packedTree79.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 560 40 4 :=
  .split 0 false packedTree24 packedTree79

private theorem packedTree80OK : packedTree80.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree79OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree80 from rfl]
  exact packedTree80OK

private theorem numeric310Signed323TailsG2S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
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




private theorem physical310Signed323TailsG2S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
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
  apply numeric310Signed323TailsG2S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 2 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 2≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG2S1Grouped4Support16

#print axioms solution
