-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G1S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:11:48.102521+00:00
-- url     : https://prove2.me/submissions/d5be4efa-2bf7-4a55-bb46-0908e6194834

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

private def gridExponents310SharedP6201D2000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231492544235, 10231492544238), (10464686876571, 10464686876574), (10699569437940, 10699569437943),
  (10936126978815, 10936126978818), (11174346547674, 11174346547677), (11414215480066, 11414215480069), (11655721388217, 11655721388220),
  (11898852151165, 11898852151168), (12143595905370, 12143595905373), (12389941035789, 12389941035792), (12637876167367, 12637876167370),
  (12887390156939, 12887390156942), (13138472085497, 13138472085500), (13391111250826, 13391111250829), (13645297160462, 13645297160465),
  (13901019524973, 13901019524976), (14158268251529, 14158268251532), (14417033437763, 14417033437766), (14677305365887, 14677305365890),
  (14939074497063, 14939074497066), (15202331466011, 15202331466014), (15467067075841, 15467067075844), (15733272293096, 15733272293099),
  (16000938242997, 16000938243000), (16270056204880, 16270056204883), (16540617607813, 16540617607816), (16812614026385, 16812614026388),
  (17086037176659, 17086037176662), (17360878912283, 17360878912286), (17637131220742, 17637131220745), (17914786219757, 17914786219760),
  (18193836153818, 18193836153821), (18474273390837, 18474273390840), (18756090418936, 18756090418939), (19039279843336, 19039279843339),
  (19323834383371, 19323834383374), (19609746869593, 19609746869596), (19897010240993, 19897010240996), (20185617542309, 20185617542312),
  (20475561921427, 20475561921430), (20766836626872, 20766836626875), (21059435005388, 21059435005391), (21353350499585, 21353350499588),
  (21648576645682, 21648576645685), (21945107071307, 21945107071310), (22242935493382, 22242935493385), (22542055716063, 22542055716066),
  (22842461628758, 22842461628761), (23144147204196, 23144147204199), (23447106496569, 23447106496572), (23751333639718, 23751333639721),
  (24056822845385, 24056822845388), (24363568401510, 24363568401513), (24671564670592, 24671564670595), (24980806088083, 24980806088086),
  (25291287160841, 25291287160844), (25603002465624, 25603002465627), (25915946647631, 25915946647634), (26230114419081, 26230114419084),
  (26545500557836, 26545500557839), (26862099906061, 26862099906064), (27179907368927, 27179907368930), (27498917913342, 27498917913345),
  (27819126566722, 27819126566725)
]

private def supportGrid310SharedP6201D2000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP6201D2000N64[i.val]!⟩

private theorem supportGridValid310SharedP6201D2000N64 : supportGrid310SharedP6201D2000N64.Valid (6201/4201:ℚ) (6201/4201:ℚ) := by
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

private def supportWords : Array ℕ := #[964011920728561687115575024814762004734922374338931949700993529222264195710298646891351006197272325160441871149965207458473964171115108483150297529417543313421061174937185807920292533778917573968518941130948438446812080970805213701703469921821637521675269181553164579504476411465075746859997071767777972948465965721277765764048622457503188560855477226266736091911478042144260433690363484409727158605494039821335623,
  808011367296128547853792088664828260970831178328174995265748010105759268797238335272137910045289530754883730205283717406829446345162161776132065017090352103945114938257396106158315542080452590763390421422599716918177082928226519888766885723553898718167797379464926491235530911594139560748930354635246439411544846493782061932728250935184961290057309478171911883132211699389380186758078102063446900140867547152360048,
  416697351723485265777633639616614563700392488776631988610950172920361564531760671020634140660982718256319944886023920008447411828358402342084791520776295029964282946616617174645592208749903491594891883181460298407292399685938686589122155183259425895938340928628638655618089083113808889721408714967624790425652061557651685442790045601593744475714129487826595280241319662744273658362974184757372125157751484090767711,
  941111324057752761011542814917235249353197816837376516091139615449817030050988684290514674995498813809916350962633812090049374537564059794458327318013824175649722054107608373899350683607062327482096200968759226537660077848485099161664230966933495743154706241014843326027460421187493729924413784235608715156161783469908856586205785307786449925140493900265985445762996438944726899698866810638604479202166736502422449,
  1050635753925361257617193159194359251718347996011582025012266111352159561870842960290301894939706794338795466375637525378718090440964398436062559587358513617903093082046229427612709893997615576789117190913332536989703926475906977347244864787311845668339142850461586210298564755862056286147546959440071418844827046105319582410707940815771778467367492625273381483444039138505611091000088140412894749801095922236322561,
  1025643859919360191954062592342581348900574862008029757865100058250755905759146322748791255982789843896031901494603161252572134009309793712197592485981760359137481885815739172772121487075123263407208449857613560475285803134298392670302070250637395829260474955592654094287138113585231772014267417870307762673815808171034254992198354085258731388164069596150283629219092672988302230701601067878976890003774922100757118,
  992713047344058143423471087817496651289200102335003464373838385337184370593063376354351249185171835567231785321791160098021193154092943167895712081205524090974537865356147812729970395462698487572439735742078078329869312072738106503101131488437074288743071925521390420174380630571109643331581201996384649020381518659929495568950954857444000722005906014524726401637667338852134797509776985324210410131291336045587150,
  563868457751363150532519569615167924449399307050908862982696188268297481558371431343513031031219546016950653484113386173743465460805092983803659926969617481937106145220491626265099172810724756141553787701429550200316729095613105415346996736813238487870426293557613888628679857680086440625016555881068887703531478986588894571978645442399576816606492247764823107609144925357093283060269911439463806585452124972336715,
  420728843316329514015520328820243126104897999424889046095483047577265496887862397865321949943443754580576850241521893150731186581907584531278068267967176830824898508097668903211303245982265162576805797328724950487729659513955118445979482703269205677238956361305722469345401564035624713661504335722025594648667724026554749470679864730272324998751240905196141778106405128793081500159984704127286872276456378881313297,
  1040687915940571194982589869630491984035199187350061756406935686945332398705923241413361031265329538430737778770393496296316999545322956038299921198517705448790449419117885840926225167570149520036082120434148454483374083689669817900333030625641284315733197200737914015328408643217300448695352949921207184550048211555895677529234064266094759285842681584606882930012145761631985040951046975725196888625160654259127453,
  1189337565244662569516295435361880426919615036652447840039165762853353197716916433429848914925579131763313364868651661505367130329918241511975940190749534054028797996180800459557272417122262501825923512591437805800922993634437899530836652887858258664316238830191568783054931247131565888531658455725884898021456976152529671931452820507023046311663115346382681525810097589436050982714457156970984214012503495179269995,
  628325776335949711913643157434960783303159688924764786401625406004489535122443489719238735736760022189998473523785136876857849549587934336587998131663036167395359642202787548685877425843159716283579181387532640040784933482854088237238960485989551681843104654859806347015903098262122148969723266005858946154832588017001626374638008599698832060569814565799352528536962486273991339688254671157499598903470069440588204,
  1089073413793509980766026513538636749021015422931544720947922162149996635508146792052445609863451975665310639822627941260865637065067888999239692363280251356336030170013531847297657503691854179819871425965298345095997015158951153898500814052057373974519480090938814543382998043892095244502451601279149792039255631002870224882001373878053516332620697787682013406164578425511666017923384831373922885470022997359037923,
  1174183191870391188264143928978828196155582510779806814225145472212936381865565693798996979244470570462332959578889334356151085704626460358522003607089373686025841561143310525469617354724119750272723675678183872254542258251768119811176399253976523150253539312751591253269179247438518468548122832770876084662445990587519922429473035839948503707830895180009135365714376843852759282352534892249807345272694136258623897,
  660507441729294186241591694034021905449458588712570983513161375423915525491226215145576966066356283636942511807072100785664442124601607891278742531898395574650274597869046568723852001229085835510959319229963111962081517843801747642317010198542024920657256708459439648212567457469003664065202078015611121616446718739285816834061622891564091225703207082858719645082337163695089862611468573811367157126787965040782651,
  859607686121015778910506791320663560482480603514599263909253745276545865629348555166890461937272628895449392546383982985131424429664574058349146357248058816188863935641653656927712794145862868657236614448200051176666992465504161546007564731770463718484740128648107583262258876989951734779930609453056908587373016950983564237258157787954202481907170829282645571698003933638799028914913879670804333215675305884048455,
  717729421988854602536708795095184508740204885070593513464007642314421980861741144969239525576387315185024423555371504670995076212145627322298737795889872292442390098339297237999276900512837203631791117775300935335642914241842558697286708786976688798624033663881056314152959341246606491347266117268168172910776466915439965089230014829959250317093229725980531433669817182657402190411543366131357440050695150797721332,
  912570450036116963926825798042520383169194066423517794329381625159522524884247570526267010449624577864528227670200674625558256383360379218126186509424877065313538666211690757056723782907269620667665435096539579087523795734966932917813405222471023250579774577299691511747536119294736942831648506768647192111025191985592972627160061414588101263292218822949596605408665714221211273260564828108063143923996381840508027,
  1054762326372636229643012789234208126830569919404308748089152200323784600646613151391986231034259545890713819701161629342885361538422987378102993527369325153113162895809154930675913272031324681963436062980510767202364182154344187032126834298815671395468489983877177222840832108454808458896514085779360614899202318129201077415441518728195996643803650917304207428597070919946422069620213113644216285756574970204993319,
  1078234863877986348075614322055301739964377202444284971444550901181089303498841287768841663886000058695410499380764712128980175347346807617829093441698828246061559142178239575854356923768792771937766262815552747884690924078066318644220156074704595934274995991684182632016280615236007485788924115199756355837118335165054460733672879764396922364831893774572010628701940704454700296420824661500981022246074260317089701,
  1051141692638739667612389375654123208290525781154897603933765857666523921728897603123515147322677888660652695828031398336477134625723287627893353177635438462656562317248560216228414080898068965556477464117671813832136186902728827217105993835955817682254289221895178659409859029816613701591109603547920707132252959355064883355576244447065647299758137971556829857655286601787104027665315986681391145451956177452453854,
  538301021507573668849138100405352493266298127744248950805739863978344636690131460986047968233887600910042649346455164558262682704145929554630317801812658608387757310220239442549801097035333547650465168920730058396649519285936665482526363428435365770328860440161071816209485600251118472700509699677682068367621779409225125343753869966330433027928924380578706191524600780729971494463878940320704716397819814061547270,
  663675059634171404156262809769291368218168587853356659340938807767512371076588984356071159224485997323997540319657669900434837529451255895666596101426476160612264934874656094896284569654060664950705603708969129684700138638544334134254191083535368739204762668712785434067598727201547493445869393316735456858061776112491307551308152931044699481451921547176665626601274105043626362239521960595118882735464789624894002,
  445010759736481732581440667492438526813203646697807422496705227824222624863224768385107613522714807112597707423217187789771018634764903153203034117730954606680308635811700668724808944399300661670364905676882162381078853951051710806464899432775477135743529770070118577872517211047766896942902796013672925868865495015254760283934287892097554774362806141805228457909627427741044435584696318729582414573499901356922983,
  602736690085612403486660713933544425929751332388358447721313538107170454002703062621013856598476112160942556525198287092195821912915061623386802615249020276499713408324113463230217426286109898893301772609347313179395048200489873565975215707425718721226220951624404961581445902489725890474000592303014948105791122843755494852997272459312514323394023934588234474574796379891861328245206270732135138200381986544753060,
  813989177002768469357036223171808132182017801144674515134585622898246349988903497542438550898464235627861183323961156204085389024049553086385772637810077610859602824164672830938918668271817779960377292544554591287453724271324368295432542826511004556294166749561544386503720420981606780720768651564350456501814628340848542548600176808887139693643452521868183041872153515558475302723793001565536259094530322943785197,
  541904151547679189279939567050921118831268379922266619856269274176633859363780095299096811815625848340084433495463087943974184196112537963764910103475145723985766068241523224677028615151954783295536366229856489152785593733560613138893569007119737902394973417277118431311889786555336255987482025316164398200965783926881961073608295161972639641229837823891470752249721674481821384102758798817274541475484875545871159,
  765651809434417104257922479050354250868675994281264228556842039148767884765823623372479904716132735884158536891454591146112113128798833674439266472619332895812946787935558968250843473333318858776107574865277150721722455749093637508378146601653670815073042345410928254955991384359516503191514127074094802778400690219169833311554230758094611404789531174605675995060498175379270104097372728937842387232632885787209204,
  1003483118425788164181417614057287071385540499369073811725898031259071085811086921827864196148953338621736540470768932558806690572681991602290262481821241108551090110526810436928325715652335669862692903920352449432640707267251281874353916030154220510969938219526505047433384384478398277710848951940651660662080063398625806898747333930972904638072577383607687189686003800119567261702470976590388402787960263440788010,
  693232604148483469790957557508884285694788752419627185880687485088947089998037689812341791755750872714905890003208910825150493700411743122946895825947810700564760850698792138238912311860264698160284158405811148143371073256433846621955418347310294008436635567930611756288058738641790313076050650743051481053521190934381028482201854668297177913472923393410432597479744667020565575701613959895372047600917454444743035,
  529883045823903016035872658975611195542810244153241341795338883780164889060749554610184825967906888224886576450322433792432534006466751461408952931956064841106616981738550799611926286981943319708930750017171754691209524195459957256886360823632959322974416795010825181891574587183293567502868380457633419446772343030125704641655715936639637593280404479583743826326380441082972116240835602236584512710197149565941260,
  657178267729883711917187336300631947363527547037426687168839572760064193012416166121102270057013459879025609561627524095666097832746760623054443587472565111395112800350502911815157011141183080424805926243402614480230503916427531397431310081726120472971164073112829220416556615326069771077209195954996152495599491026580892461495784027226844535924902212659528473809534786831697256914377671199913590045929356494777309,
  639632995604610167755574547434258094490789371699578749219619987891178874170877405921914378361668476326750540362298535093752160679710399812285836048267157447584192502520330056181434812131674782031017547806851557276113226249950802611370184651432513805402199786431257900525602451988526300353751301970161916272600789082514813121194647528965128276955450790472166421979252683480102556135282857739393418166361359411520793,
  1046043313225302280484648930770241853154881246615003171216924492150337833709318779430757996106973416943752338844623098301747862760469723385546089302451555962038290716486063534157362790097112759382665390908815189601539853776188419217480468310488573844832711252673846925987274306237382292999843159320077276683674210737658987830540290156763994714423952427160964601643300927432557709018800310002505389799715009603519961,
  488105916042722894613731850623156106447022674569367233159752335920363714129294638796541523314017968398722959037733710368096193442037973847129410694462411700816424401612540718152447144846130774546917491596339783104769150154261934727683112097720654064652108230188072001415224099788314195511771574199837342400263959466214765071867174522917894102166552580894181254573549108909315350846869894136794162485502582225280904,
  1068522134538880861522503669136883271665703253079681937794328073491229503745010873685069873876867358718582850455985352499499696795175463876022636586331377865139821204160918199879888167007085178125238635172365341923668277215347408331562894252577527306592634313021204145530775833245566286941235360000315252435016325525877434401094760041933455062076426978396698239086285315224935301518163149072857157247515848651548052,
  1854518686665525450731134261954751673180510917532981578208630337392513914691036307354810683646291210198047260607732009397683187796610745083221155900449045807989288555995224760605319644175110994895146254532342591477807059598098020803261753652433085429598582560]

private def model : ClippedChartReplay 64 586 39 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP6201D2000N64 (by decide) (6201/4201:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259199362315449726309440181558659047854897353587172732438889041082073443210730909660244563114212254567570619762794177938376459288976774402580259447726231442543849655071101331188206940965922477691593044830175789257968122208776196474188987526709504 (-234614931589526559/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259199362315449726309440181558659047854897353587172732438889041082073443210730909660244563114212254567570619762794177938376459288976774402580259447726231442543849655071101493454156255161382936019085344477923798823570735393230519144892175224832256 (-1876919442567071529/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266160743336445564632211798885188450573416603873752752972389351441734965151311186615743091444472089331000301237122853901713551257495511255655964917374290405962968119715268897637980710701903129410333659075859269392476773791206222096681239603740928 (-940464174925652223/250000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252897177033779956498005906345160623964773487335926282235937139023851258832936528925942510901426872698848331322170995099177921736722174796051897565840550304375147383339264405574338795799457458088279090381169079352392408675501485770345675541610753 (-234161263771507653/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253111517232093168742602354012286487633657131684352167547758549363018996176502823612451437782844429143565962766309549578705231579797866949547134156414303452339986231664747379849357205217189510724825349507953710063534497923336494385629586991776001 (-234176690228424219/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258360312514956312263661347955551779082125837331137802733341731573502948800388717478671427030978472194942490258449963882919926259633452932872614069037371961665187356796714486580791626027342367421392938783973697472810050951277368182096426252009729 (-1876436237166471243/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3243903979083679122037499953654122568282214425818065565453660101508149357276630355320423325624760444746201521371664531535502671009070210207912525236954052194825384190170340151985554404125960650638759194784556565188386023681039367606841645983498498 (-934055532260600361/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243496084138292209896322152783897600680900131271553727836288484019398669771977131904765638700557369227980973887028378579748542047297729367250509396887882567083585750686670952160156471891898461930447827473759471277937606095708295545977513000730882 (-373575228257428089/100000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269691795588763335101355585994378168064144215998468174887684731641216262901590567242176820392403578975891003101608064796792051036479859970434167097233402412532027574605632331486784463479898009374456925778353083088475823122442225625676718335611010 (-470740462610415303/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3202651969184559424080862814106323061410931699585994262125906792643735510116877627960916742322826517686580903640867192451790731999890444852623889428632056056968530759040449827680806180946021966190136758403892550281302854289261034232506335923880066 (-922177369194919599/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3208161494250520459463647686276655690924898262837241977382232518809896710724137062694461102399393857875981196158896383800343263701645068958607020966355115380259114205582881816543159786452954599398625217611362165164553984076355857030050550221910146 (-923763783345074571/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3197805625038424646598820648869433453744741598111961504690251273523730743204317255816999537523705544239498264984219775463546787494325623417836555053403274090234657747953566153538684103509721914809768874507076152539690365366473322753071113719787650 (-1841563812489478659/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268029011583426205099480567699005426764289993503076834803030274876515072586310546724255640127112007505796405363364889900659775684816663455288926421963796753287505219932702953557121143244911418293237111043289890058753956561481019875732099472195846 (-376400856504110163/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266193171766011085354552347649692025301665053147671657407479730249887919032253137206644943299973175847140738419589911574023548486933553982204507197506704787241913255334262656335084192464770402409411510953993217140726770599664153337347502069678342 (-1880947049432792169/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3205051073893033382807119453787703584005928438731441948218135626138959342010262802486225201335494283900192601691712745794823000020350847891952951874538119032498287727551035561297395526053508210180031424529450347811537562313466222028117859140505729 (-1845736350006592821/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3175150629251813375420434347086780210178703591815745589316702140367827321377621091757819555767468946458812067038565686729831792533809852326720267579616112093124219988973006967064287467995094267084638577895351244148633534911341697051929157362942217 (-470750839503423236709/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2580152631460108517287972712699800221365381083518259374457047238171603717859441143805073986506039705012065526027118985526880735797650629353632439014444351314622673133316533428400705107233809286120588824053300952447551048845973275959738587996393602 (-18763679372822445831/5000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3183695976263794146732884439009808333839154116385584763274138724255750925085918365730145515417633637263827249417620446610647207757472626919457687698580417239941444711052457453467623533685059124271875697839333793966420591268401459603674625260552454 (-458359559529115407/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3161734818635241374860308096813014112516750906824659818107189301290779355755031753820662228812624463205595158078117170887886523886876683950561830861923843753280130501389207710365837388382894567158065999116943879564640216163026095192821206331486470 (-1882696951371436792803/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3267463376421611968424260466364362497768044765946590339165072349027935349220881558116520713181195441804762829851516083982591194371593378948176882176897571283518033963613451248275759819403266204656990370701044088029084044149779461041205869371359494 (-1881678535657553859/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267932351421080731352181044998783977103314460189267638488931851844495599087662929429943540658767582521146578722099374785267598599947025501410753381274804428053923754231026365767887989038219796885070837533487720825096068395802354008824352144785671 (-75277946586659703/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3223748342644416380557109418358087375338419764159589498033975146731934617292780820694731626604763132420547666843830650775040450414611148780538862992320900562778025420627154221391368236934784946730320067836782515650277825216836361236008069538677005 (-464125951940167623/125000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264252206533552714908762019860839124168286920690956348434918604072257645923188337325371265104462793812512741770454341435358903679876445889633572221173810653198526831928060581119599219898254335701211858210804009320029446958551590437505055468716302 (-939914642462548953/250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3236852553820908328585198366950427752953271581037724009095435064475880675057118062977963941876474986413877968393854400776820206599918455229594393816665693477244852878165412000154614859252315464729010529923964433965661917428271062421907234120171791 (-1864050262876164291/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1816713556422385507636161107109845653806466970236543488186385784923937829454113268850639436410187834516718153810603822095540784996511488082315869360631796698486182592223764103327590963859168642522564279051159393077751549786947394924855659956486417 (-235244999100560723481/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2684228954248350683228116649005926071074193214089607474805901322545741264230692264565343133524978510526465145198349907089335034189383552754199535073218778945140641471305615032439266890490252862909502148546927705735811808033016815499951737807040641 (-936354271185895077/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3268887153784620061548672286245360551157303639914577093997495240138100533858481603058876855089908184317978916202912164724372247184119825666641159583138498322713969731206689998828639592915893838003832305341628916449195199413943491104038041255579922 (-94124924378219598483/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2929175364855358000433019114615108779613208994984318761080361601641640203924056557777006106861712798970618601690072712145209795523791339702032341650363379583875080088499107033051294931755179005264166688285830285302178136719373685944368508338172178 (-1874690762952304254903/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1376380960856201140586984205019484998581499884496885320842300845996110336171119562228597730046919606711202103830595063853123294127144426883864495878300533737312836618189082893808790821911907434478335327417333981665122674462266443170894134089261333 (-233301771890519619087/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2983559299865955198794718229918988511271772927245527420814080983786767253092257274363532372971273364250305262235790569740207629066658886205021745245228242946937339851683037275005531737732439017718615949315299761388210158437349951397932689118290189 (-93897433741457621421/25000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3184140206678453780260931595823189259968249261067902987034550824736913250360616537433012654208818528257517253483506057611141910749469399028286694393485208580036342654120077906915426006388992725136449536502172875749655851898323950434215297421857031 (-458423525461683879/125000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3207875056146152376577423471405124653996586262342605777601457583066211650169360580215813861041035142242398378480051801732870708003835341002018221853540081757802685848183350968406303550606894318083605634186290543545007798562830479008591122102386960 (-231938150277825676887/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2406429158389749982650814739296191928777900492727794905477974394198168742211322061214708184527408151173599605035632594662214417619785839413077860943880904081982406521786243774674599575455014086943891225029078739305110727608126610701879530197573905 (-933879257393114316657/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243096420023221512282317369168551062018480982965504748181184591980183052903306891442400468579759059915830330837508180922334870348076397439075236644999926951023932882898607828229649653326608504551242421587960119944308001838336657955194153287725319 (-233455750363827935889/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2547640330774915958908798664988676635004590037401263249356473298273710219637352554973149013018779370233524016235425284037417771617174748645533978860752857438382731240022791839408715811264308761857726983083417962916960187520536626514708657412489485 (-467577811950604868223/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3240537908094712338291278986662254065052730013646942254710826928361749931873566349162312004678082137149904256205399572512104309461518141116093816432516910391400841311523549974795450014048448081929902600871998479834426719767753441875081716845535363 (-37323451912348159257/10000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3229403053305881472048917801209324940684495102256991054102121969804807076419038224822470942512949920256494360141428917840248222094661677405071052817829508796286312227167197543662115777694493889025733484212007219213620062223747586601358339837165847 (-929880102637584111/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258220388399591326184074728457675842731394410426588432328025067660391909820642689771562439685163988113266433505813112709862883498379953672691238589576325802397781367793287815882484903244539984936787790487049235184431395153330336717146345604653335 (-469088908935952748931/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2981106408244185074471246621336548139846242764842741288215552545419639702040293466347790090469628052468223051653587092718371032891842341632817221010360814351074353263988113433699536161265368913382761760097056876143518530652857637795271657513713930 (-468698521050667599/125000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3098675301955771361487700993253575799064241852774726547065683325663812648398712735235044398120955876054722935778132400583398048502500037536078220151503874635596954968758655175383073271714850689923072381354053136711077654874412315472893781810413699 (-37245008067583749039/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2232240617359629148257125076473242567582134445131464158741714977660777378740848839430789403454048247460455011516879853062236652902669172563631919952589848851078511456091641084236137353976906998347978915021217419632437640394180528479318369331753241 (-1877208713551691894751/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2144032554011896039709946008197212596184292314160868496765080048546886735051742888668631637864153483809544018667480687686899476595813120558340697712674609125524749182956709367131415378383323103445276398029893627429608785915737796723797806936269080 (-937994936377611821631/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1209033151460931018374342736803915020181885033912725555667301828307728160995497152218987503906944908740430706574435732744501273261498208023346101266281131334680912058660657615357616716441670609754982335655242446123584592569654925806080241299042586 (-1876220260576039937529/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2795319741703737300064965806253682529395605162106100163366099678182392469541938617168145155650562846170091478019933362531566025577732825610544640880170397655177018824979788754553555920705558217893650850083437359311326467771563067465683939109908763 (-187657976321341758969/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2417106629063575597444549126238719633720051967517951714003058561503352599177014860175089795172197730978979859229962426854252562390713169979237112412291996763712751206050886545777282637233914937391564825987646201189267298691676943186764777852920091 (-1871622639473755254561/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1822119987733950846411697600279910214922989089786686258045435030282398529303267318856503314146819134749120311166796152968742820940467059948343577921683271725113676100151395282217164488560917415275465166404526980763862233122795459726979750445064476 (-1875755942969875838169/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2035030574171471855722278625058374011390537257931998596607451970577755903570741722928736301786429885411834259163237574110351232011628562201629635245878304031970408093333526657688400357946459388581353362517341411888733144032158742109535568423506205 (-937050675438154101549/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1100674088027720709205284627965610559966808022015977917550797408759675557816927760905003989102999880550441103792001390184766293188654262913579076100196305627314803979279218431578537993087639836408907105819683489341926022140749582722157222427111710 (-374201681579549851467/100000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1647898861992675890832109623648614669020741223538816622403843516232834213172830893054920460233944816237181714600193110257532751258289992744060560146672540033757052551758091478506032696026627461161069506408265048385094812635373345447053547399172382 (-75294383346796345857/20000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2213828249943663145726854820737120917789524918417602316824588283019241465817909314809232461718003444006499428730830904620037104140941846599432838117043056694763057032742479047519901289610223580922523508006896799393422883378409126217734244590686494 (-46800790590008438589/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1142770226878952308196810290007962209321689053204689972543647814986805310469991027155001521395348480250701014140713022290099230891891276222240406877483038526791733827472313986618784455643698849737935627188886086525951824557859725020044681626874142 (-1868933115986205279231/500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2454721106854901650343322326547418057754290078770353323227146822313315353843270241485414524329327769566548568218197666573372411205152107961519236167939933460427962169751754948664773028054207065652500181169374546724125193622297409725363600446759043 (-47075785517962923/12500000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2551245356312348184394039276231806664936599988647053463896556364816374314050037308744636290109853621267356412335969002391302674667351359912859505978552969444974270919626699511157917925538879061980172449831625169515722383601929859298736997534695707 (-1859141958344331579/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910133115847248761110460743015707057112154584689400437451039748091278031905215090276630271244594988798631373595882754296544369673304905982724557551234823923732381183825456703027935730110524644257945027441938333642827943500984189102225029410386205 (-940893755660132816247/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1655173144800320512077934205584011693312858684062363877442003414293696872841747771086247303041920562969424850586068793378438151914871040996366669418521499920567564012131846906281383132592556067926374279775016175872387755266260711002375820586160404 (-182921398143779183667/50000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267065874201845530830768412594029166824568463667187973990401836688199987319658889594350772485935440235354618815022610577229331887827252581009975161296460827682058669216416188525320267757886432169567433086464334172167701778701053190980824140026130 (-4703624067059464071/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1865865183857682678959235053371265376153277687283664184997136178409170777884309117548261046389647341414891981388733462745763299093389912572311153595695878836670659599157827339898893300091030879545329425269281902572247102028047164822464942303289621 (-466467792552638022717/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3249271261857382145722354312284243870318398483366261945919473228460384767689932558611055081266145392786308362693509590510592965056838229744002522002310182654002020611605579783867602412873788392918463671419558187214754451015377599791664263077376287 (-935600987619643695891/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3242762550456812729401315338320690844041913563799147490973468954145039058884807091367735394956278474260988918573898058936157647821938777857697260383365432375547813163896092297140892832243252712581690804043272722633730146351871195280810842477011232 (-1867453735041178203/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2048222615600571324293806765794141017152119304756808950191468064474124557500312081767147788529398597051571713157944526766667176444711694192856443068279132119004482720444231172292242299678356046425659391176538067316226817124639941499957106219663648 (-469009664122736200221/125000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2562220204801721113247439262679943242330640426287806008511589511011383031254327382488342974268782182079148273633215911417656716173249525227043123807697703493238667007170401203646958698897514147402476080793314433924030854802310250994586479808491809 (-934602757969512755787/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1693078410533555518619042528611530293066994832025946105050930730514696995604310687909662536307163051667383728089429040735330359008443278335059083977939466736207343094535623563925855727986066857992171891911968230544537435706504244684532630149853473 (-1873138561323959647641/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1873752038397485192664650740997211316483716429598256906049621458444730691854175896516014185151584029423691427307299282505831821161962109908502359751039299024735942803926072462220488238803194334748259238667536581809547507524408078894806586277699875 (-374278784088330627081/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 888177387329803998615155776942198979058636380914995588025099504111475741758610484634418734633194169125628678132644036803803283060476292190071520139533398258577736655971434489409910878573907136057151613477055271081919724728178254704154795569418531 (-116746021523020148967/31250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2025757371709051557703396109016489935336163870110305642300167061592865175850664664702838646370224922714725075114281373406340006457769390856412435206996197058643373277466610195082594765412890828424501700433354568107175079348184263549972416432161057 (-58746729699026472921/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542215339350658775230263854594712089987416753304006305319111307924778107565988723606064607779398916789280452067270946434426125823564245304755203913770420963379139768162807978085526361404357655625000413862201999298313967193677573011900925591064867 (-1869643011507066641457/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2660677631459144413580887004138554107928780185136774919498809855253946909777074227340307418309645858879547123665892532694101345604283002924537582578746830584668980200529491978743180014656223066945210991284579318995710514140923172276674662209720609 (-74819706526917169113/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1728627783417473944840530076594637316151045702733102860762929711861152850916163821713067799124298139736347007512483011653136116844618106004222376317739558207529592569766636636668591807323519983380964963316578503604644591736687146239761540734894369 (-93717855455300868663/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1820597779017263753677186509036334389570217244443772849031455124999671316970683053936165739408626802442542606301919443968505692223193265915516224079093887546440197786672968517898011953376940197398184598345266627229451210461906475537542459917160739 (-470700342381423744573/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 926461297304487002918965077485059123442000389022729981060405572442100806691808697356664913691187769581572237304247553132367131248976388611930093816439961159990289995972513034751458221038170243342602599770327490656471901248277335307627878740697379 (-375448413405080610549/100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 971456928462903353634390634572976226817486206868215077511306755177161834881377401699058407600915320180176067870567068975309552590628615316434977800569301330102156772790671304635295657763312566256221448587592889400827378667277614212363455070318869 (-1883063101363538543469/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860349161756427306901802874235366073203933127293310252899853754283014751736402731753578692079862183884868079906922442511837179228428792137355026999546854415778234976460961480338217948706226113574488143313143217443142057273771278044291766220128543 (-232650249030687021/62500000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2934603857917800825878506565253101197357052964924845060055912029289951613206533491599811122977714241557655655626727090085281313725946598859263500166429689132114541773323383920022015232272046143223300068477107256632154175042444624370864391035781249 (-934014694463138399277/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1700411715687703522795705154754310844975788836914672040652198216310193785113298500311996308095820254034498930335648110414748372095825815384211213096359705669988204626161476741990699473053451567761555291994703395123125348742070208866299082123161888 (-469763149216308722991/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1759020567155609000541854527178956780824197637937369793426868581263829037891566627009256442665577390504566641249247352342962629834196725856090478688343343040354496545418140513715477811915425341856503400247256565265850266959421526205243605661942048 (-18454568739991137/5000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2316484077282250762851425461436657145414264184732713402091563033102871946290491550044807121078000965187539337323659128949356517564171894871127888286121988927475576825927652104289718030540234829747348334976424942615093363640617986948467026756620417 (-1863631312238819199/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1931238319216842478135702681308018986767826301968653927073838561628584558379544577428809213693042787832966412237833799092778758278317383991239729355404897477592770308783002999033863380262478662067672156320086765625715097915823551093007389890085156 (-234345688972120751451/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2303293312152789002025064990640564141297810118678408879208097502411181135962018480821585952142084004532741781036276972907031814576906753196225676308067052951795573119591628539532289394378971988589656924123279288975982652145340842480475432552976676 (-233651193497719836261/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1291896879381505992984394086879399297074153006071532394301195466670932857826746270377874527354024328355696750767530592891631454054682029690618335597015550451379192065467246591735629238774885453436643556452263070782229429862663064320040160462700835 (-466074639133418653119/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1211615782847897303042472009486253618827970285491848641609607252695908739020849242647054798372424035063406799193953742019014197064230074996971116264797277874472210093156975484969287419506089102276398913826776697682061788948444325541918159519084837 (-187682972632418016531/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1268835447277665216049923760238520183054803556157712087458385261495591417992292426366072145419079496260508780380662058788038820213343056430978808473020907889261008817119467604360904067780165573119210883628390046791915997091596177063230080972308609 (-90471209990591037/25000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261655119099671578296997354943984887002145173805564697776455108578627915780019766522053409183317124351493146822207366389116966897379448511583423051514372644063626227015210093010278151978284329946536580986518091779659343853186460432657073342443786 (-1879864468072741119471/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2781785469643256311268937157302221564582333586441326622701900058008708903523843643317486365272192411331877499641202669211252751449401287666535600879862623502050558058468136343206539332583125423470381853189351562850876904210829495225580065545920784 (-467645737291832358609/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2276212916678050086079135438437100253685990968093671746056233220744268699657724700572054166546639944886607210786602763056545269706146358553307004394640971389536577361346936040112254085089332592807378077611529200095409925230452981850445530142294286 (-941109099619442657271/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2172509169196244655169378943468546827703654412866510096637846724009592092559296005092100996962010997402840029488078245139096460872183157821478688158573765795548704197340302298082092728481208454810860043316843582859721126166494784633553068819857678 (-467226471502862991321/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1798363310937757528183169355511532320680722946663485742562697903221275828263222882107449941530081083321067546148458413754708482871023349117325619421753285905747307744255515661627684072103647060138994517969103034321801265644204933963702194693685521 (-1877228419245768540321/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1947207276094060415311212970615965949904623530888451817248260935765050653535610081159503594697040023049656622524352142706195041649237379408867482530669001579025547787598330478989814198310043144068550987079523920049031079070293593484270783058649361 (-1875777613877839254507/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1680069374844320654699024985553286795217305229059059343119374737513883883285775188935667955823261895989412332251691148204698370699567447921579854719542740662907159486853519690369146758324417424018452974276361296868452638440343128332929653631050001 (-1876975998452549767869/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1670627284078843674958014132267635880306623686527000978868694172135255619446260639319565466505107581510544723298274197547752440758382647462649160958188859219221301325801468715771981960870680346883109018004654984672868195038687431468127275291181329 (-464404731088153684407/125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2897631046280981831505777827889344177866110638874682791842069490530417308443580145216075977424109647298436800341393018234492411552377293959546309046337995347323941396039080506038242312004722045060821154666361818475976924148470463988142921124290826 (-46752773828642152659/12500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2723628402200109283256430992760506320288841306985426456026990480682067593409157772485051256297449271285592882838997043635465146980118953544472475526181545380961086397567820248269215615765757831437552230798183614234281105772679723140274037189619984 (-374205224730987375933/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1951369523634471501368505111065201702968640357732503834601510342470362669821081810411011705803421173515423148904485592788827541631068899750350177847866509951487515597462313110214603009214962681166370384800916802188748655873343459048783224979288335 (-1881728625218083079259/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1722926683171224481508633506150934114170747058312084207374225635319348075590099910231060219273242476693270669208708094063103941278856099144064821103943715209543335689564987466894338433176040431912281574271116908980413674689072457625434990162526481 (-466061096745541881663/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 928676015785733807848569690842292894558758565458205206259205385650560022207769472592399980187595464768872567955469282328202959208946306886719272654839220185367764228780362175187553700260046215011603090032796959525929206552585439895902156159353103 (-921751181418321219093/250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3058452692831659805049693638304504182978313061018503469546688256051897148052733461719859655724697379908231759624420097518157830140618125017216842498779666046005092254987146114741736933946662376632681364047163884627052847400761764459844817251721485 (-936581214677125719447/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3255964099015865415649999530780283356246887199449261741413663641397713471608078524664641104455695178168755590736384810191639989327660644313200389892979027340204169974161888174359083393207046246768468122031107533297980868655292777595756942329905426 (-117191018568763944357/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2384639780273638428072872258822465038161745455451281043278030059248865697391672318250398012758960768507616372225038259161959416872553282934385446144340954043026767778684866707538710014984827277784061316421603660988913020246790335623912834414379137 (-466552971217603799187/125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2128100766105755125933505390687632763046485590940823398557415142057584557035317944640426939920066132441420573963770869923064515657557433264291407075358925308522421591640692230563165258211870502505084633327751707402964395478601306821453910152323346 (-1881953447554728849579/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1279434672969629584450148772604327756313543543593380641512499885906091132839850660807981340944082793191451451010946886254239629297410894505856191140221699365593203791852084662971397186634093940155168877726757405741110967862245015533302615210021141 (-921404811302669204067/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2181505570918905699867753829538936902760136333021555080968147979852932093770102252301674040050522697662197277114751533056583411829408444472543493675362424623527916409967498364208980057879608109517007739613793377645765470517898002364330808603762977 (-187899220942569866367/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1468541593946749839694116434920155177358022223190137661233198521582179240524798582160703417688636997501630978455541356783195662334842647654718736429333508665276011230369930988952100615852778721356939918432310264648958065248590417884894269760037155 (-937434738921031761603/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1258221921820373715625878986067953287692943771325796789665947205570088661741337259503262726201989561904859476402556581875790159781325578996721789100916191153041636101820869211758143545588192641228276958791431791388943692452146673435839920555667733 (-936999651668537859717/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2876030013525668156606046820326514983488084019486215562275242074300727058083343633255566607862324652088783656009273941620234060146372712417075709908266476574366484535356019166181764947491269813564895652302722382741220394131378789333925073357443359 (-185175909685972235343/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2638415788054759374069492357999545325287118599279781004203035794195488765359251239163962046975226485058717417957894059016860814063661745593915221177926500334230673000289927341553128095303264508521990858106308654129151218035127214961675347818836256 (-938425093217072901357/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1490997148379796733225915823070439304359372619698821238696961918063156171479088597599869648602794277529034478351935259505375425792878353943007878065735437408560678338073236074389382812098369613217683579004933531458428779016241583485275623319830797 (-18239351533617537/5000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2534340793660017284304338154985857267691104686395379772189618454630087507469827236907750308491926004178902178675234529531563029948878572259560467557578994795858833768375670817909599749085311633998955049282503357549409498550219583920882207860429089 (-186963322267127266281/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1800779893137185690147263089927907604504245335510131956886535118901074702177371419517051434240936206805752294250503193106104973466844665205794825079453591558070193803710002980279289601870821067444962755737903274508214100702914372973587869470572835 (-939533818819897779861/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1309643148621330849172858167631125373942057268501713557151253033733775194030630729315718513837243573056725302139898002196822178295915898898597662016574756600020897991645365924252140927478463943004220008988802023594478842465354646359715641063256341 (-470406356306436391653/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330372963615899373097264099621695250837488230483300929752167824476378842336821214612433343390691593917300990305063877018419536499684876934956311931581844466007111750188453181070331144490839273679506039217284410893478722749660600051337629863411981 (-115306963652468128323/31250000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤586) (j : Fin n) :
    Fin 586 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem supportThrough586 : ∀ j : Fin 10,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP6201D2000N64 (6201/4201:ℚ) := by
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
  by_cases h586 : j.val<586
  · let offset : Fin 10 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough586 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 586 39 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259199362315449726309440181558659047854897353587172732438889041082073443210730909660244563114212254567570619762794177938376459288976774402580259447726231442543849655071101331188206940965922477691593044830175789257968122208776196474188987526709504 (-234614931589526559/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259199362315449726309440181558659047854897353587172732438889041082073443210730909660244563114212254567570619762794177938376459288976774402580259447726231442543849655071101493454156255161382936019085344477923798823570735393230519144892175224832256 (-1876919442567071529/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266160743336445564632211798885188450573416603873752752972389351441734965151311186615743091444472089331000301237122853901713551257495511255655964917374290405962968119715268897637980710701903129410333659075859269392476773791206222096681239603740928 (-940464174925652223/250000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 586 39 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252897177033779956498005906345160623964773487335926282235937139023851258832936528925942510901426872698848331322170995099177921736722174796051897565840550304375147383339264405574338795799457458088279090381169079352392408675501485770345675541610753 (-234161263771507653/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253111517232093168742602354012286487633657131684352167547758549363018996176502823612451437782844429143565962766309549578705231579797866949547134156414303452339986231664747379849357205217189510724825349507953710063534497923336494385629586991776001 (-234176690228424219/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258360312514956312263661347955551779082125837331137802733341731573502948800388717478671427030978472194942490258449963882919926259633452932872614069037371961665187356796714486580791626027342367421392938783973697472810050951277368182096426252009729 (-1876436237166471243/500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 586 39 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 3243903979083679122037499953654122568282214425818065565453660101508149357276630355320423325624760444746201521371664531535502671009070210207912525236954052194825384190170340151985554404125960650638759194784556565188386023681039367606841645983498498 (-934055532260600361/250000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 3243496084138292209896322152783897600680900131271553727836288484019398669771977131904765638700557369227980973887028378579748542047297729367250509396887882567083585750686670952160156471891898461930447827473759471277937606095708295545977513000730882 (-373575228257428089/100000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 586 39 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269691795588763335101355585994378168064144215998468174887684731641216262901590567242176820392403578975891003101608064796792051036479859970434167097233402412532027574605632331486784463479898009374456925778353083088475823122442225625676718335611010 (-470740462610415303/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3202651969184559424080862814106323061410931699585994262125906792643735510116877627960916742322826517686580903640867192451790731999890444852623889428632056056968530759040449827680806180946021966190136758403892550281302854289261034232506335923880066 (-922177369194919599/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3208161494250520459463647686276655690924898262837241977382232518809896710724137062694461102399393857875981196158896383800343263701645068958607020966355115380259114205582881816543159786452954599398625217611362165164553984076355857030050550221910146 (-923763783345074571/250000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 3197805625038424646598820648869433453744741598111961504690251273523730743204317255816999537523705544239498264984219775463546787494325623417836555053403274090234657747953566153538684103509721914809768874507076152539690365366473322753071113719787650 (-1841563812489478659/500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 3268029011583426205099480567699005426764289993503076834803030274876515072586310546724255640127112007505796405363364889900659775684816663455288926421963796753287505219932702953557121143244911418293237111043289890058753956561481019875732099472195846 (-376400856504110163/100000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 586 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3266193171766011085354552347649692025301665053147671657407479730249887919032253137206644943299973175847140738419589911574023548486933553982204507197506704787241913255334262656335084192464770402409411510953993217140726770599664153337347502069678342 (-1880947049432792169/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3205051073893033382807119453787703584005928438731441948218135626138959342010262802486225201335494283900192601691712745794823000020350847891952951874538119032498287727551035561297395526053508210180031424529450347811537562313466222028117859140505729 (-1845736350006592821/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3175150629251813375420434347086780210178703591815745589316702140367827321377621091757819555767468946458812067038565686729831792533809852326720267579616112093124219988973006967064287467995094267084638577895351244148633534911341697051929157362942217 (-470750839503423236709/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2580152631460108517287972712699800221365381083518259374457047238171603717859441143805073986506039705012065526027118985526880735797650629353632439014444351314622673133316533428400705107233809286120588824053300952447551048845973275959738587996393602 (-18763679372822445831/5000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 586 39 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 586 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3183695976263794146732884439009808333839154116385584763274138724255750925085918365730145515417633637263827249417620446610647207757472626919457687698580417239941444711052457453467623533685059124271875697839333793966420591268401459603674625260552454 (-458359559529115407/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3161734818635241374860308096813014112516750906824659818107189301290779355755031753820662228812624463205595158078117170887886523886876683950561830861923843753280130501389207710365837388382894567158065999116943879564640216163026095192821206331486470 (-1882696951371436792803/500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 586 39 4 :=
  .split 1 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 3267463376421611968424260466364362497768044765946590339165072349027935349220881558116520713181195441804762829851516083982591194371593378948176882176897571283518033963613451248275759819403266204656990370701044088029084044149779461041205869371359494 (-1881678535657553859/500000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 586 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3267932351421080731352181044998783977103314460189267638488931851844495599087662929429943540658767582521146578722099374785267598599947025501410753381274804428053923754231026365767887989038219796885070837533487720825096068395802354008824352144785671 (-75277946586659703/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3223748342644416380557109418358087375338419764159589498033975146731934617292780820694731626604763132420547666843830650775040450414611148780538862992320900562778025420627154221391368236934784946730320067836782515650277825216836361236008069538677005 (-464125951940167623/125000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3264252206533552714908762019860839124168286920690956348434918604072257645923188337325371265104462793812512741770454341435358903679876445889633572221173810653198526831928060581119599219898254335701211858210804009320029446958551590437505055468716302 (-939914642462548953/250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3236852553820908328585198366950427752953271581037724009095435064475880675057118062977963941876474986413877968393854400776820206599918455229594393816665693477244852878165412000154614859252315464729010529923964433965661917428271062421907234120171791 (-1864050262876164291/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1816713556422385507636161107109845653806466970236543488186385784923937829454113268850639436410187834516718153810603822095540784996511488082315869360631796698486182592223764103327590963859168642522564279051159393077751549786947394924855659956486417 (-235244999100560723481/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2684228954248350683228116649005926071074193214089607474805901322545741264230692264565343133524978510526465145198349907089335034189383552754199535073218778945140641471305615032439266890490252862909502148546927705735811808033016815499951737807040641 (-936354271185895077/250000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3268887153784620061548672286245360551157303639914577093997495240138100533858481603058876855089908184317978916202912164724372247184119825666641159583138498322713969731206689998828639592915893838003832305341628916449195199413943491104038041255579922 (-94124924378219598483/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2929175364855358000433019114615108779613208994984318761080361601641640203924056557777006106861712798970618601690072712145209795523791339702032341650363379583875080088499107033051294931755179005264166688285830285302178136719373685944368508338172178 (-1874690762952304254903/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1376380960856201140586984205019484998581499884496885320842300845996110336171119562228597730046919606711202103830595063853123294127144426883864495878300533737312836618189082893808790821911907434478335327417333981665122674462266443170894134089261333 (-233301771890519619087/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2983559299865955198794718229918988511271772927245527420814080983786767253092257274363532372971273364250305262235790569740207629066658886205021745245228242946937339851683037275005531737732439017718615949315299761388210158437349951397932689118290189 (-93897433741457621421/25000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 586 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3184140206678453780260931595823189259968249261067902987034550824736913250360616537433012654208818528257517253483506057611141910749469399028286694393485208580036342654120077906915426006388992725136449536502172875749655851898323950434215297421857031 (-458423525461683879/125000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3207875056146152376577423471405124653996586262342605777601457583066211650169360580215813861041035142242398378480051801732870708003835341002018221853540081757802685848183350968406303550606894318083605634186290543545007798562830479008591122102386960 (-231938150277825676887/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2406429158389749982650814739296191928777900492727794905477974394198168742211322061214708184527408151173599605035632594662214417619785839413077860943880904081982406521786243774674599575455014086943891225029078739305110727608126610701879530197573905 (-933879257393114316657/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243096420023221512282317369168551062018480982965504748181184591980183052903306891442400468579759059915830330837508180922334870348076397439075236644999926951023932882898607828229649653326608504551242421587960119944308001838336657955194153287725319 (-233455750363827935889/62500000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 2547640330774915958908798664988676635004590037401263249356473298273710219637352554973149013018779370233524016235425284037417771617174748645533978860752857438382731240022791839408715811264308761857726983083417962916960187520536626514708657412489485 (-467577811950604868223/125000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 586 39 4 :=
  .split 1 true packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3240537908094712338291278986662254065052730013646942254710826928361749931873566349162312004678082137149904256205399572512104309461518141116093816432516910391400841311523549974795450014048448081929902600871998479834426719767753441875081716845535363 (-37323451912348159257/10000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3229403053305881472048917801209324940684495102256991054102121969804807076419038224822470942512949920256494360141428917840248222094661677405071052817829508796286312227167197543662115777694493889025733484212007219213620062223747586601358339837165847 (-929880102637584111/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258220388399591326184074728457675842731394410426588432328025067660391909820642689771562439685163988113266433505813112709862883498379953672691238589576325802397781367793287815882484903244539984936787790487049235184431395153330336717146345604653335 (-469088908935952748931/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2981106408244185074471246621336548139846242764842741288215552545419639702040293466347790090469628052468223051653587092718371032891842341632817221010360814351074353263988113433699536161265368913382761760097056876143518530652857637795271657513713930 (-468698521050667599/125000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 586 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3098675301955771361487700993253575799064241852774726547065683325663812648398712735235044398120955876054722935778132400583398048502500037536078220151503874635596954968758655175383073271714850689923072381354053136711077654874412315472893781810413699 (-37245008067583749039/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2232240617359629148257125076473242567582134445131464158741714977660777378740848839430789403454048247460455011516879853062236652902669172563631919952589848851078511456091641084236137353976906998347978915021217419632437640394180528479318369331753241 (-1877208713551691894751/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2144032554011896039709946008197212596184292314160868496765080048546886735051742888668631637864153483809544018667480687686899476595813120558340697712674609125524749182956709367131415378383323103445276398029893627429608785915737796723797806936269080 (-937994936377611821631/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1209033151460931018374342736803915020181885033912725555667301828307728160995497152218987503906944908740430706574435732744501273261498208023346101266281131334680912058660657615357616716441670609754982335655242446123584592569654925806080241299042586 (-1876220260576039937529/500000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 586 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2795319741703737300064965806253682529395605162106100163366099678182392469541938617168145155650562846170091478019933362531566025577732825610544640880170397655177018824979788754553555920705558217893650850083437359311326467771563067465683939109908763 (-187657976321341758969/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2417106629063575597444549126238719633720051967517951714003058561503352599177014860175089795172197730978979859229962426854252562390713169979237112412291996763712751206050886545777282637233914937391564825987646201189267298691676943186764777852920091 (-1871622639473755254561/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1822119987733950846411697600279910214922989089786686258045435030282398529303267318856503314146819134749120311166796152968742820940467059948343577921683271725113676100151395282217164488560917415275465166404526980763862233122795459726979750445064476 (-1875755942969875838169/500000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 586 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2035030574171471855722278625058374011390537257931998596607451970577755903570741722928736301786429885411834259163237574110351232011628562201629635245878304031970408093333526657688400357946459388581353362517341411888733144032158742109535568423506205 (-937050675438154101549/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1100674088027720709205284627965610559966808022015977917550797408759675557816927760905003989102999880550441103792001390184766293188654262913579076100196305627314803979279218431578537993087639836408907105819683489341926022140749582722157222427111710 (-374201681579549851467/100000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1647898861992675890832109623648614669020741223538816622403843516232834213172830893054920460233944816237181714600193110257532751258289992744060560146672540033757052551758091478506032696026627461161069506408265048385094812635373345447053547399172382 (-75294383346796345857/20000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2213828249943663145726854820737120917789524918417602316824588283019241465817909314809232461718003444006499428730830904620037104140941846599432838117043056694763057032742479047519901289610223580922523508006896799393422883378409126217734244590686494 (-46800790590008438589/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1142770226878952308196810290007962209321689053204689972543647814986805310469991027155001521395348480250701014140713022290099230891891276222240406877483038526791733827472313986618784455643698849737935627188886086525951824557859725020044681626874142 (-1868933115986205279231/500000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 586 39 4 :=
  .split 1 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 586 39 4 :=
  .split 0 false packedTree30 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree29 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 586 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2454721106854901650343322326547418057754290078770353323227146822313315353843270241485414524329327769566548568218197666573372411205152107961519236167939933460427962169751754948664773028054207065652500181169374546724125193622297409725363600446759043 (-47075785517962923/12500000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2551245356312348184394039276231806664936599988647053463896556364816374314050037308744636290109853621267356412335969002391302674667351359912859505978552969444974270919626699511157917925538879061980172449831625169515722383601929859298736997534695707 (-1859141958344331579/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910133115847248761110460743015707057112154584689400437451039748091278031905215090276630271244594988798631373595882754296544369673304905982724557551234823923732381183825456703027935730110524644257945027441938333642827943500984189102225029410386205 (-940893755660132816247/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1655173144800320512077934205584011693312858684062363877442003414293696872841747771086247303041920562969424850586068793378438151914871040996366669418521499920567564012131846906281383132592556067926374279775016175872387755266260711002375820586160404 (-182921398143779183667/50000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 586 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3267065874201845530830768412594029166824568463667187973990401836688199987319658889594350772485935440235354618815022610577229331887827252581009975161296460827682058669216416188525320267757886432169567433086464334172167701778701053190980824140026130 (-4703624067059464071/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1865865183857682678959235053371265376153277687283664184997136178409170777884309117548261046389647341414891981388733462745763299093389912572311153595695878836670659599157827339898893300091030879545329425269281902572247102028047164822464942303289621 (-466467792552638022717/125000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3249271261857382145722354312284243870318398483366261945919473228460384767689932558611055081266145392786308362693509590510592965056838229744002522002310182654002020611605579783867602412873788392918463671419558187214754451015377599791664263077376287 (-935600987619643695891/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3242762550456812729401315338320690844041913563799147490973468954145039058884807091367735394956278474260988918573898058936157647821938777857697260383365432375547813163896092297140892832243252712581690804043272722633730146351871195280810842477011232 (-1867453735041178203/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2048222615600571324293806765794141017152119304756808950191468064474124557500312081767147788529398597051571713157944526766667176444711694192856443068279132119004482720444231172292242299678356046425659391176538067316226817124639941499957106219663648 (-469009664122736200221/125000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2562220204801721113247439262679943242330640426287806008511589511011383031254327382488342974268782182079148273633215911417656716173249525227043123807697703493238667007170401203646958698897514147402476080793314433924030854802310250994586479808491809 (-934602757969512755787/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1693078410533555518619042528611530293066994832025946105050930730514696995604310687909662536307163051667383728089429040735330359008443278335059083977939466736207343094535623563925855727986066857992171891911968230544537435706504244684532630149853473 (-1873138561323959647641/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1873752038397485192664650740997211316483716429598256906049621458444730691854175896516014185151584029423691427307299282505831821161962109908502359751039299024735942803926072462220488238803194334748259238667536581809547507524408078894806586277699875 (-374278784088330627081/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 888177387329803998615155776942198979058636380914995588025099504111475741758610484634418734633194169125628678132644036803803283060476292190071520139533398258577736655971434489409910878573907136057151613477055271081919724728178254704154795569418531 (-116746021523020148967/31250000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2025757371709051557703396109016489935336163870110305642300167061592865175850664664702838646370224922714725075114281373406340006457769390856412435206996197058643373277466610195082594765412890828424501700433354568107175079348184263549972416432161057 (-58746729699026472921/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542215339350658775230263854594712089987416753304006305319111307924778107565988723606064607779398916789280452067270946434426125823564245304755203913770420963379139768162807978085526361404357655625000413862201999298313967193677573011900925591064867 (-1869643011507066641457/500000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 586 39 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2660677631459144413580887004138554107928780185136774919498809855253946909777074227340307418309645858879547123665892532694101345604283002924537582578746830584668980200529491978743180014656223066945210991284579318995710514140923172276674662209720609 (-74819706526917169113/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1728627783417473944840530076594637316151045702733102860762929711861152850916163821713067799124298139736347007512483011653136116844618106004222376317739558207529592569766636636668591807323519983380964963316578503604644591736687146239761540734894369 (-93717855455300868663/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1820597779017263753677186509036334389570217244443772849031455124999671316970683053936165739408626802442542606301919443968505692223193265915516224079093887546440197786672968517898011953376940197398184598345266627229451210461906475537542459917160739 (-470700342381423744573/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 926461297304487002918965077485059123442000389022729981060405572442100806691808697356664913691187769581572237304247553132367131248976388611930093816439961159990289995972513034751458221038170243342602599770327490656471901248277335307627878740697379 (-375448413405080610549/100000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 971456928462903353634390634572976226817486206868215077511306755177161834881377401699058407600915320180176067870567068975309552590628615316434977800569301330102156772790671304635295657763312566256221448587592889400827378667277614212363455070318869 (-1883063101363538543469/500000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree41 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2860349161756427306901802874235366073203933127293310252899853754283014751736402731753578692079862183884868079906922442511837179228428792137355026999546854415778234976460961480338217948706226113574488143313143217443142057273771278044291766220128543 (-232650249030687021/62500000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2934603857917800825878506565253101197357052964924845060055912029289951613206533491599811122977714241557655655626727090085281313725946598859263500166429689132114541773323383920022015232272046143223300068477107256632154175042444624370864391035781249 (-934014694463138399277/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1700411715687703522795705154754310844975788836914672040652198216310193785113298500311996308095820254034498930335648110414748372095825815384211213096359705669988204626161476741990699473053451567761555291994703395123125348742070208866299082123161888 (-469763149216308722991/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1759020567155609000541854527178956780824197637937369793426868581263829037891566627009256442665577390504566641249247352342962629834196725856090478688343343040354496545418140513715477811915425341856503400247256565265850266959421526205243605661942048 (-18454568739991137/5000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 2316484077282250762851425461436657145414264184732713402091563033102871946290491550044807121078000965187539337323659128949356517564171894871127888286121988927475576825927652104289718030540234829747348334976424942615093363640617986948467026756620417 (-1863631312238819199/500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 586 39 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1931238319216842478135702681308018986767826301968653927073838561628584558379544577428809213693042787832966412237833799092778758278317383991239729355404897477592770308783002999033863380262478662067672156320086765625715097915823551093007389890085156 (-234345688972120751451/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2303293312152789002025064990640564141297810118678408879208097502411181135962018480821585952142084004532741781036276972907031814576906753196225676308067052951795573119591628539532289394378971988589656924123279288975982652145340842480475432552976676 (-233651193497719836261/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1291896879381505992984394086879399297074153006071532394301195466670932857826746270377874527354024328355696750767530592891631454054682029690618335597015550451379192065467246591735629238774885453436643556452263070782229429862663064320040160462700835 (-466074639133418653119/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1211615782847897303042472009486253618827970285491848641609607252695908739020849242647054798372424035063406799193953742019014197064230074996971116264797277874472210093156975484969287419506089102276398913826776697682061788948444325541918159519084837 (-187682972632418016531/50000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 1268835447277665216049923760238520183054803556157712087458385261495591417992292426366072145419079496260508780380662058788038820213343056430978808473020907889261008817119467604360904067780165573119210883628390046791915997091596177063230080972308609 (-90471209990591037/25000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 586 39 4 :=
  .split 0 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree50 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree49 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree38 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 3261655119099671578296997354943984887002145173805564697776455108578627915780019766522053409183317124351493146822207366389116966897379448511583423051514372644063626227015210093010278151978284329946536580986518091779659343853186460432657073342443786 (-1879864468072741119471/500000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 586 39 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2781785469643256311268937157302221564582333586441326622701900058008708903523843643317486365272192411331877499641202669211252751449401287666535600879862623502050558058468136343206539332583125423470381853189351562850876904210829495225580065545920784 (-467645737291832358609/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2276212916678050086079135438437100253685990968093671746056233220744268699657724700572054166546639944886607210786602763056545269706146358553307004394640971389536577361346936040112254085089332592807378077611529200095409925230452981850445530142294286 (-941109099619442657271/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2172509169196244655169378943468546827703654412866510096637846724009592092559296005092100996962010997402840029488078245139096460872183157821478688158573765795548704197340302298082092728481208454810860043316843582859721126166494784633553068819857678 (-467226471502862991321/125000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 586 39 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1798363310937757528183169355511532320680722946663485742562697903221275828263222882107449941530081083321067546148458413754708482871023349117325619421753285905747307744255515661627684072103647060138994517969103034321801265644204933963702194693685521 (-1877228419245768540321/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1947207276094060415311212970615965949904623530888451817248260935765050653535610081159503594697040023049656622524352142706195041649237379408867482530669001579025547787598330478989814198310043144068550987079523920049031079070293593484270783058649361 (-1875777613877839254507/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1680069374844320654699024985553286795217305229059059343119374737513883883285775188935667955823261895989412332251691148204698370699567447921579854719542740662907159486853519690369146758324417424018452974276361296868452638440343128332929653631050001 (-1876975998452549767869/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1670627284078843674958014132267635880306623686527000978868694172135255619446260639319565466505107581510544723298274197547752440758382647462649160958188859219221301325801468715771981960870680346883109018004654984672868195038687431468127275291181329 (-464404731088153684407/125000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 586 39 4 :=
  .split 0 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 586 39 4 :=
  .leaf (decodeClippedLeaf 16 2897631046280981831505777827889344177866110638874682791842069490530417308443580145216075977424109647298436800341393018234492411552377293959546309046337995347323941396039080506038242312004722045060821154666361818475976924148470463988142921124290826 (-46752773828642152659/12500000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 586 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2723628402200109283256430992760506320288841306985426456026990480682067593409157772485051256297449271285592882838997043635465146980118953544472475526181545380961086397567820248269215615765757831437552230798183614234281105772679723140274037189619984 (-374205224730987375933/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1951369523634471501368505111065201702968640357732503834601510342470362669821081810411011705803421173515423148904485592788827541631068899750350177847866509951487515597462313110214603009214962681166370384800916802188748655873343459048783224979288335 (-1881728625218083079259/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1722926683171224481508633506150934114170747058312084207374225635319348075590099910231060219273242476693270669208708094063103941278856099144064821103943715209543335689564987466894338433176040431912281574271116908980413674689072457625434990162526481 (-466061096745541881663/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 928676015785733807848569690842292894558758565458205206259205385650560022207769472592399980187595464768872567955469282328202959208946306886719272654839220185367764228780362175187553700260046215011603090032796959525929206552585439895902156159353103 (-921751181418321219093/250000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree63 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3058452692831659805049693638304504182978313061018503469546688256051897148052733461719859655724697379908231759624420097518157830140618125017216842498779666046005092254987146114741736933946662376632681364047163884627052847400761764459844817251721485 (-936581214677125719447/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3255964099015865415649999530780283356246887199449261741413663641397713471608078524664641104455695178168755590736384810191639989327660644313200389892979027340204169974161888174359083393207046246768468122031107533297980868655292777595756942329905426 (-117191018568763944357/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2384639780273638428072872258822465038161745455451281043278030059248865697391672318250398012758960768507616372225038259161959416872553282934385446144340954043026767778684866707538710014984827277784061316421603660988913020246790335623912834414379137 (-466552971217603799187/125000000000000000000:ℚ) true)))

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 586 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2128100766105755125933505390687632763046485590940823398557415142057584557035317944640426939920066132441420573963770869923064515657557433264291407075358925308522421591640692230563165258211870502505084633327751707402964395478601306821453910152323346 (-1881953447554728849579/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1279434672969629584450148772604327756313543543593380641512499885906091132839850660807981340944082793191451451010946886254239629297410894505856191140221699365593203791852084662971397186634093940155168877726757405741110967862245015533302615210021141 (-921404811302669204067/250000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 586 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2181505570918905699867753829538936902760136333021555080968147979852932093770102252301674040050522697662197277114751533056583411829408444472543493675362424623527916409967498364208980057879608109517007739613793377645765470517898002364330808603762977 (-187899220942569866367/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1468541593946749839694116434920155177358022223190137661233198521582179240524798582160703417688636997501630978455541356783195662334842647654718736429333508665276011230369930988952100615852778721356939918432310264648958065248590417884894269760037155 (-937434738921031761603/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1258221921820373715625878986067953287692943771325796789665947205570088661741337259503262726201989561904859476402556581875790159781325578996721789100916191153041636101820869211758143545588192641228276958791431791388943692452146673435839920555667733 (-936999651668537859717/250000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree68 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2876030013525668156606046820326514983488084019486215562275242074300727058083343633255566607862324652088783656009273941620234060146372712417075709908266476574366484535356019166181764947491269813564895652302722382741220394131378789333925073357443359 (-185175909685972235343/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2638415788054759374069492357999545325287118599279781004203035794195488765359251239163962046975226485058717417957894059016860814063661745593915221177926500334230673000289927341553128095303264508521990858106308654129151218035127214961675347818836256 (-938425093217072901357/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1490997148379796733225915823070439304359372619698821238696961918063156171479088597599869648602794277529034478351935259505375425792878353943007878065735437408560678338073236074389382812098369613217683579004933531458428779016241583485275623319830797 (-18239351533617537/5000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 586 39 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2534340793660017284304338154985857267691104686395379772189618454630087507469827236907750308491926004178902178675234529531563029948878572259560467557578994795858833768375670817909599749085311633998955049282503357549409498550219583920882207860429089 (-186963322267127266281/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1800779893137185690147263089927907604504245335510131956886535118901074702177371419517051434240936206805752294250503193106104973466844665205794825079453591558070193803710002980279289601870821067444962755737903274508214100702914372973587869470572835 (-939533818819897779861/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1309643148621330849172858167631125373942057268501713557151253033733775194030630729315718513837243573056725302139898002196822178295915898898597662016574756600020897991645365924252140927478463943004220008988802023594478842465354646359715641063256341 (-470406356306436391653/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330372963615899373097264099621695250837488230483300929752167824476378842336821214612433343390691593917300990305063877018419536499684876934956311931581844466007111750188453181070331144490839273679506039217284410893478722749660600051337629863411981 (-115306963652468128323/31250000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 586 39 4 :=
  .split 1 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 586 39 4 :=
  .split 2 true packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 586 39 4 :=
  .split 0 true packedTree67 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 586 39 4 :=
  .split 1 true packedTree58 packedTree77

private theorem packedTree78OK : packedTree78.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 586 39 4 :=
  .split 2 false packedTree27 packedTree78

private theorem packedTree79OK : packedTree79.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 586 39 4 :=
  .split 0 false packedTree18 packedTree79

private theorem packedTree80OK : packedTree80.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree79OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree80 from rfl]
  exact packedTree80OK

private theorem numeric310Signed330TailsG1S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(6201/2000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (6201/2000:ℚ) (6201/4201:ℚ) supportGrid310SharedP6201D2000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP6201D2000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG1S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(6201/2000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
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
  apply numeric310Signed330TailsG1S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(6201/2000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG1S0Grouped4Support16

#print axioms solution
