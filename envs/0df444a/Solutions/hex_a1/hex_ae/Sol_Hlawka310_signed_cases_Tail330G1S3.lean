-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G1S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:18:54.666362+00:00
-- url     : https://prove2.me/submissions/f185af92-b0cc-48a5-8904-f84cbedb4fea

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

private def gridExponents310SharedP25401D8000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228901884192, 10228901884195), (10459428575513, 10459428575516), (10691566726312, 10691566726315),
  (10925303296879, 10925303296882), (11160625543901, 11160625543904), (11397521009511, 11397521009514), (11635977510893, 11635977510896),
  (11875983130408, 11875983130411), (12117526206209, 12117526206212), (12360595323307, 12360595323310), (12605179305071, 12605179305074),
  (12851267205131, 12851267205134), (13098848299653, 13098848299656), (13347912079979, 13347912079982), (13598448245594, 13598448245597),
  (13850446697415, 13850446697418), (14103897531376, 14103897531379), (14358791032291, 14358791032294), (14615117667989, 14615117667992),
  (14872868083697, 14872868083700), (15132033096654, 15132033096657), (15392603690964, 15392603690967), (15654571012649, 15654571012652),
  (15917926364907, 15917926364910), (16182661203566, 16182661203569), (16448767132714, 16448767132717), (16716235900504, 16716235900507),
  (16985059395121, 16985059395124), (17255229640906, 17255229640909), (17526738794627, 17526738794630), (17799579141893, 17799579141896),
  (18073743093698, 18073743093701), (18349223183096, 18349223183099), (18626012061996, 18626012061999), (18904102498074, 18904102498077),
  (19183487371797, 19183487371800), (19464159673547, 19464159673550), (19746112500855, 19746112500858), (20029339055723, 20029339055726),
  (20313832642041, 20313832642044), (20599586663096, 20599586663099), (20886594619157, 20886594619160), (21174850105153, 21174850105156),
  (21464346808412, 21464346808415), (21755078506488, 21755078506491), (22047039065056, 22047039065059), (22340222435864, 22340222435867),
  (22634622654769, 22634622654772), (22930233839819, 22930233839822), (23227050189403, 23227050189406), (23525065980458, 23525065980461),
  (23824275566729, 23824275566732), (24124673377084, 24124673377087), (24426253913881, 24426253913884), (24729011751380, 24729011751383),
  (25032941534208, 25032941534211), (25338037975864, 25338037975867), (25644295857272, 25644295857275), (25951710025375, 25951710025378),
  (26260275391766, 26260275391769), (26569986931364, 26569986931367), (26880839681123, 26880839681126), (27192828738778, 27192828738781),
  (27505949261632, 27505949261635)
]

private def supportGrid310SharedP25401D8000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25401D8000N64[i.val]!⟩

private theorem supportGridValid310SharedP25401D8000N64 : supportGrid310SharedP25401D8000N64.Valid (25401/17401:ℚ) (25401/17401:ℚ) := by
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

private def supportWords : Array ℕ := #[425999309655009110404610335089089386164451811294702412994316931676777661481960242430942943178870703554493617617068842045131199934074580024020099415961386239150668495384515526001928068092246337445066060951903288608941107241840390380257831065352024627473550213471677833723024904160829216409181761454945455625210163102897063284658455594500074646728178899678406611374978498654842460770932272513842474527486958683184879,
  436675724867900792315845097924748643684929646564031861360158599352400419661299355731852732454966952279418445301045223154495776785706450948382925043860961058259515758684647966595449533835908844394832556549526203484010075624468135439302728973165948223864346218136979895466670703327098031237367451340183720096875465451604365486762489724509573345916381746063213205198590982180579225393268686999450763349679157718351908,
  995063292849586991885605071084070512722429285828860179015166315019366051788916981525097073064460529015876574594701196446187171416123460479978348255163468669227733928999708022762884482653024304067813885577693964812955867820349418634145559394882721580252926178460661023353377642877635158821452781118221773945860017134904683070082450105846774718198402415024969144937889163134636514446633381752711066921433661026998000,
  418433847941874312650867157757106181102850806373933757457754199705815241679081682382153023027503994242520003710027569587689347660424268282676235837658319917182300723900386931974248894552120332699765266678622869549033943705681711920628301794335025552640964594908125738919914582584417753163990561638444350026639171062333428757048373603959065034077655634591345848956892464398307314082351400038473870910352681229469792,
  939554827381211428620087803088994457952168862905711971841394820606799301937216858096536720673125617460174869030486848954427158944560418471924249623752935493929738239084957963556666534293147852964223486376654425562518908714953975505000784722818324870270665541674229237340543367636470972963901095482610811255193054998680669570933037514300950193497041390013922175671370547984067144544155105047053075218550950743371457,
  819930025870049005903556474597164006706671351668342463499548657442646583459712279425859751622133187148807858986430599939735801662465247029100351929441092674093905472205782662456513121857534246362372342258800721035621019620970873863220146707185859754619805008185269222500592337786259309947103963078320079125648262775380094986605851179284737594136100101650884515768585978873987126898702440906909317303353757348134705,
  737955584782993594437981933420786051589129241404421704446630871631883038344508713795803950461168037107317184796326187117296854626944357834715285967343880066363178560661600192257956109104335611161274422044081906712175615353587211305981807151790315780869752044309703016301713332972896033366402256341446768485787638000997325662841343221616017951105262495893241048701123484526853701397414013988993868007506284931660226,
  968437839977879706014866596918317089250140633966729811775468181429474188062606465164627351362603982895535095565326660629285082972654906293630567434875833711198225772550389318860734161583755613326102878026623901831891190809044629840873163745952568290884529919035230171992746406539808517846272548977148288470163762456059282765018721307180804736955724762697672954830201602351111151238759586783099125640045205897920736,
  1018053711692230302017069494930632053440820615698141075028158964068456920838074290627791338202965243695750108872727184034201510040203620105499371628605005921675123226819498362532284954212647367402282293394716151834800702261660155653394309643870215719588190857913356075789885817921580691133136617532173011958325916113553086512783872831786271120082892030749392587674601632719417148564388721569814909917879854820863054,
  575227659485580081879546063551738965380294654004625247655798508473242640224923062922039954824385577941331516936258025783861430413073754836144777844787606047243290859562183270359504349494101566341699052370572813337221684412960183712359343489406659172216234566519020519478454054146372653337239989620529031927987740824191019134561675518910629071716900390019027597093064298594413197858147009341080928975032766774254177,
  702630845933822656226924505764296134904345016798743099217013208580562044127380312353569239546970843730089371269892780733988846568794340543608498264855179595243082495422442384376247174769151583761509179193894455542824792181612952307179735749974369372122976416404988232766404409849008370900902644305469380772468290250642871847948159371365153819223563033517302531928345877537348108525239337179958048473582600508216383,
  1144152670910603686657353391807710995611472985410428310175020898148234080715488241675399865532586213153260927126863743248495180690459126903607116602425118831515425474009488933107475111542472180480739539381660646147828645100415674076571420411653364634423886283346163512181991991539306573995771623526298953622614094801662747123752136702048907078157895049854196458159655863322855316219304385181046919335053105737948463,
  577460774586191961416383413945455704024558844182278518481288355709695831803266666714586065296880036002227377500425984488635306324704434382520703583343174926598681905714879656611719060854654206225402323827312818354355422842308710126335228193193709585744474036966080057552089522942076865543841812395006359884760204557828080978746715851335295063220420711551901208486355857215953953766959728188887008529986045257423234,
  1110286202479880144664994767718704595741385816891347538773375358722810076822879540541385732622617261602969259200541783950702331755504704374714535806453276586756857750363004726021830082448604955933917385224074393638309916133612532587206059959896476939764476381046447543641068420778514476776775970938817510097343259364639112058376243345588621110379582156940137523605944850558980865139322282618263076046654854294299110,
  1172045225295726625913097981627788181588789885798906780527732443227633672139398545393792543825528430355474590647738528647049438403499696708927942402050293257592725885377842841672063168992135027232681875137039539023995731463858465047761908970186280189201496315592205838658325693554626592306629668852857658751754469146899919034532711817017629997203235015646363915599363801577676099601667086746589606506433210123739156,
  1152292641330661401565168066752097130376092838998233524643255971886690748378936555849563054915976365693466648574424731678898136704698076894665506593449412225275260426492510329935070333695496573579660857631620135210547398110846157120917477456642728527155156748186071050148669068444547749471960837960865801109369398185684382341730488852198937099449752631947765384287745207841921791700042886380411501380010800219899146,
  792232148781719426967867763328447256328414166786535565752658879932003362960173556749409975582434570369210899705081978942293642664577708290982689255439106345320128095325156058052106241870975697942334443099059705143422008308071642504411592654640300643732212927204750485011716033340184294389850144425449355833043122582857043122355546555049528713084278800538025967677303491376124514155642460192894786234246474369590287,
  993046310850580183779874159145400007109888506518619874823209699724053346476902909289416025540594325998260084336518622156097243292437963235185146008400429948231307048288007646548065297935509559785999022254717935868407097371145022109852942248500365565221681436320493118049217618141257847788538535509813929368804513044350781709604409511988657522152818675069326422439345466281494312053362782131628860547786963822823211,
  966062896798384410447846913679971612636961551497406344435098442873022942283269787921538270728725157694102735893745590666806462415738851148984891728947114013389541542875686854767290672025146679406722689466307554465780244253961419334175545812148458991518973867355137455030504960669594297036985268677871253492149823976807071537502359275269206474517743763685570154519822014312397771135225940708917997631331158064082185,
  1041298114284153798007611613752863294870194247890262603090193726468112985360948963336167303010377076241258076893255417376031624387383312149495415158964052413125924913250955692594271346967924195773435538985791592997083850146046307258382647039432663967036717458644328094890197619722019655496283605694626783084404420713942982659582870065020756653330302464784332473381543228970373478880007697797022926541927764002542850,
  659240328704617135540911529817159435461224378486341270127316442282964035602169729122521525680482653901573216836713414603497641782837065144955305219218136138872185875697766280613950807223817843778858206756682110554216197688330507705437723145514331723724643221456960783695118759688072579795396406647033990315817814087938535153244180395833257817487630292073970084345367076798418884801078412718525058839319967437237019,
  690023533200076398616896595815255656561357826912372455550967030525674205145908070553806861722986576479907821517780466248263577864620696224041587205056409510189340368259422918465507662004743344078412705466841945038567479912879234649054067044329172022829999836441407819200165775547830951902379308293945759275525750476460569792944870753677358684162386273068051458881311914274448734508520290601253625274201031569880754,
  1006947879969179182392628622445837436950109287732890450365713256558739416762769554447593567071592375403229155073821473165224695387401582656635813187191933281853039235573170809934270584859661353062891317646495221580996761671200423791318953160396587196600253891406542182849665518957863512078261820805102900051012009336600577927592572059827528381558797136907524358154365725833489375214726002873441526952070449650442682,
  784366166381517902112087678502571232361789189183730769728403693645973900835294517994915805486685600193562861380524121406587313528994220786563536371769940717456621700222319093659215442822879250722887585829097006018186931945426075916134112795177512159673121817068496820301223975085087067680347645864234206353437497800990976354803017440696711167442340764949628895763416855787368013397726701240308980456418277109311712,
  1041234513034879425473223372804600140024716092663353679046067000101945833417387561708250933670148356224375969978265014383937262157545399346502644956640583362149434320471928121203861790238014499335866149211242285589041581751937518496965852466301191514823766060313790602703998391156936602505233423468644842854769672395712547078087218806465656730920958645903650594957389234331514508909077745042430608032392580092640864,
  573635351304431779813737183488258617428248046032704164345784530429405702085148326370069384799225250365979944068363786986912326363906877301635813845533393012327252436890917830525711402471428245392008409497745281392731757882733834657546870987069667659711601934174289880600219878860584440435997327842619839477927338936972502628676060103349267586144040881662089525447500359291113347511735212935796343464726456555230031,
  776812481684065946364976233139937427175817812923841889792940637608417574574202598273122017391281907003957038939316345449219077735313581872955360116798411525987880449614435559481986647661229536565575654972761153005370523167488936286340670660513091790507496112957573218378117592492894662394819759449113702980930402799310459925237870244071905810353022090540212940896554316866463934846780289594949149871659535575856741,
  793298115348084385514834353797881921278545980659703610882493399009353921440500658379330252130597015581667287657205419316032838144816907830538066499039243310790811275124451510176857594330648645160672095071523437688561636383361623128063742038061789651685298447970250335546897974891208074055298963909781375671817619466314829364183670932954259944778748485224682731765815355305185264788015745949541185824696550737379123,
  593949167145990217622582788534523226280607692662160628366840358953729686840035833146729244287139090428028861305605602603868782680140978581027281928291918822707482835596237586186940109503329496148158077726873893981292833599453355710637567018529066963595525540118742877727197042681383453170731117797697205960411756946396895999684543072977323281884353516897701253479248221008495609228326981307413209562500461304474149,
  874213563323802330807825130218596890242519814577397697577438672427740484824432919852411513970941729880221826720282445316843035082613925822192257779088510359017249874588576526761641133131169789416958386952849370099165617148534193607599248425587042438182334671233462307605208254455204425010565136710274911755517447770609330157728473962313019685725154207155189191204482062984091769270633177230527201282119835447779185,
  551737071552711915701540636910295622999489309912503589729874124372315669860333413508493373673047614577912504385173372447477412795271817531680100035395388289597918531426661120169377668789372207921194167541511766553620906365073036095950157905770250308826573900856549046297451175466540846598763422117354442798929667795851100313890396504091673385177159203530723576413785652588919953378207013006392396376929350379632533,
  833155941853883649566964542907108211793804511524356576540991483841384172031878512579816281586639174864751233973445508677443652472554015213929650900233345110802436694007270043762294571482429864081753600921203371548556537114092083214004750330570573221917126514076992258589700930844830111001372950505505227791778202212130025105931265727635394452240686741454894933956420986053497350286356061368162404910323639362591611,
  1072907340629265114650048037025915476858751491385663154334078588060774164535045133544873372148103724340945705530866964001654477380176594383438884058530869052515449361431398598355151741176322040339742131307559325434871600373739946804504112438376928378025485546585274854192009352386103176212842882235659644749730448572440175930722033878814403604803407195416559353550463714683480713505068601495073924251914026636580532,
  884596761436752510209084787740553707995986036010315408884766583113476502505246324398763224722605498116823416547275553858130444390571448532807106754979009798272843383670609396019817652829481294573044983518242586837254310506903571488207669081514909233418022910473046802938266608433212611309149284402884006825881364785462126679629126353517601412450043539912038167454722019311636583737650398657143174428094357809329278,
  646100746518271073478088821074291385006537268143675224502217162789925960645452949781915192782860847699628862860483879498068209020069990710096643751203578097537246660634299687134414823653488327959513054024237113147405254438475987696066177422856556303019349489877417803913801148355098197018868680526503886592691897292832869714262060683584920236296784825229031506480848725927120663994918973809324743548995627145881574,
  823716345163417611090351913173519642957715351872087473519560964395373453368035878584008553320239500462339105038948681050034894840483483021105864532684133046421342737197357220716416080644885807029757760985399236657046164250999633802650751500239492979157695099779743831272776199831484273518222270173044726598732959094502346230035427335800576005049430337699111420318776880699825895360885530932245532596630123944280795,
  863839144040617915744714566503199517701567939374306338276745637183894183464488914627575922504987973592604529015687617258213291898518216160489785567139637262564022044136063475918603855775814514974545160338304672208005797039600749662470060719822089290763156443302475127589855844035676085256465103583688565489450399425208262643260579407811651479967974135889432613769348908902039457212001902970823386367717699862893324,
  9010464224816655749476130386490855792370708120767388763752886472956497534669307418591149878956153093986]

private def model : ClippedChartReplay 64 596 39 4 where
  core := ⟨⟨(44714367239/39063100000:ℚ),(461496993039/195315500000:ℚ),(877/1250:ℚ),(615282982513/2500000000000:ℚ),(85582401867/500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25401D8000N64 (by decide) (25401/17401:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4534026561/1250000000000:ℚ),(4529612509/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5012499133/312500000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968968060059/10000000000000:ℚ),(35565966503/1250000000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2433897019983/2500000000000:ℚ),(304511913133/2500000000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344611906197/5000000000000:ℚ),(37298698489/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9493552627139/10000000000000:ℚ),(30205207327/250000000000:ℚ),(8882932219/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344611906197/5000000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2133232887139/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344611906197/5000000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1028511485293/1250000000000:ℚ),(1058260011927/2500000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5012499133/312500000000:ℚ),(2484908647/156250000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2433897019983/2500000000000:ℚ),(304511913133/2500000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895204282119/10000000000000:ℚ),(373692676579/1250000000000:ℚ),(13809472363/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(924539606091/1250000000000:ℚ),(1266203770331/2500000000000:ℚ),(54655407283/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4216976841537/5000000000000:ℚ),(2013589123489/5000000000000:ℚ),(54655407283/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579774451999/5000000000000:ℚ),(2013589123489/5000000000000:ℚ),(93314150513/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461131930051/10000000000000:ℚ),(85582401867/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579774451999/5000000000000:ℚ),(2013589123489/5000000000000:ℚ),(93314150513/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547444689713/625000000000:ℚ),(158549687079/500000000000:ℚ),(321552529497/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895755697027/1250000000000:ℚ),(1323771588459/2500000000000:ℚ),(13809472363/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1572356134559/2000000000000:ℚ),(373692676579/1250000000000:ℚ),(163701632073/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530478017413/2500000000000:ℚ),(1266203770331/2500000000000:ℚ),(93314150513/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126306325117/5000000000000:ℚ),(2104259639909/5000000000000:ℚ),(1564894659/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(826540868303/1000000000000:ℚ),(2013589123489/5000000000000:ℚ),(48395828647/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547444689713/625000000000:ℚ),(158549687079/500000000000:ℚ),(37298698489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1755093200389/2000000000000:ℚ),(12301533019/39062500000:ℚ),(3184837631/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028511485293/1250000000000:ℚ),(1058260011927/2500000000000:ℚ),(37298698489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(89916072791/125000000000:ℚ),(1316961526693/2500000000000:ℚ),(1564894659/156250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(799339713377/1000000000000:ℚ),(2104259639909/5000000000000:ℚ),(8882932219/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8523060547247/10000000000000:ℚ),(12301533019/39062500000:ℚ),(8882932219/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8682711587479/10000000000000:ℚ),(373692676579/1250000000000:ℚ),(4886821419/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(895755697027/1250000000000:ℚ),(1323771588459/2500000000000:ℚ),(3184837631/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3486991533437/5000000000000:ℚ),(1316961526693/2500000000000:ℚ),(4886821419/50000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1806942962171/2500000000000:ℚ),(1266203770331/2500000000000:ℚ),(48395828647/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189770453919/250000000000:ℚ),(2013589123489/5000000000000:ℚ),(530878577723/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1438771341601/2500000000000:ℚ),(571137909881/1250000000000:ℚ),(192429566097/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1572356134559/2000000000000:ℚ),(373692676579/1250000000000:ℚ),(163701632073/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576331355319/2500000000000:ℚ),(1266203770331/2500000000000:ℚ),(163701632073/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704889312469/1000000000000:ℚ),(571137909881/1250000000000:ℚ),(530878577723/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14290280993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14290280993/10000000000000:ℚ),(14290280993/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(14290280993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14290280993/10000000000000:ℚ),(14290280993/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 596 39 4 :=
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
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353421870493915417902835309475265037997592733836687116888769545309865131930696651715596028971564389475777085558740212020882972343783561044700573510619586473025493499821045063323693268381771168792974891328733591054880172594602076856962996168269953 (-377189508754428957577292859/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357757746878895605850905692404406873317920088165309406860722106421274336503968363012538648900006494183284368246046271812051699209108971970511990967307116518955331465243662123389283935775918651139890516185056923049686180316220161919013523544662274 (-377677203480653672088453057/97657750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353421870493915417902835309475265037997592733836687116888769545309865131930696651715596028971564389475777085558740212020882972343783561044700573510619586473743593263599008905626208580723125407784677558650787023136437430587958148105111540623188097 (-377189508922245123908078007/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357757746878895605850905692404406873317920088165309406860722106421274336503968363012538648900006494183284368246046271812051699209108971970511990967307116518955331465243662288726062165591214754819564437302797600848745237326279737833959506077081858 (-377677203518252183969287581/97657750000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344967427272445506741721331403149594521688467644131431091640702399988962494629459601529399245963326933900711758439361782678564515394451973749423727937998222215715555351997394946322996610466648874435097151996648577787591325412660321788955307335937 (-376238561870282395178341671/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344967427272445506741721331403149594521688467644131431091640702399988962494629459601529399245963326933900711758439361782678564515394451973749423727937998222962658427718556207241763290907043459330214439965870556752067117540975719894303977713230081 (-94059640415128046816215059/24414437500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3352866966667829365656292243596351542557804913448322370188273842537578435970740191375403913894791607186948922536334484670438042133250691394071998239801678005463052444516500075673779302621115762862806696894320155577764660048842030056050543018434819 (-377127096899151143934831747/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352957714176751657625322164300224043652588670924433401849367075620307542657408981406921953539452395797249091895496467756027431243533676809731754230828212840864308077843786516174876489890428222511488278369853124282700053828800715597522263373308163 (-377137305174776570457663/97657750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357855474965427472055228053634562889173824968318515786383611054830472931482685006368950525856409211796316921481922534136538175883073781004252475180966345469033764722087261832678537915793594013982606464712219209082404054483707989375196095407022208 (-377688194341174695650158767/97657750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3343570374061032235631888604403499970773447655754345982537215313015524940756396376432136282749637847656637963959352919491234575584532872278648003410928380011466663622363683435392449556515268327746105751128572328249733264168658384073283170284134660 (-75216284315755780884934929/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3331872098099554319271319055789395866689065578039481697372297281154809387614890802882548456683930999549811260539640294196362515812899776053237177749289266227629431873336979165539336537038085713346354126593657059807018046663142997475422731645018372 (-374765607271427081179505499/97657750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352840398797823205042123055919471273417776578430735761592578696138107400163718104551387647402415436897823632569512547169865550699339963364647035522459185216723373600893459232382906943388599112795061496610504323829208485469982566625354021395075202 (-377124115874043562784425041/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348939428026069045703469062640798761001546783880378884448423317321168881440204993630142598337541225139233155073659993366901181368280192667906634559597969292662092876098327776377162989822175056774255119585717966766765969313954065381073283587911810 (-735713543818995733821003/190737792968750000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299899281457071962156704213758778672819672905113523450627304046914959134597019101453230401371714543929935222732124089372203084086496798270133970151241973609297894193792893744026054856295421687908373136923643266159080940941467669750954711927546117 (-371169341300804996966034393/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3305842748399797966896699366112474445008186094183060791510636570764326941634896150767115668243723249407640390823256376469683582501744061620537669664444006219831325344482098059107753636875651514041943487614857884963763455356477686462776376965914754 (-37183786580748720411532083/9765775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3290290255908390225751155474514387361015425398337322083970811480074770975417418200841377318095044781615222743658450200295572516142243775284627204886565204679234775293532501173477881209919535220834925001855593617686580882086699547951567785039933570 (-92522134076435342232450813/24414437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357858444315604640075029634296327325566826029638705473354527823678701703064423940288138761667777337944934195687479895849132690717875968663040212176533965517841723609003273073849237620703377461175673885491245300304793523164045844076884380529516808 (-188844265288922293427963121/48828875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356496528414620526977773355177393017185079729197088550840914597307772975847943201028543675873791213009823836432321287269764868711840533910084478722920916602664844426319135932874147402948936108691307552386619434442664313154386926388766796654895368 (-377535344458813794643642593/97657750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3297433939402102839130296681721511112433687611511328727253643513198685050226899467143311379837091738624664175273367562541618206066796028234782803637569635493568398165861929956992421900113887291678933195241759276546084757649071138967117048930496641 (-370892043693155061392112837/97657750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3322984937207093940584484772440320338702465070234811951390487285008161654222844231036486415549735463236213993438921466075445704370165388037374346023832479415279274489915094481007887321332090523144046378704241189820012759928057220979914089893257483 (-373765995338190192700795563/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2866313492291186882596596107061160945281980929831393914112099228448183362406936410510542569096151878701007120258450685649452678585428377218612824933894618743354657317553988050111072717357546709002114501954725787055452731531434332932763809928241419 (-94147495660966974404698839/24414437500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2584272083892265215320073865813232393689198597198967922043294705546226822963821906589681956600429506764037037716806376289799705567848479841904273134444911422890250206313959221676696382567017739090104015025721084018575520050657878703596670309441666 (-37670932249575759527673207/9765775000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3270956608529568770894357877032811775474476041938800428140245411456098388808399247038208900024908174498301260619031137840324322443698181763143456502973763762139257643189884973644855128629712080465896058945223877311703482429461674146959062849085704 (-183956950692386044044338283/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3199322572274973866343576486249119206367277445953207128700728649023600520525901891767990731525546092129976669493561750494786145551555653122203219413952680312315652709670360363472823110031033324947714205452630415537151877899163109998359548438626568 (-188831232466973227655915097/48828875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3340789421338550537664459818656613933354239386890548750349155536854608011009621673335213892798696475922615099468356839692064995283127411878979024533565239694173103259696196149771618577008429783011643474275623641398513736177875451635726916604883073 (-75374320152396375035586951/19531550000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357999801012195631764758078625913749936650179801310458059516138201233119632629504982231574798256878527445141999506438742173450291840525058174846895403866566412382179879142925940385371014302770599648466834706835708409920553575857552043107209240841 (-377704423569988532294976627/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311914809042738905356704955470722015339049762393006658734342398370138555857640267035402196672701429726465256019019192054181000465489539841920276312983510621399692327739465548512762887642390550681351282968224241924560571722559265700759194179526929 (-186260414754400049668139109/48828875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3356044952765312586841432255652475440845164542441882365767539621856154528986659761521558326629675477966545729333586104411346643909067809774973924070825022450501063764426500937104173210829968587654305434835582889023951957246892744402870033609187602 (-37748455689440240931508473/9765775000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325070879659604885430871724373036582972056604401119598134224859671699500733657973123264252690079993226136358180359051344056911514449422565527295470187431584968402117217730624567190477090874140345358418385928018245312412742726855240567980454371597 (-374000618837041090995249153/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1649977459210538203471231435749465359498887675123384224353937965031111790476721245969029693855913209795571880192327915404696976348277720668733092718369406279274477362831035386800310446594004739267751100067042506323335389354195130883735201262907667 (-4713994612338253546904499/1220721875000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2631188754380635129457086875448421149897924688638188415410441125267578905295464431852410606506765484778268812362788162718311231437180904653440476618828861476911436277356356690980423668000885225993870754594781628534104298892040795779748291104530701 (-374393552362367359575961893/97657750000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314845375339058368635049900307369294083441217737275762836910387937061796558108442137782153138023418666755296604834577499875667245780122820580485870214477674201004574972635851210258031769340267428873708633542299362998824817221504216764831029416212 (-745700917800317028497993697/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2267982008221669804863413891126133897993232114238760851841696895554012392129661939474100642449982768598243085317465593276233631919398285399527882508014135389655808010072330459633949800474802081062642219991217947037842715782658139245757015092875541 (-188870744147197692531343233/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2680322096870104791805416880288125101721699278575294641055457702057493578155435913975228530378240323499108025292991152938222460643410889852002775066071239620113308883593688555585899057956195759282761539565419127855360802889035205007138302354186513 (-18812069583382558796491089/4882887500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268608633947390726284858585841704954781520475583780126327121067085822706757282306386221273777176053536409572687383522752468417463888514614643251550591144206333923272590307192111651953028259416861078221413714026320695200494229217005908294045229321 (-367649803889943695759234301/97657750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306842976611661072500339930366568780857539134323814366963132427841233633436046905166309721136485012621171051722413983058400722281472701613429645506414987548356560256465672300463758775440297797060624930083314767043222638637945151403582566458007820 (-185975182242956861500861323/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2520697879848756444338184688152179719349807640064744271521310541064771499522284752750393895116156028063365793891134560329605382893494405698953822744854099004443069461670249743232263376921333280819169311270001310245571487066253748009587332864499987 (-187407845699411350068089817/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257863753815158041565458675139111391591670762742098022591797773473674839297522818554709961716499135590533678742777941915082419720131134525305735182015981751942830667336007964141371612735052982159329016968641801301259701622877965342774834326667534 (-187366403850810873866447007/48828875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2777375203222259362936352366683924805945469704410744072668266750962544220525253064409706120983000767762570187885106031019584406990898384711332267210653276777155825826075582187265000320395507422362314264866647591772374498350289723979807223539863825 (-18750862065946236452984553/4882887500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3326565061878129391377808963533301827230784886031613347612555899906679380048403766487903986585550262366522782660785696305379448873357272802881048759799500234971927798016880264465864996618305545593349317161146591873776429869660120672196187065852035 (-37416870082798398691838643/9765775000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3317470072520200328448470111012046486313895800456333409476553079410667315500109294091913381718147140932519744266938014192670244575585097010231443313451301219253656194153832582789857385211404944638093796574174796512718193452451399126986555256529175 (-186572842306077057707337351/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3350077548692649884508536162490262805534434346264812475801481943590186514298817251047537362840331449847854922226127785343467842176510213034628918990756873866896467312638280114978047435315258874774727918501093376414137112361887181980685804189270295 (-376813357216325119085213751/97657750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3005465211953053993553568875484799780179941746981436663558398625061270075595023112535068320871559131064091902036198424375682540313793015596848625737059315029219918388951118181640908169688601432260744661044716586314119324311976173437458397759594766 (-376336508881223654560116993/97657750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2714007499250719083316903900601251641913939960392071188815037178335495802235175706721450359206989327409256368733818216515509622422766001678405421710168822848645958590946038806767018038913402619878423514533868853801721157029804946330193391994462488 (-18865166054600738628957669/4882887500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2097157793036113837058097103989266573787045267997816525819138820049801726305343657689008407069765513333961511189761145425965560698547026856503543190982517893230134985819701052526444127381363841944382183008974931539338984771604353531734955651444867 (-93528735449412124154806701/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387872189760151831792407537456051451874923610786356159088626911963817699365126291769350951831249258917620595835268047679400450392296920406657056744414591736064339479995994870532101898367915607603417120250439649914304426030253701436220019137880347 (-46674994436889975963983979/12207218750000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2534562661421498896341165159985352160490875103868320250700929395804910496501380450341328447038302840595650260901212939942446843262199380774067466773189198301138675456249644791745802740177103154320935380583794540523874361208665741045495710994821251 (-94434286406166683560370331/24414437500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2091319790118538928732961844001634203005994130793525525740860446519532002699639701176980645922280431605992256158953177668112833986867288775071703118267605235734244768199797755805383193013377153520158548579193157559682923954800489712804125866778907 (-187532205063982307703081339/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1196263747540377986822051725497190356285365277734266032006678611873312368245011755456294737772437151647280491177731823812815896583397703272866111081502380008463055125310786540910307482276487168505669438015156972706399386511370005004284070682030367 (-374340527576239840621427817/97657750000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3146503120150690474068924597671677041121711590282588236308824817777587093603739684817097257280650672928388719256804218492938919898555601340156502955468000667639597201092562238726062910545099296937160231577224789744288303936636434405062775920034078 (-376859178901828386541216989/97657750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2169910649181137823874459540503605998558312778349177428938475402216967589612915957729539512565350476791608797379162502741829190696435038090498803813194098424238693046457131108040956956798865396987013670519082555891750995730208468039578149174653214 (-752974005944248027475746089/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2173905232624266075019455568205531895524819929550362212653465372279680413145764741465129306519877577676284265360824811618830893491448648517847252512016140213937352496885701110573005850267739005298676846294553582000758485234207267115729079582535966 (-754134374591707440407860203/195315500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2165182375774941502246217849323069802835068647265278778326862892778904724774822937577944569149197199721536010000757654837625032181844290810341642675284451137776387317690406656172937896184512314980528784086295608015620842504979883935471287523832096 (-377702954794986255513635469/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1022825853025652619271461195373112501303057116262473617566243977292553469176530374592657468840611682211761061708943679666421666084506847995128338010173848929217870547860877163845521267702441589952035387506566958542594788234111517394580142538703136 (-188114812373745335507346411/48828875000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2455096573370721416626939072203577758982700078945294689682001717438531251432788200925318139007055849543438755713601438501700035094478458506123107542238794621016668499529900244289916342122212649903199208954481050498327753897530794667118225357857046 (-188488672864099943938196997/48828875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2636584688778855065100483307078302779879561292487921537360670429771814835886924855896610185445267532342654251694435386439966014653830063236311827966407158989330108940869418531731771584868937602267745717946716413584117018598148576208046026165903646 (-372259807808378419575214179/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2254408639717189175367144695567141606550565196332469134389150375429948996675742781089030907347886334834722187781999469310761522906082383296303272555817302211272203375534107870923160516601284401191714610537182688119593881902881433326134991093231745 (-188281291158572772213439293/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503220426290138126301746120906107186001143775025629243173336280926988753609153764035411307539897390405338795816336276523781071451595028699883396631072527632718608888110715757109938161155843414244821599584471427323081257486792621907000638946730268 (-182463226317688093329455013/48828875000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356381114461682705701568509277635906142244325903450139630604072160316786829515215111395623198501968361929263135863962231405141681351478158804214443062853449983850388001819504521567082658508435362399262997930140149857676058402526354460719882961186 (-37752236221427596057362183/9765775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2108764930784698347695987685753500618701768578790790117031723991223238159925689355685045682566803838704937864640765596215169582006084423687975711396143511860449809009179009028313432391523798767535425363418741254932724885923065079652647182842532131 (-74913227330365888960529091/19531550000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3340902230598349971802392632706967894705357028357842825457744113728153605710941065151962117195860602781159604173190788029118177735655810986581019712610552631159764408151545325187148274415561353951243365294555068075433772720188724054823999898329364 (-375781318485521529710535771/97657750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332899102556874286769329361969279822451423257243850548773513088686242299795031399349103701264724999566710944874127038830755810912675091456228989465199511925207859069263088608061257483464299613879804947765646837275121856727227996985877919232860437 (-46860140973642595372661847/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2195989748519827140426038309760288881186071185248486132973558334593164195674652143194224718181113666495132870771580571477417982656969388715146762912117978928028139258389553676145959159266390065044964763306958073719726323446387487120204910201676053 (-376436681859749312089266771/97657750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2533482312848715424940900862040445897915089297397498067469107622253302048969014798185536724488071818006776968496033980373015817174381267446868349549027124142721003957091718330177946576679956300778815734195240236509966173471987506550082948927586596 (-375005206594617788070458847/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1675498711419895271359733414751069610311639034497676885229138896843877221248418030762439594577751517446478773272653544194957076349928305748794915630559075086939843642682298613982501159832129974218030786909105681212043276323186718862077163252973860 (-187694449966512439637782467/48828875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1866089604218439425317090717261628937155289654070165770984855531899937972868661924482088000884468267745450923670647547148535478156275076055276885521431489054589885980292622272951532305363260138178999365526646065750974963450885718235891299515052325 (-187976220139099836819184059/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 978833888274041875614642670528331702002023117849616104407436771685750292722041868084125899987625645024045778207575389493176596237354075822704380464704080603518382065579463697920950788334287406205512027205946204922766975484098654228632225757970725 (-373851242064290009646300729/97657750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2141570259447898199002765801604632951539195904177173963132295980403055071705420040103596471296309668428669613664025571812248943311082058908606088241887298376202048805760382217338277769787670828207068859755767409349135133993555707150874641217306916 (-94350263558177802529316799/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464479262435106486070915170729323239419779911189506019816426996677732885160247156503900077361384296271293495082226170242337673015565268753663186982683743113523658586926512658080729292015343025370058176451511056091374006999957696812306854077870373 (-375114087013881256270187229/97657750000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2383857069985715877057725559876627263878665044984424505654860006974846994880667657710353291939904141711359117432340694843344813185929502515070674450405288058431392432045620444790213120937108941198304881452626624108346944986201312829038867023077668 (-375359890489462594242959169/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598259714142768648710565796900738598448314185054789578572898960842319217287600326263065380915916285715272565947670274695889707553961436792551495488692550566825672422766014453850294722875413360041754308525361291452035971884415112505581960204874020 (-751078515372389000759514393/195315500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1530907558984406837379480550090301455608777175501490327235841958281310579725014632086932872666638320555476118615883121477668187513917469402428070831264932389216741113365937018345911300614597552444392821671919950931842331434279191756590868395553061 (-377666632797383667172882311/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1142548515399059109533308886352244245164066777215208967219627591666485449440561830868043597856820673557525822321021264047144824254188108706070634576126769472923175677702220617689990652983101719320643466782483310013329331584218858492995213238051109 (-375960297061716473927998653/97657750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 908409237090279329563059750994937341091110631275819187606039992334166069468773776534010688934799020054262639024121031478528386388606164421233614924583069102757782848108278817221233376009783791175247130327084682023934291155641965550431449400340771 (-188821132846318798314253851/48828875000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2829125923705153300815941450231315856580400621553712133641562638962463553916107440012858254178358470951824290004865697997818678563645981634584015925613179148716577686978081195014938394432520049168846417363321999494728025892598131351187273055789332 (-23340804113396457632607879/6103609375000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2911865746373160487904574892194248688645200294570362393906315699767230701991633420695320059779909164724335638715877966491817797205341385901765455659369292096806597238473561282769882920320114832570712558814728569654400845316685686176662541519093889 (-374563937729297035624357443/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1650604591177336636534084075661515964361697158169573415965109803599030864357571804320006544921144441354482061092344749066408491984609906506394131057318335209662191739634707077163516661181990229119497326299335350411198405302425609103687530440671509 (-47020662220224578820429363/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1685779513375758719923472694492538740823902840131397966865934427814783574389400272236752127568837204692101858613505543413905868615035038227860054952040966856979217337492846546259032892150578176167528443653362047116563696007951214125547152462373141 (-36766184276444705744860149/9765775000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2240872726700031415047520746311650722075957154941224418340863705102665105404265124645580971693855492652845970184487480390708913303571110877676403666063645741159265851672612944733052306038810038038085928219287110524888416795510664769598233852231809 (-372469137483364347554154417/97657750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2028968255080866151951673118756776587519312855714821465225277913030312653541491281402555482327913148142187021385649109981246836468785709726799734592558390602103488651150035879534668890638866744570115064556326747790416920538499448720011287118991489 (-150790945652483223170619387/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1334920080614359091504233877467953137548745393005850470026984502511028329395985202707463292600350297168353301919476881020623232382887723093087021141209412223116741513723789781361756370776274537247404210261679779762528481311812183823166059067060501 (-373676159128513276184654733/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1179336576151610424754737883515817361226784586703474296558721672653183670632560001858232764059120468151021831693505227700377166754064169773353420366043137602486677846676350855113946456786708200163980535391421499622650458413252027427407232573956373 (-179739492637940688872081481/48828875000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3351217049846593707189254160665779925270062473809514425920665906874202641808028189298966890723674502155067144225091871795063934220169158982382301387257303837439292027277966382094112633337842191502635607869619825832245189768805495335287536951947534 (-75388303604295333547175103/19531550000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2470254090194706638785966763534947675390308354206087138196309301700175204232895733636481413539830522332914218915113080582926377809963663112486448357346954218426630398213512766984290197251533967620141013497678473671137381151896087209497517428379928 (-47124768221250921417948951/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1769412120663693615672751132306914997362877638954168095118409393439021601323940130802508352762347864933258086319684904612679366738943579765961954376832102470793043869090537471591615315092952422450074142487395494844804770607012417332251345263681823 (-188458185929269868629571439/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2078174841541371700850744615473587073356015146680682532943860543417424789034567743721101428722834918949520385482049675137498726412486250823772702648495494073305005596694533014169900507941021529411564260486558075730822240217005360797624243908616474 (-37633912452072148394053713/9765775000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2469177830990149617210169194463804469363861079778669800575399989836188391268647006504010666557094025485046878594126290340721606579265265516777323041274837177219060562204096707985286710894010909344562795833744593256598060463505677174783060465803392 (-7538763183189654004221357/1953155000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2005415577851227957476050820403092840747860323575555804163936542672642820650242168238270135264794130637043548137362495423248287190521060882551012599446063697952679229063057304574133134804164518539900125670249932167374072579747118725961059372122242 (-373789986348937280010899787/97657750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2520810610967762660748389699374141316509751096068452493926713405566634931421654523182922362119031144591875926680821944970432048717693771257157748128428236131730003462800037979137303106342799482946706393899398086800812034134438310899256717093146910 (-754556967149754716767107597/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1934054044592714210856977786200454336831572601974115856537260305856359895369177042136646968456051064239098524705095854493912684470027192071035327806567977187443334011198870433719944813981154030849374193732125947917701821616191840428883454435561760 (-376646128221862390266254259/97657750000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2882777080395281568463127796567266672178900428343647203202475191690461914571395081329020858713623528820587651315447288269662968647666088566176326456302027341149410397339735497911770538617477278411999125668245432975608913807855505591610860032221454 (-374894937377109869638726761/97657750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2789688916078346216791885845308535388946499982529080385112495220508520492240051772091477212445998757087516831656095831377198209697659611717980915391514204376447528687646352503753921133942005896962093961301184585978679145960262249112349282276552833 (-185777125013690796422877771/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2076494293528834556966031255270733173428515435781766455437579617691154918395318374548263182703676711870000124641088655222319759963837904795522893551244881995431769420369827513339812794023985991837030364929360045429225690956601779873419271685697819 (-37604256221718549577769187/9765775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1399122224079538353681500950597765031584914632253224794848766561025606194536221257188941174523955407373494829554147675611576599190373890393480552071721516925207897611785211864290258032562397617674430353980116838814493817534118823169126130921562390 (-18357106683612882113790843/4882887500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2711952031707920974696203867186002807354205320667391727355476299737251830765510663022153923896405722133643298014088105965639663034139447488316839566190648243701683860083577625486464519471535383779145115212282769579794670362908597380437619261235486 (-46708518446096499034447257/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2059611506111135888047723824591858757857971727229482282886039707911331591914423248732062908499660515490969464783757665988803417108351617168908148902710491654657615853807631950860355966938754278336072953203781114536569518861947915496489602796933408 (-94151619937528610123616357/24414437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1149754060354795756892968860483633061469052422399444258585806501689994244527682966641686764390282172000421771425624112465926532684325482342639390034112037900351023763062681571366858002805266925521801726625077719455289960218095544378395631735857436 (-91963178725457182937134689/24414437500000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3043830388353638699176988386514676214249805771677244173473492637666567741104998874874526457765651432177407120814328370396257714654881534280613619750214616495067658799083256876452526490578851457706736236695276915996364786750902832357215950164844817 (-375924374112893145759371139/97657750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3220807670138722627272553377802381972354026622811317772681508629382146768930653323173963636767313584541076133664254652365161817952048709025696954522031990954497477863199662915596277064360864292756115738397161883299246646685299977354942892096143650 (-75328757339998721400801531/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2665298930118169200764415724069230611190708386825331413485175449754435399338269185198209106303317750216313741245329319119149732844895785887320318021193132419277207577134168541947514909814749357439220505572524570328725868584819186100012039045734691 (-93519016727284439808311973/24414437500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2192460415364980271945925589137177583203126061126734957393528928600079561132884805143459132985868900540104115873717990469460645399744155972798771998640428500086223664714475298432756957719817977679502608660647299057507717499817270310874755120996482 (-377594777981685995312024847/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510493641173595759343310029334929290151932268944805798725365689378616172675537017257881036090217469305289662558494116126617957358617568370159522961624585848635735348944478395170673537838908792425662297649596347117772916248990889238536994340364418 (-73828262579720463770961843/19531550000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2320851678829650308235526429025244756955430106980018104379558811140314627244234293880448860332566954667751341864342697717508301268490499384136529776822246361797087473155045624900986172678033295420442116519284208851196851538400220356288400315797796 (-150819799365343117337998023/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574469332617371299550091050677370127561566926257609287566426616969318660028625209847022428178692281145638566963912739080156511103080081258453337382183827263223409648481207642146971542334724232894387346282149582175797876117169379086138830019674405 (-75295843961711386422819981/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1340697810932723696986364950251626130917575963100192279417730883968332130699771501852781878481661514192662280162555522053099615904484615518422020639218398337856288268121323369697065804761322714848547128942678839666849674897489240065550385591861539 (-46961007442773579211603983/12207218750000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2485114515719389822118816995128020448672552496124854919863165559357313072080006791196362234287994556930381097129190656612119426007085728950691430926996467514823792963179412231541392990209355989573803530375719709025012891270729886485156638013698177 (-185428060788717319148943657/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2402925611696967966899031524308292624733542556220864503522024481946153659446966323502612115926587730535046895713911350139073231657099940209232222905722806361693848486404981706131520322541355377331948206631906223574406802968359531283966570030805269 (-301164300273851925473853/78126200000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1381000305995372901636203919105422660392368358659239492397530653806162482829774939532344098022543166915979431814910320476375935850152202261500191877094707568838307566313272709975303240671056033365655607441001918396275067681686827162457000939151633 (-45375032044499246269507281/12207218750000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2588212072967224211072942468903164155368364366195087083863813846503745980341087053703767323439438309212981266260927063901058349950768360324337169038471411639545701473558463063950352505257770176793089921652834291825646177649910451850212199229358372 (-12074727266689147474792401/3150250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1970871303955340649436806633222234017375495094384238488040336093650323530031894682964782844759981638712326652910116177791533076447160463395151385669381750946599884396483111020638105255764131503526126825934052988838344191072739352937370447542436133 (-376843201716570137407062387/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1307596849598378069131122552717064416228417403179983108344004201773148826507335423236546618996114553689925527973070117636439561653545586771319973996096542369540047945130291702129689679173908178209821570482357024743338448850934803085471733145780515 (-375735313116367195092583587/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1366469191824107934255122455783748571501562524475037281583351474088784605401105262296775213450878332777309244587844216858608055611827309442072097013731585384124161404299614317557461526869809345367613423654434245730039515121110500189176649227231505 (-1430494040229154720873137/381475585937500000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (12601/4000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤596) (j : Fin n) :
    Fin 596 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem supportThrough596 : ∀ j : Fin 20,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25401D8000N64 (25401/17401:ℚ) := by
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
  by_cases h596 : j.val<596
  · let offset : Fin 20 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough596 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 596 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353421870493915417902835309475265037997592733836687116888769545309865131930696651715596028971564389475777085558740212020882972343783561044700573510619586473025493499821045063323693268381771168792974891328733591054880172594602076856962996168269953 (-377189508754428957577292859/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357757746878895605850905692404406873317920088165309406860722106421274336503968363012538648900006494183284368246046271812051699209108971970511990967307116518955331465243662123389283935775918651139890516185056923049686180316220161919013523544662274 (-377677203480653672088453057/97657750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353421870493915417902835309475265037997592733836687116888769545309865131930696651715596028971564389475777085558740212020882972343783561044700573510619586473743593263599008905626208580723125407784677558650787023136437430587958148105111540623188097 (-377189508922245123908078007/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357757746878895605850905692404406873317920088165309406860722106421274336503968363012538648900006494183284368246046271812051699209108971970511990967307116518955331465243662288726062165591214754819564437302797600848745237326279737833959506077081858 (-377677203518252183969287581/97657750000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 596 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3344967427272445506741721331403149594521688467644131431091640702399988962494629459601529399245963326933900711758439361782678564515394451973749423727937998222215715555351997394946322996610466648874435097151996648577787591325412660321788955307335937 (-376238561870282395178341671/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344967427272445506741721331403149594521688467644131431091640702399988962494629459601529399245963326933900711758439361782678564515394451973749423727937998222962658427718556207241763290907043459330214439965870556752067117540975719894303977713230081 (-94059640415128046816215059/24414437500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 596 39 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 596 39 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3352866966667829365656292243596351542557804913448322370188273842537578435970740191375403913894791607186948922536334484670438042133250691394071998239801678005463052444516500075673779302621115762862806696894320155577764660048842030056050543018434819 (-377127096899151143934831747/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352957714176751657625322164300224043652588670924433401849367075620307542657408981406921953539452395797249091895496467756027431243533676809731754230828212840864308077843786516174876489890428222511488278369853124282700053828800715597522263373308163 (-377137305174776570457663/97657750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357855474965427472055228053634562889173824968318515786383611054830472931482685006368950525856409211796316921481922534136538175883073781004252475180966345469033764722087261832678537915793594013982606464712219209082404054483707989375196095407022208 (-377688194341174695650158767/97657750000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 596 39 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3343570374061032235631888604403499970773447655754345982537215313015524940756396376432136282749637847656637963959352919491234575584532872278648003410928380011466663622363683435392449556515268327746105751128572328249733264168658384073283170284134660 (-75216284315755780884934929/19531550000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3331872098099554319271319055789395866689065578039481697372297281154809387614890802882548456683930999549811260539640294196362515812899776053237177749289266227629431873336979165539336537038085713346354126593657059807018046663142997475422731645018372 (-374765607271427081179505499/97657750000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 596 39 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352840398797823205042123055919471273417776578430735761592578696138107400163718104551387647402415436897823632569512547169865550699339963364647035522459185216723373600893459232382906943388599112795061496610504323829208485469982566625354021395075202 (-377124115874043562784425041/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348939428026069045703469062640798761001546783880378884448423317321168881440204993630142598337541225139233155073659993366901181368280192667906634559597969292662092876098327776377162989822175056774255119585717966766765969313954065381073283587911810 (-735713543818995733821003/190737792968750000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299899281457071962156704213758778672819672905113523450627304046914959134597019101453230401371714543929935222732124089372203084086496798270133970151241973609297894193792893744026054856295421687908373136923643266159080940941467669750954711927546117 (-371169341300804996966034393/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3305842748399797966896699366112474445008186094183060791510636570764326941634896150767115668243723249407640390823256376469683582501744061620537669664444006219831325344482098059107753636875651514041943487614857884963763455356477686462776376965914754 (-37183786580748720411532083/9765775000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3290290255908390225751155474514387361015425398337322083970811480074770975417418200841377318095044781615222743658450200295572516142243775284627204886565204679234775293532501173477881209919535220834925001855593617686580882086699547951567785039933570 (-92522134076435342232450813/24414437500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3357858444315604640075029634296327325566826029638705473354527823678701703064423940288138761667777337944934195687479895849132690717875968663040212176533965517841723609003273073849237620703377461175673885491245300304793523164045844076884380529516808 (-188844265288922293427963121/48828875000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3356496528414620526977773355177393017185079729197088550840914597307772975847943201028543675873791213009823836432321287269764868711840533910084478722920916602664844426319135932874147402948936108691307552386619434442664313154386926388766796654895368 (-377535344458813794643642593/97657750000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 596 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3297433939402102839130296681721511112433687611511328727253643513198685050226899467143311379837091738624664175273367562541618206066796028234782803637569635493568398165861929956992421900113887291678933195241759276546084757649071138967117048930496641 (-370892043693155061392112837/97657750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3322984937207093940584484772440320338702465070234811951390487285008161654222844231036486415549735463236213993438921466075445704370165388037374346023832479415279274489915094481007887321332090523144046378704241189820012759928057220979914089893257483 (-373765995338190192700795563/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2866313492291186882596596107061160945281980929831393914112099228448183362406936410510542569096151878701007120258450685649452678585428377218612824933894618743354657317553988050111072717357546709002114501954725787055452731531434332932763809928241419 (-94147495660966974404698839/24414437500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2584272083892265215320073865813232393689198597198967922043294705546226822963821906589681956600429506764037037716806376289799705567848479841904273134444911422890250206313959221676696382567017739090104015025721084018575520050657878703596670309441666 (-37670932249575759527673207/9765775000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 596 39 4 :=
  .split 2 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 596 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3270956608529568770894357877032811775474476041938800428140245411456098388808399247038208900024908174498301260619031137840324322443698181763143456502973763762139257643189884973644855128629712080465896058945223877311703482429461674146959062849085704 (-183956950692386044044338283/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3199322572274973866343576486249119206367277445953207128700728649023600520525901891767990731525546092129976669493561750494786145551555653122203219413952680312315652709670360363472823110031033324947714205452630415537151877899163109998359548438626568 (-188831232466973227655915097/48828875000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 596 39 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3340789421338550537664459818656613933354239386890548750349155536854608011009621673335213892798696475922615099468356839692064995283127411878979024533565239694173103259696196149771618577008429783011643474275623641398513736177875451635726916604883073 (-75374320152396375035586951/19531550000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 596 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357999801012195631764758078625913749936650179801310458059516138201233119632629504982231574798256878527445141999506438742173450291840525058174846895403866566412382179879142925940385371014302770599648466834706835708409920553575857552043107209240841 (-377704423569988532294976627/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311914809042738905356704955470722015339049762393006658734342398370138555857640267035402196672701429726465256019019192054181000465489539841920276312983510621399692327739465548512762887642390550681351282968224241924560571722559265700759194179526929 (-186260414754400049668139109/48828875000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3356044952765312586841432255652475440845164542441882365767539621856154528986659761521558326629675477966545729333586104411346643909067809774973924070825022450501063764426500937104173210829968587654305434835582889023951957246892744402870033609187602 (-37748455689440240931508473/9765775000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325070879659604885430871724373036582972056604401119598134224859671699500733657973123264252690079993226136358180359051344056911514449422565527295470187431584968402117217730624567190477090874140345358418385928018245312412742726855240567980454371597 (-374000618837041090995249153/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1649977459210538203471231435749465359498887675123384224353937965031111790476721245969029693855913209795571880192327915404696976348277720668733092718369406279274477362831035386800310446594004739267751100067042506323335389354195130883735201262907667 (-4713994612338253546904499/1220721875000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2631188754380635129457086875448421149897924688638188415410441125267578905295464431852410606506765484778268812362788162718311231437180904653440476618828861476911436277356356690980423668000885225993870754594781628534104298892040795779748291104530701 (-374393552362367359575961893/97657750000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314845375339058368635049900307369294083441217737275762836910387937061796558108442137782153138023418666755296604834577499875667245780122820580485870214477674201004574972635851210258031769340267428873708633542299362998824817221504216764831029416212 (-745700917800317028497993697/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2267982008221669804863413891126133897993232114238760851841696895554012392129661939474100642449982768598243085317465593276233631919398285399527882508014135389655808010072330459633949800474802081062642219991217947037842715782658139245757015092875541 (-188870744147197692531343233/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2680322096870104791805416880288125101721699278575294641055457702057493578155435913975228530378240323499108025292991152938222460643410889852002775066071239620113308883593688555585899057956195759282761539565419127855360802889035205007138302354186513 (-18812069583382558796491089/4882887500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 596 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3268608633947390726284858585841704954781520475583780126327121067085822706757282306386221273777176053536409572687383522752468417463888514614643251550591144206333923272590307192111651953028259416861078221413714026320695200494229217005908294045229321 (-367649803889943695759234301/97657750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306842976611661072500339930366568780857539134323814366963132427841233633436046905166309721136485012621171051722413983058400722281472701613429645506414987548356560256465672300463758775440297797060624930083314767043222638637945151403582566458007820 (-185975182242956861500861323/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2520697879848756444338184688152179719349807640064744271521310541064771499522284752750393895116156028063365793891134560329605382893494405698953822744854099004443069461670249743232263376921333280819169311270001310245571487066253748009587332864499987 (-187407845699411350068089817/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257863753815158041565458675139111391591670762742098022591797773473674839297522818554709961716499135590533678742777941915082419720131134525305735182015981751942830667336007964141371612735052982159329016968641801301259701622877965342774834326667534 (-187366403850810873866447007/48828875000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 2777375203222259362936352366683924805945469704410744072668266750962544220525253064409706120983000767762570187885106031019584406990898384711332267210653276777155825826075582187265000320395507422362314264866647591772374498350289723979807223539863825 (-18750862065946236452984553/4882887500000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 596 39 4 :=
  .split 1 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3326565061878129391377808963533301827230784886031613347612555899906679380048403766487903986585550262366522782660785696305379448873357272802881048759799500234971927798016880264465864996618305545593349317161146591873776429869660120672196187065852035 (-37416870082798398691838643/9765775000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3317470072520200328448470111012046486313895800456333409476553079410667315500109294091913381718147140932519744266938014192670244575585097010231443313451301219253656194153832582789857385211404944638093796574174796512718193452451399126986555256529175 (-186572842306077057707337351/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3350077548692649884508536162490262805534434346264812475801481943590186514298817251047537362840331449847854922226127785343467842176510213034628918990756873866896467312638280114978047435315258874774727918501093376414137112361887181980685804189270295 (-376813357216325119085213751/97657750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3005465211953053993553568875484799780179941746981436663558398625061270075595023112535068320871559131064091902036198424375682540313793015596848625737059315029219918388951118181640908169688601432260744661044716586314119324311976173437458397759594766 (-376336508881223654560116993/97657750000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2714007499250719083316903900601251641913939960392071188815037178335495802235175706721450359206989327409256368733818216515509622422766001678405421710168822848645958590946038806767018038913402619878423514533868853801721157029804946330193391994462488 (-18865166054600738628957669/4882887500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2097157793036113837058097103989266573787045267997816525819138820049801726305343657689008407069765513333961511189761145425965560698547026856503543190982517893230134985819701052526444127381363841944382183008974931539338984771604353531734955651444867 (-93528735449412124154806701/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387872189760151831792407537456051451874923610786356159088626911963817699365126291769350951831249258917620595835268047679400450392296920406657056744414591736064339479995994870532101898367915607603417120250439649914304426030253701436220019137880347 (-46674994436889975963983979/12207218750000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2534562661421498896341165159985352160490875103868320250700929395804910496501380450341328447038302840595650260901212939942446843262199380774067466773189198301138675456249644791745802740177103154320935380583794540523874361208665741045495710994821251 (-94434286406166683560370331/24414437500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2091319790118538928732961844001634203005994130793525525740860446519532002699639701176980645922280431605992256158953177668112833986867288775071703118267605235734244768199797755805383193013377153520158548579193157559682923954800489712804125866778907 (-187532205063982307703081339/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1196263747540377986822051725497190356285365277734266032006678611873312368245011755456294737772437151647280491177731823812815896583397703272866111081502380008463055125310786540910307482276487168505669438015156972706399386511370005004284070682030367 (-374340527576239840621427817/97657750000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 596 39 4 :=
  .split 1 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 596 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3146503120150690474068924597671677041121711590282588236308824817777587093603739684817097257280650672928388719256804218492938919898555601340156502955468000667639597201092562238726062910545099296937160231577224789744288303936636434405062775920034078 (-376859178901828386541216989/97657750000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2169910649181137823874459540503605998558312778349177428938475402216967589612915957729539512565350476791608797379162502741829190696435038090498803813194098424238693046457131108040956956798865396987013670519082555891750995730208468039578149174653214 (-752974005944248027475746089/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2173905232624266075019455568205531895524819929550362212653465372279680413145764741465129306519877577676284265360824811618830893491448648517847252512016140213937352496885701110573005850267739005298676846294553582000758485234207267115729079582535966 (-754134374591707440407860203/195315500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 596 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2165182375774941502246217849323069802835068647265278778326862892778904724774822937577944569149197199721536010000757654837625032181844290810341642675284451137776387317690406656172937896184512314980528784086295608015620842504979883935471287523832096 (-377702954794986255513635469/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1022825853025652619271461195373112501303057116262473617566243977292553469176530374592657468840611682211761061708943679666421666084506847995128338010173848929217870547860877163845521267702441589952035387506566958542594788234111517394580142538703136 (-188114812373745335507346411/48828875000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 596 39 4 :=
  .split 0 false packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 596 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2455096573370721416626939072203577758982700078945294689682001717438531251432788200925318139007055849543438755713601438501700035094478458506123107542238794621016668499529900244289916342122212649903199208954481050498327753897530794667118225357857046 (-188488672864099943938196997/48828875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2636584688778855065100483307078302779879561292487921537360670429771814835886924855896610185445267532342654251694435386439966014653830063236311827966407158989330108940869418531731771584868937602267745717946716413584117018598148576208046026165903646 (-372259807808378419575214179/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2254408639717189175367144695567141606550565196332469134389150375429948996675742781089030907347886334834722187781999469310761522906082383296303272555817302211272203375534107870923160516601284401191714610537182688119593881902881433326134991093231745 (-188281291158572772213439293/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503220426290138126301746120906107186001143775025629243173336280926988753609153764035411307539897390405338795816336276523781071451595028699883396631072527632718608888110715757109938161155843414244821599584471427323081257486792621907000638946730268 (-182463226317688093329455013/48828875000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree32 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 596 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356381114461682705701568509277635906142244325903450139630604072160316786829515215111395623198501968361929263135863962231405141681351478158804214443062853449983850388001819504521567082658508435362399262997930140149857676058402526354460719882961186 (-37752236221427596057362183/9765775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2108764930784698347695987685753500618701768578790790117031723991223238159925689355685045682566803838704937864640765596215169582006084423687975711396143511860449809009179009028313432391523798767535425363418741254932724885923065079652647182842532131 (-74913227330365888960529091/19531550000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3340902230598349971802392632706967894705357028357842825457744113728153605710941065151962117195860602781159604173190788029118177735655810986581019712610552631159764408151545325187148274415561353951243365294555068075433772720188724054823999898329364 (-375781318485521529710535771/97657750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332899102556874286769329361969279822451423257243850548773513088686242299795031399349103701264724999566710944874127038830755810912675091456228989465199511925207859069263088608061257483464299613879804947765646837275121856727227996985877919232860437 (-46860140973642595372661847/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2195989748519827140426038309760288881186071185248486132973558334593164195674652143194224718181113666495132870771580571477417982656969388715146762912117978928028139258389553676145959159266390065044964763306958073719726323446387487120204910201676053 (-376436681859749312089266771/97657750000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2533482312848715424940900862040445897915089297397498067469107622253302048969014798185536724488071818006776968496033980373015817174381267446868349549027124142721003957091718330177946576679956300778815734195240236509966173471987506550082948927586596 (-375005206594617788070458847/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1675498711419895271359733414751069610311639034497676885229138896843877221248418030762439594577751517446478773272653544194957076349928305748794915630559075086939843642682298613982501159832129974218030786909105681212043276323186718862077163252973860 (-187694449966512439637782467/48828875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1866089604218439425317090717261628937155289654070165770984855531899937972868661924482088000884468267745450923670647547148535478156275076055276885521431489054589885980292622272951532305363260138178999365526646065750974963450885718235891299515052325 (-187976220139099836819184059/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 978833888274041875614642670528331702002023117849616104407436771685750292722041868084125899987625645024045778207575389493176596237354075822704380464704080603518382065579463697920950788334287406205512027205946204922766975484098654228632225757970725 (-373851242064290009646300729/97657750000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2141570259447898199002765801604632951539195904177173963132295980403055071705420040103596471296309668428669613664025571812248943311082058908606088241887298376202048805760382217338277769787670828207068859755767409349135133993555707150874641217306916 (-94350263558177802529316799/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464479262435106486070915170729323239419779911189506019816426996677732885160247156503900077361384296271293495082226170242337673015565268753663186982683743113523658586926512658080729292015343025370058176451511056091374006999957696812306854077870373 (-375114087013881256270187229/97657750000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 596 39 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2383857069985715877057725559876627263878665044984424505654860006974846994880667657710353291939904141711359117432340694843344813185929502515070674450405288058431392432045620444790213120937108941198304881452626624108346944986201312829038867023077668 (-375359890489462594242959169/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598259714142768648710565796900738598448314185054789578572898960842319217287600326263065380915916285715272565947670274695889707553961436792551495488692550566825672422766014453850294722875413360041754308525361291452035971884415112505581960204874020 (-751078515372389000759514393/195315500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1530907558984406837379480550090301455608777175501490327235841958281310579725014632086932872666638320555476118615883121477668187513917469402428070831264932389216741113365937018345911300614597552444392821671919950931842331434279191756590868395553061 (-377666632797383667172882311/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1142548515399059109533308886352244245164066777215208967219627591666485449440561830868043597856820673557525822321021264047144824254188108706070634576126769472923175677702220617689990652983101719320643466782483310013329331584218858492995213238051109 (-375960297061716473927998653/97657750000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 908409237090279329563059750994937341091110631275819187606039992334166069468773776534010688934799020054262639024121031478528386388606164421233614924583069102757782848108278817221233376009783791175247130327084682023934291155641965550431449400340771 (-188821132846318798314253851/48828875000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree45 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2829125923705153300815941450231315856580400621553712133641562638962463553916107440012858254178358470951824290004865697997818678563645981634584015925613179148716577686978081195014938394432520049168846417363321999494728025892598131351187273055789332 (-23340804113396457632607879/6103609375000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2911865746373160487904574892194248688645200294570362393906315699767230701991633420695320059779909164724335638715877966491817797205341385901765455659369292096806597238473561282769882920320114832570712558814728569654400845316685686176662541519093889 (-374563937729297035624357443/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1650604591177336636534084075661515964361697158169573415965109803599030864357571804320006544921144441354482061092344749066408491984609906506394131057318335209662191739634707077163516661181990229119497326299335350411198405302425609103687530440671509 (-47020662220224578820429363/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1685779513375758719923472694492538740823902840131397966865934427814783574389400272236752127568837204692101858613505543413905868615035038227860054952040966856979217337492846546259032892150578176167528443653362047116563696007951214125547152462373141 (-36766184276444705744860149/9765775000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 596 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2240872726700031415047520746311650722075957154941224418340863705102665105404265124645580971693855492652845970184487480390708913303571110877676403666063645741159265851672612944733052306038810038038085928219287110524888416795510664769598233852231809 (-372469137483364347554154417/97657750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2028968255080866151951673118756776587519312855714821465225277913030312653541491281402555482327913148142187021385649109981246836468785709726799734592558390602103488651150035879534668890638866744570115064556326747790416920538499448720011287118991489 (-150790945652483223170619387/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1334920080614359091504233877467953137548745393005850470026984502511028329395985202707463292600350297168353301919476881020623232382887723093087021141209412223116741513723789781361756370776274537247404210261679779762528481311812183823166059067060501 (-373676159128513276184654733/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1179336576151610424754737883515817361226784586703474296558721672653183670632560001858232764059120468151021831693505227700377166754064169773353420366043137602486677846676350855113946456786708200163980535391421499622650458413252027427407232573956373 (-179739492637940688872081481/48828875000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree42 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 3351217049846593707189254160665779925270062473809514425920665906874202641808028189298966890723674502155067144225091871795063934220169158982382301387257303837439292027277966382094112633337842191502635607869619825832245189768805495335287536951947534 (-75388303604295333547175103/19531550000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 596 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2470254090194706638785966763534947675390308354206087138196309301700175204232895733636481413539830522332914218915113080582926377809963663112486448357346954218426630398213512766984290197251533967620141013497678473671137381151896087209497517428379928 (-47124768221250921417948951/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1769412120663693615672751132306914997362877638954168095118409393439021601323940130802508352762347864933258086319684904612679366738943579765961954376832102470793043869090537471591615315092952422450074142487395494844804770607012417332251345263681823 (-188458185929269868629571439/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2078174841541371700850744615473587073356015146680682532943860543417424789034567743721101428722834918949520385482049675137498726412486250823772702648495494073305005596694533014169900507941021529411564260486558075730822240217005360797624243908616474 (-37633912452072148394053713/9765775000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2469177830990149617210169194463804469363861079778669800575399989836188391268647006504010666557094025485046878594126290340721606579265265516777323041274837177219060562204096707985286710894010909344562795833744593256598060463505677174783060465803392 (-7538763183189654004221357/1953155000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2005415577851227957476050820403092840747860323575555804163936542672642820650242168238270135264794130637043548137362495423248287190521060882551012599446063697952679229063057304574133134804164518539900125670249932167374072579747118725961059372122242 (-373789986348937280010899787/97657750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2520810610967762660748389699374141316509751096068452493926713405566634931421654523182922362119031144591875926680821944970432048717693771257157748128428236131730003462800037979137303106342799482946706393899398086800812034134438310899256717093146910 (-754556967149754716767107597/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1934054044592714210856977786200454336831572601974115856537260305856359895369177042136646968456051064239098524705095854493912684470027192071035327806567977187443334011198870433719944813981154030849374193732125947917701821616191840428883454435561760 (-376646128221862390266254259/97657750000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 596 39 4 :=
  .leaf (decodeClippedLeaf 16 2882777080395281568463127796567266672178900428343647203202475191690461914571395081329020858713623528820587651315447288269662968647666088566176326456302027341149410397339735497911770538617477278411999125668245432975608913807855505591610860032221454 (-374894937377109869638726761/97657750000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2789688916078346216791885845308535388946499982529080385112495220508520492240051772091477212445998757087516831656095831377198209697659611717980915391514204376447528687646352503753921133942005896962093961301184585978679145960262249112349282276552833 (-185777125013690796422877771/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2076494293528834556966031255270733173428515435781766455437579617691154918395318374548263182703676711870000124641088655222319759963837904795522893551244881995431769420369827513339812794023985991837030364929360045429225690956601779873419271685697819 (-37604256221718549577769187/9765775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1399122224079538353681500950597765031584914632253224794848766561025606194536221257188941174523955407373494829554147675611576599190373890393480552071721516925207897611785211864290258032562397617674430353980116838814493817534118823169126130921562390 (-18357106683612882113790843/4882887500000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2711952031707920974696203867186002807354205320667391727355476299737251830765510663022153923896405722133643298014088105965639663034139447488316839566190648243701683860083577625486464519471535383779145115212282769579794670362908597380437619261235486 (-46708518446096499034447257/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2059611506111135888047723824591858757857971727229482282886039707911331591914423248732062908499660515490969464783757665988803417108351617168908148902710491654657615853807631950860355966938754278336072953203781114536569518861947915496489602796933408 (-94151619937528610123616357/24414437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1149754060354795756892968860483633061469052422399444258585806501689994244527682966641686764390282172000421771425624112465926532684325482342639390034112037900351023763062681571366858002805266925521801726625077719455289960218095544378395631735857436 (-91963178725457182937134689/24414437500000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3043830388353638699176988386514676214249805771677244173473492637666567741104998874874526457765651432177407120814328370396257714654881534280613619750214616495067658799083256876452526490578851457706736236695276915996364786750902832357215950164844817 (-375924374112893145759371139/97657750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3220807670138722627272553377802381972354026622811317772681508629382146768930653323173963636767313584541076133664254652365161817952048709025696954522031990954497477863199662915596277064360864292756115738397161883299246646685299977354942892096143650 (-75328757339998721400801531/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2665298930118169200764415724069230611190708386825331413485175449754435399338269185198209106303317750216313741245329319119149732844895785887320318021193132419277207577134168541947514909814749357439220505572524570328725868584819186100012039045734691 (-93519016727284439808311973/24414437500000000000000000:ℚ) true)))

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 596 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2192460415364980271945925589137177583203126061126734957393528928600079561132884805143459132985868900540104115873717990469460645399744155972798771998640428500086223664714475298432756957719817977679502608660647299057507717499817270310874755120996482 (-377594777981685995312024847/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1510493641173595759343310029334929290151932268944805798725365689378616172675537017257881036090217469305289662558494116126617957358617568370159522961624585848635735348944478395170673537838908792425662297649596347117772916248990889238536994340364418 (-73828262579720463770961843/19531550000000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 596 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2320851678829650308235526429025244756955430106980018104379558811140314627244234293880448860332566954667751341864342697717508301268490499384136529776822246361797087473155045624900986172678033295420442116519284208851196851538400220356288400315797796 (-150819799365343117337998023/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574469332617371299550091050677370127561566926257609287566426616969318660028625209847022428178692281145638566963912739080156511103080081258453337382183827263223409648481207642146971542334724232894387346282149582175797876117169379086138830019674405 (-75295843961711386422819981/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1340697810932723696986364950251626130917575963100192279417730883968332130699771501852781878481661514192662280162555522053099615904484615518422020639218398337856288268121323369697065804761322714848547128942678839666849674897489240065550385591861539 (-46961007442773579211603983/12207218750000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree70 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2485114515719389822118816995128020448672552496124854919863165559357313072080006791196362234287994556930381097129190656612119426007085728950691430926996467514823792963179412231541392990209355989573803530375719709025012891270729886485156638013698177 (-185428060788717319148943657/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2402925611696967966899031524308292624733542556220864503522024481946153659446966323502612115926587730535046895713911350139073231657099940209232222905722806361693848486404981706131520322541355377331948206631906223574406802968359531283966570030805269 (-301164300273851925473853/78126200000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1381000305995372901636203919105422660392368358659239492397530653806162482829774939532344098022543166915979431814910320476375935850152202261500191877094707568838307566313272709975303240671056033365655607441001918396275067681686827162457000939151633 (-45375032044499246269507281/12207218750000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 596 39 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2588212072967224211072942468903164155368364366195087083863813846503745980341087053703767323439438309212981266260927063901058349950768360324337169038471411639545701473558463063950352505257770176793089921652834291825646177649910451850212199229358372 (-12074727266689147474792401/3150250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1970871303955340649436806633222234017375495094384238488040336093650323530031894682964782844759981638712326652910116177791533076447160463395151385669381750946599884396483111020638105255764131503526126825934052988838344191072739352937370447542436133 (-376843201716570137407062387/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1307596849598378069131122552717064416228417403179983108344004201773148826507335423236546618996114553689925527973070117636439561653545586771319973996096542369540047945130291702129689679173908178209821570482357024743338448850934803085471733145780515 (-375735313116367195092583587/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1366469191824107934255122455783748571501562524475037281583351474088784605401105262296775213450878332777309244587844216858608055611827309442072097013731585384124161404299614317557461526869809345367613423654434245730039515121110500189176649227231505 (-1430494040229154720873137/381475585937500000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 596 39 4 :=
  .split 1 false packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 596 39 4 :=
  .split 2 true packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 596 39 4 :=
  .split 0 true packedTree69 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 596 39 4 :=
  .split 1 true packedTree58 packedTree79

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 596 39 4 :=
  .split 2 false packedTree31 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 596 39 4 :=
  .split 0 false packedTree22 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Signed330TailsG1S3Grouped4Support16 (p : ℝ) (hL : (12601/4000 : ℝ)≤p) (hU : p≤(25401/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(12601/4000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (12601/4000:ℚ) (25401/8000:ℚ) (25401/17401:ℚ) supportGrid310SharedP25401D8000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25401D8000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG1S3Grouped4Support16 (p K : ℝ) (hL : (12601/4000 : ℝ)≤p) (hU : p≤(25401/8000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((461496993039/195315500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((44714367239/39063100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(3115282982513/2500000000000 : ℝ) := by
    change (1:ℝ)+(((615282982513/2500000000000:ℚ):ℚ):ℝ)=(3115282982513/2500000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(442899373981/312500000000 : ℝ) := by
    change (1:ℝ)+(((615282982513/2500000000000:ℚ):ℚ):ℝ)+(((85582401867/500000000000:ℚ):ℚ):ℝ)=(442899373981/312500000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (12601/4000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3115282982513/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(12601/4000:ℚ)) ⟨3115282982513, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(442899373981/312500000000:ℚ)) (y:=(3:ℚ)) (p:=(12601/4000:ℚ)) ⟨442899373981, 312500000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG1S3Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (12601/4000 : ℝ)≤p) (hU : p≤(25401/8000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((44714367239/39063100000:ℚ):ℝ) ((461496993039/195315500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG1S3Grouped4Support16

#print axioms solution
