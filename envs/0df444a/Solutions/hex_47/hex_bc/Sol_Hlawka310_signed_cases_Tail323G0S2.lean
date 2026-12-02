-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G0S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:46:03.574715+00:00
-- url     : https://prove2.me/submissions/9b794fd7-ecb3-4742-bb4c-59319c6b1072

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

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩

private theorem supportGridValid310SharedP127D40N64 : supportGrid310SharedP127D40N64.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords : Array ℕ := #[487397418013260530526617927885220612759825580186611981742241470620558006756345540154425939204807664822779416492720631346314901512826612648908125042980059041707368962455311047302565995777529923500406911276115698839024162571258260892396009550743696424212928492529846797043680574185874039300348896499591613724974314627689558959466977219559237279666950208119396794908892317405510548279600089025324451303200227402253573,
  1001668005459608031641998230749795136346388999948706546084053890184507881895149662079906204949111292264398025845739535664441204551523925932458376306408902125504857387908707221573646507074667335718074650703011106359927389521885541520203168746634945535543111005084296415644943177937125710753575750359783754148117636002613824715992122978461118375958630090013160420925510999164778329364563872034027380361001454372045032,
  1085278702487100989563774007752474230661059420865440546917217860728960295542022989933882002363682741650501490357554557785654530755993683701574050701636174855313127942410291892198908415175321844384295116943398884933901150801038763310146972410294163875989575891513111128690938189915213581901583007734829637705668284734678617874711894438624208329319609877328565268391835937730657719223640996908178994516136612313986616,
  974865239038464019053701765492913462756749472998387840313266558267933383168118402618071974562335206623159722388752772770489004989761652629633151709749692456776912991744902571088777635068281905787368560442459040243603293158378222777009216525853517829647906507993413886486004951675996705921318778131702077355558550049886821885569857703990811246363778509394947348284781071216353929642605544695408247447640453821025274,
  1101033473808547116129969632016503417225469259756547688685037644839170601175831520460799291949945063736144548620269739584911902175459381050302597078599413623967778050542717808039212476913600953244271849578048098401167345200461793639387916518633864134819285614065836714692506604342621508195075995307742269545518889581109415942820368891350494652413063059483397428941506917218504698187302817716104315157578223793221493,
  559642221086044337300240264119830123042483702145786786000328501327327358635984989266877761553595405398809173791560433982122006578437590575249097107917573082330338963760910015641551062549297179524490866384223842324538429150183841101477021071880038024641027597479651314542574959182338402521611514681074170467399744664409972599476782213004747629702318571128597875383403032379393273198851608197036512612781850452548999,
  578539071367659501279348498195054303743918712808354693168855268144903285422917957347552354106552660372385751883892460317195783237761077660777437565185585667765994868582312649908990816032300627214971569711992331099738689879400422248700384609481299206732845573895222167817941751362583742408830937207199631400037637297872007281437122957445424339368633232345529394917001652023501686895689143154482717429695724861870033,
  1029807669636741089551510062808534190751471992144878859073105216631710559972339337769850313302889608671189622096807543090023571118711190539159070088259345954876544097523697438530665062121900718714024586702341739413061003844816913563571380409321166651345377973437386891220226287710489573699729827419242395124202182265435031727954599102991327119243716404771616674652482734523590985279983191715200504843787891477217777,
  769415211154962329121650633811824269188372619236778015981231130723812864006822742609131834034122772218348658052477705092704508252093077418595955066696292119768831597538307368210151884974379990315612349613340048670282751020937128200011917542997007020934226152581161312829853668141091171559766874568850776613722039719297782211554349279225978756609155717765789283952241354749394177759180714018502904465568352009100488,
  613798336464526176959661225194147937310083537113514674278854678687805132484208233964577871282205469764955041914634302421342539538598968605487546448016401147038294510243922824278865477345264966144731365743047441617246047433103563807788970627145881392140421663491112690099869302066829130702577649728494757735920922335108343531490812392415308158442151177455602265944138370063117528024297115919220712716694862168231018,
  1044961464293086278268130852157595862107809039356207537377823232732363901620543251877652104657407580840300397219112783458208920386632318368191755654561711256177413603696377873938404320530903784128870581774832366493044158026874807434475646211711266250652871640097065843503885933251787372102936130168699430383530208904626313315655078642295019986723513655577851916674185117683693561003515302745768338874719219058177301,
  621771142175831774405256199298767503091731555863369015480763284478998714508604499854099208991431703181817030269879445682090566949507621381795469757510592624957256341455331677604103244506030924913627455550750975591028389803666028831505694640902737880772378046580847792442306790427255340584248211401084409092449460051035712056380578342772265301360785773953146159588074545187849261627827126496954890815759519052938208,
  1089453263774801669365650734888374035269394209322845891713783131820826631149181269035231551488434594185282222607710195600525633597858805956722932049383890590152175313612932387924984940745008020962400625577145903555384302667426804912873599012799170515027094284152765145422829807104660098135646975518787056918565025460314351901207576837296423667065985367461435179813383054804275645971948485549559019224331941226654942,
  613775291693773102874019680905294832081690256812138723503097258468998484470488338254953454554125005615309361000729596613598588446138319801388008313294045320411048080779542357455112203112786638865795515091045454802581510781144566297370244084036217414598370036572668988899370513155996859564819074778507766982104064883572557901799985338765641946343341838367175035256186926885480855960136864943060746240403091967999151,
  620518220404081902005142832396388795462674126266993305488273183124814453471949559561302131327332727661060548674143100046329851511726707510023094373328496296326407547942551299429618171593604977897381937968051237866956394951032235822423074692704777765976809351326261600971917059572548846977617543355714455495212695118557796619030441296598123164243729833611938364802717542860613568398421504463762278255024776945480452,
  667214712189075627116955217271901723986290325723758163960162169719618284340675754440235200183538299559373547964304610549805854707861508859349930489704155517694046768516385881704003331676903788027342987859805636437701454488984319607313540604630588031648646943924277879806451098435409539179546117638532700614846629759683777298639595470572747763390324315076333027163427414005373615785143775946142427433455888880292612,
  1200385370827915235427221695902792613766367103884905060607902423113885376800627215247452686313451711555193943525128801632361280677026962359943388331064406126135410470432992450575934746292500689583572405601125387459597155405835987947259133651055885171074793315758681606325166369698290575493837688402730846773569195589974156918295986029272267807425463980843109700179568710842439811849438369722693845312501347974588562,
  689079790407625653489503307970968788983619649398336443561496647168312789224317916755633337836365893483919913987324757207367724724822341973262438471822664211759170627058127475912394507993934687766402810680029807390447833620139597813771941092461157473545201323060863632548738102292531120770538626253760212308687199626451239775280880378390642483055236298192532976207194630583411446560573447293078897548614291783859390,
  628258066215487684362797906529372853838892100368036161765170188430047186750947403589171398848384556736159571823868040728076439643675344460852740091810135651205490048500384541995010733490557213791771433900385680744868794421100710391489515047691193694375362706705964926939330596584074568509215832660270560189867853881526143155719576008263941947882654365201972247821875326138564633863713218844467139810356185515376786,
  942666276520939846652152842614705901190541857447564940688980763836814195674786268761991138190739875459540892911493488877392960826336608641046694573158817514635783406667034556713515964081058414748461697519907682855178238281101711764956084062618418691501420292128449227443306068719618045268066614706377421272156397497334554708718365024243121152437698662811341301152039992052927218353551826146384523646079978869938341,
  1102914010427731125970775031835337408252988788172066916010894387453606378515371644784158742693892594956603583460635112464569189497716817230478854563886277696237492538672844599709963705521649603467773507978961389093180751328556992291077443700117294906041961737052822541591349502440874174538436781149015529470039667301373949669621050185442584180302430796828450566373143580433202525072874031523685765157880900675671278,
  620563598273393288827343140713781518789131655644452314148539994249990941075108717835509897673697234071292084326014491828497973657346854839554606772536327395662156304854940269274210728469367729403818460361806404668775091327672820636109815464660888881007113765434468479562443513681566687249321003819640440528540374707436583590666332719153362725850684260402228076345990079246273524516548082571477483813543351053180213,
  770908071487322838855918866401226618273467173617255074553226928453633049762703780717368530123838450004340411010036479784235577245863619979225835451295176298353278808283377874611171745478737860037890001536903989370858658914387131411525783782996274335619577360704428239898927624558220566819038801540469883822547937906481106341971540994432643510912266481382969836089153350924917706056487673560766457894608008078068817,
  665538757146196277369705776886132045238203666865392456626306851277574466944144501291708075436130909661230095569233206254204112565019189329684548327355342231881045125903800248624603415488486265023099464672757553960113988312600096576975527909962799944194003503688990289867955103367808069488310359245730781077815546653003866930475269212143727456792053329572407117066007308664089704179446208120369131590103672502082951,
  773563993699999205702955721801652599274432566437542739845794869006625999912196407121714960218227186960143729384374557599785624475991901286205517693947631106567936209711167694942175490637325626288747332544415360070285686704024048279577714637570011896313321457246092136954089995993075912975188354218440921328280557876418718791919261711465136277326666582725089781481109691659090998512679412121258828327007059386466229,
  1193006956348761477014459412687799980535678311942085931370116793072725880559624497810638223764082240715917486305937986893419977016180362651295124050342235886488849058337571780547851990692682691462269110529461629666451818091681495106511069374149729629046441747168435866073320296262418575413688900430611370387821017769087197977076471553558097719999177894706260431951212715017659854576544685567349053284608541300412398,
  657886035874502752453705175840476031174252247837933349166897087128473674359246778999791091348821357188253123938854057189858138232631270133155507323769198432849143460239808911525908614070444805792305382562620724632859946939803732244743253851318570348779138780404023746387605144279717961274832836937995750925765149588322027488785003948805409165469893732408401435873650203019665744862129531533023493866213213605652412,
  641332248832174375206905166254640498142839366631750248753141077818474801018405465522191760949564026862508555212184301114857332378934535785393641574044360227029309456508158796477787747011966788896372911012838330397249999971524159320108345451489275537720669875747588297656519116005590405279943479486040691991264393369550156904812201665116273666217612327748636343884024443768379021452098887949388042574580908639815016,
  1151724785574962606430773616807174901636647163500221502981309832584606578957847442661872238205650950967703877537891661865122208247066842864372199517419840590083462409881200944341850967450270578254196691119026444973347754804524339208062166738643004118572484104293259440917758888740024676282177468512712104810208325750748829633443818542174731631337451063500982482063633318326002160672821309094370894728458807103869486,
  1055277037746005262001021972416792116648147411951869447575102202806868304259090925541938641203975797735064064158338971210241224465390816198453280256196852971720003424067580395819597045314712035061062273939121388147176547663885382177709481109503684122478706730604204031296849971372385733690449825782548406417606659720738601050184592708882614167580711584636334123281960214165997545944233588733124426603928350582087632,
  2651997751247849932149287099036284749129817892452687822670435474290026451441746186419237716901781724156136766087457377749970392621842508790547937592457291991870135916416718369609136692202067298958775498374238047531037217567039593038278993962149121229557982230127009466140228569464833111303853366804952904955472634428382287745882053400633]

private def model : ClippedChartReplay 64 493 37 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 493 37 4 :=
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
  (.leaf (decodeClippedLeaf 16 3357083704388684939710394601566821056936281505729248629623700123530338213266213159832765255023242348586318776102218569737706061987772277041878166611427679480532950083976717533005961621062458049710693804165939131636273533583271622588686388936655104 (-2622023794957371156981/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339382496340143839175365166277024466681050354076431455678746421548116959669294031472565293466604345956725401575007618641247295678371492697133456759618279562137086428229162914442700458375950884199449844827568125454997209661941988200594482393334016 (-104327934738146507558403/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352211573780485008409622920089034897858677565734312003210529202854561488663642055767001629947478154772429462420066511789410610222407542702942736456188097644928645634696559372123207456505727046102220701284877147427257991995486696830925617357996288 (-52364368883702025924117/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335996681777192177187557640992176667063433623840311788133268617293396606829079246783212649446982760804778527692197219227174636874729542075102250923364341291468453691072303372901351503301996360309739335952576015919869646545040970645728007777763584 (-104222155904752031914833/27125000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357083704388684939710394601566821056936281505729248629623700123530338213266213159832765255023242348586318776102218569737706061987772277041878166611427679480532950083976717696538595384470617659689501531476228862241718915364578649040902886561779840 (-10488095136480197040759/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339382496340143839175365166277024466681050354076431455678746421548116959669294031472565293466604345956725401575007618641247295678371492697133456759618279562869928628151554933140831780715809857413333155335750103453430869286740654228366664378364032 (-20865587094025147072941/5425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352286172191953308876202372305426709082194164619415802398816115902847158567890767300335105529114154802765917638176833329064590892742937703399808715102753176090356108675753158288078416993408553807707195299762828286403225388238018345635931785064576 (-20946214098523621545567/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335996681777192177187557640992176667063433623840311788133268617293396606829079246783212649446982760804778527692197219227174636874729542075102250923364341292241235782302690813912555232902758342407537420518025683464537944236877868358229311173660800 (-5211107759866334191101/1356250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3315210110519150648959460077769018302334128539303491112140523994398062320052790499082857516144263925514103042419191162857440354334976394644896216084360437494666659749845401312982526502695436605885562037967741027442320373841205368228010046582546690 (-20714550066906120539547/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338688137243457888646657982347660502501403418050974078283145131148891621204939168225778224088901999832638608213522056831956773026803798943603246763064213505564281357581501201282004846908141185954335712264677587697512143048471156532718136825651458 (-20861248382412279291477/5425000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353963933182832071925233701813795951608664901814317622624750103887976757681016585383928429121925648618860924833759189031529766443855512693861717841513178008760873435617535220714095724218734553011002868961797458059207921687096977718788703795765378 (-104783485817327649142911/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3349092193278603347586677784055465747111560848418475359046514872561600594618002013641250746213726654780784846008206187948364894439125255534677452970306648457959792803846525113094984446477748507608416239903700367917139181780772606052908493174591618 (-52315641640861156527369/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298186565484282816083778435693573614814410171908858281043634479669459584282187688793897288638005065354794072835172897525336314454760247250839366707791405424888462093123450612714309264038640497441057643248930196702594006451895299404929854926569732 (-103040903589966457396563/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313122605250756834114444072159763892550890832069102522014606378164517177108759248890156274846516907598844407294097315894151886585580565950204791490239183615666140865251148981133962300285493203062708373604050477428315568770805258793544495472656644 (-5175376566060193147317/1356250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3286743028511686300453753379545117322225939122575450091391503926385322560145805383195281727243722638664314779975422474757038234190974305202479884066871967059916342971399664731095390302237768949442840528965798260714719863788442576640647573480607874 (-102683390054413303772037/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353652958869105223194671784684352839801631963693723634341000520845684570711083880821918549551044987880386669812513762775352960720620712195682898848689594843983590921749760065096099597942085276557655261379953511482269915849366553106208729589956871 (-52386883649843759518041/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357892487654916348910365976310976664405131066044717575357014180795064900464468027669120312709595974317626545738070593882544310300525227521238617747322121582266382113256587424127494442144862697976827149874631686943833567699580175537151169976942853 (-1639159673307074079177/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3327577974945573851229872487737907924095381499410504405632020637878172917709660959409523975348360225449125155344926554867343019146695869545480488780137626824523172823962570834701494873609078329544695871294501349586399530873036401657101617507680517 (-25989785597781416174313/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298300442668268898183576639913679148018452527484262927637583141676134699205710331577031123211819996585376497963341256561001619942129587372035953548755929354541329830764602462183904382369110937881187459689385998984272088450318360169587435057836162 (-51522231586042814866977/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296868668897328010039018411701638927705085540735085406088580545713445900337457110934470984975058673066356735877056275193023423550905944686161242168105019450648766229901199458714004077146313174088265138567129383000179678807622778640569612582654081 (-51499866326629460441157/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328458647742409765829119753813578192536218467834241792105945444230828251169937040795830880249165206369497365530352202119739813445672503773237349638370656724555072439039209131163649187156355344854473284675260491781008186120164577994416553550233868 (-209758609623871448082009/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2754794389096213455169841550479731993252668664044398301791186715213078206721369479390170968476918725885470512234595567304328675630902324738710375879037577280992531820636580414299880552128783501473799571974030735388736060734547479140475822633222274 (-52300939084694802418859/13562500000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255874289196472700924698758415861315480437351950693345053670934452567402964193761782686956391315426800182132608935200643698837681721146762834141110430498475749278280830503739300389084912734686914077956844723045842695987658386775984587862207447303 (-50859499092754404922689/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356341236609742300964245541061699566147011481772662119336108454610988002950833903690179816268978608740791038371160227230029554472599700697755378825473462941696367047394567824015913224037545578832158967312861755236674590295716834466820624283762951 (-10485775581001903246137/2712500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3221090357484972939308786161664277283346523262573768788175172774713455124297080238886216728770441369001659913934714146995600483965891688774285644431835945556480221164251298706711113625983934760007719368246771083669712510416136878348410319637135623 (-52276688198674681909203/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3351768385243081238119669514825289771286160556605567032632206433151228561569379539329646034407362519072734246609759330446381698610315849629657387497292778542793776075494092127510415742160828791222081821649173021323579032014468028918874182322045192 (-52357445571218263223301/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318559407284309201945142994204798363361374084948956308236331846301876733819435600205265585570685220359236663002507282278655980851124578946124743248074880422233213447623275116030783091422169591677710109587044656798455806483177951134749129068331277 (-207354773661355611830907/54250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3307725290365174187163462342241777639092361274936838274368817204736730774089341455580476539408344266468927119202879826317384650052347667944139310178626254936054118659546642594750685972675621517513829264075790514298916751430160273173045995379179792 (-51669455734439309879421/13562500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306234442153866803751119658616805535480112549310189159832237980504901727394422614853482122372484711965988326115132157497889290473215459010302831203790993882960519420077208748829927713774847772904400741129122231787880690193999440105060276091670801 (-206584671133710326996321/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2590650586682873337606609966803115661544986856750624625829061643892704479425607067712631507031401507203471486663902309159263334098481845299267618362818109768626543638362792878191742581475691049582521644098509959540267865127475729650355806246232338 (-104421086925749834241613/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2342071957542074289715313201971545779202717329362753062878248194669791476250280915436123772395814883590910034047677702618171712877463573079262830430669945450071071388429265590662339103111144147622302606475539070371891570679216736707244820288323856 (-25926938456910842598431/6781250000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3294463755723156966515994465452910273800648096832277524687028982381514445134775955544037005784485243069759549511216453746002463868221757969380129811007809780983033029141739139358961548403683598305215642343007310755680888115182610577604308628459789 (-205849197526331534073527/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3219303147288441020463611026995218531542093194582286766052114665857874385655156283510310730797048550929464505853607180520315583942137411520633351812387958564359858304240295621786196792140403439821961928504553467202036785735824227417394060028846352 (-207887112206620331043717/54250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355401880076510125387008196142635911924182575953388760509052954039836880801143900588911607879960037460087990347580256621056121017213481742274760093577112461624594311404881948417899725439609165438772790273656884120638509468053056411245843061227795 (-10482841440400967565399/2712500000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297933389311284050143681325700593069058725346618638588342467085972968201587156552552772292949415114018524236297349565754677458576472288883139592363479091377625526125781687493319769373906999639965012542385997067532245240524695701950606031196602644 (-2959569720598048352739/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2109870180223879235519863453853528333501232238587114373999308176064297309511152553214510565513024240398218043172455613674776559221359070885000230348598019908892343418672197077875357182163332520516159561678693760404467239899857253859289998099280150 (-208979113834324543036877/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3172269838641358084264317285674378386734569522363334292392602576686286647584982578371297291197474870994286934496075280273137070470872448204358746387449305450087745645124200530522330842640842290307090120803792137432452912975061766696644711433978132 (-5155119687111135803627/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973574312909756829386716042434885456653721075056044390515839735291723960605127159015701071212310666670624762679536845570793112192734692518119820829579236374472873312493098382566494159645415300400255174063531030096450327256293341393430588258873622 (-104012968625684159368807/27125000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2877784430635594031388689105784227381969305857857331966037986416297731598208779218565528582575836958330934508478731826122702713923681950486366431338337945586942772053702280157005404690420317847112345874569791201831103657195246330048659098284183683 (-209458884783209551177987/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2694974589741593408692111378177669495456580500570638477010182673574727302031765516510281975899695148832162962062062705281428789211027031744594198382647290502271787067165225193729854075278229667687409101147812112277204145554223004436162656596775043 (-103481011498492571019053/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1641530465411442340201622086226912484833551546096718174418615471834764315138518031001605403861129109503413146703162486122702254308590170547251738522983787527786626234090927607242945275390012215964934161046492190418265117054043068805757743466901635 (-51744204396847058316161/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2878536014840518570492259565662976628379606263056843944590624149769259531114660523562210685569672098170327604379272823111655779017472184158897958948656634210727163126865332053194715396606255821287907286139504719223834997670944678065190785857872003 (-52081801935324617861231/13562500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3147304974933175920581927593329520674111047592408733614179307162759582987641929841632118252491400914150098268971979020199517295165882637773288186643792151409681746109842836123605049253593881766410932287580498635087815567474801027078089115235041561 (-207579622438428064541931/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036798718014233820651831979198597503736656483030525238934234279129022951621379579227564943612407598530148722615908672459319775183883135656032627830501811768794931570853290066872562196628623345188747838491161842781256544128241628228552412053352728 (-14914094401010248773097/3875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2251034494179495415596829509126565477440457994557629449825385638552055445107034656796572140932541997839262959512118584651740437476806424477083359146143745651343549789252164346727723025651597213007818103852353267052817544821281458617426731504247066 (-416188298599559761535457/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1407230112879018273225653672189033556887029906306321985176235573289273775724171936262326215294003866173492466591485267893831561946749337207165323221829459351821352052895497007138150598480887751281566054832177144809761133214372210075637374721085722 (-59335296425388369024411/15500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2894276644317272933766482371832443174935661069968889078747786585096154790739237581346776793883251468539836114988044719094519968664358965744903759162138448596473313751856451490470066324594596813831231957300004813491592138555869588986984309532479619 (-104182167355767291387683/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2272071376448083889470187253827302262197184505107691275907436362044893235285509366989577869728260133813134687426612392502542291390075979254203867559089831963976557543131345028538630215098353742442195498251698798032490281251784794658155000674226307 (-209057247128379970908557/54250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302762594576571782898093813209548092967944652513393262356024794862876015200645370402484759953795670525756093283466163493713619494501792840177020485315661822774378247388031228315391362316494605202160191471288283933259978798239058558772302736859413 (-103183869284126386527817/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3092987511691456858319327826076711257173625198785002776830551891896843391949047081269936112674337769863071946233726011843445278375077042120297244670479442527015096498184292504872045916111358378800000967643714315176699242241584362538983387645432092 (-104053643199389201102507/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2750680510707372196406890875404960910788456559317852441904397400141110149631014283446869610725595177024700846607900091854153742726348440543457933215802607663465023214559454029913852294354956111763539034232561604833655432093310517497386512872325251 (-25656699484217508248253/6781250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3320004282661734560490874744419633630641393086397090512861232198845927689668273858840445615192396467815569328333455199382479672344715769793652513633352454278370433342969040838414552297827246885492463255042190621962337227176264624680249513685549343 (-103722528377509266540051/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220435850193295478632429109462814123879846296082992393889653500918866729711886873252631281570254617809361342097512330740437785352975241986859486081599207808579633352263525867999329763318227169915616662648253290962255960589369920250205868873662745 (-25850192348308873185077/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2834509147200860868384784342363394750448404392043608100209560324390440764673226024084101658802195661214719894584071911153799069506135719210245850266530856653311528997767386774015955795416661077169954639745828216607984228401327523628630551351148826 (-51823297694189239916687/13562500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325123598648714912440906127984697503811389526157091396062444178054342408701288121605317498821388295722509444704859036518778426226927037826993873022111066757222835785301364099884848197910069884280161092682530175852837163337033010698187898080157982 (-103882464148685657789371/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2427827754394390626052624143434231261081575356851451653280913241381445115197946074834830439666442931871222049575519304234108702431261867878855207305892770676828145388589577795040318138042399193862421796667512023728676145086690111792058971366502686 (-13102877306454314268109/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2674471956082507325949643289299314490731786780399373379341956772194597384257197643523644605001394215264238317705657503726509943886916940222609437192465506475444540909624885978763545922780892173695364958653847708959269588125001915254518134171009155 (-25749891954467014470749/6781250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2759671182105129650808607608066307483846699720241156010120432802817628694907897479401372888647537661372795209210405482973135924666252255052264540546771157579919315750579329285370151008770459006390865453373883071792933868013254595040305009788342552 (-209353490362216936179067/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2423473749345171701954364087627817999443263260405626154792768885492895835546143007406271227933909728973480683736264066098874254439523343614131993107258519826599352534114615077889120207128467710989790358015369149258122056770428614265806777651155226 (-419555642741782041979073/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2771086093500141259950017990990369136792545925456607488987464849664396701627523158049652028697045539112722767625249898275694651207104145115939358363138461769226626708420083946021296929084544787235218237201621039010306790823841196570144738767372569 (-104479238930448671809991/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2475593919502737165845434840595747933297230995697654417015009968490592857289814987521041195488173595566939489731520118537873480336985623432304122510999376186348205805192810063665910041875061117304749235777172727334304493018178285875777701198881051 (-209160094345782824529483/54250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343103639097661858739318227527853947179357441565217525159436798298997579750014234588234751910206759067438955063395108966443766116282147872358595704550317229297263755692376712969029744013699577817932604191121408946079335540759779211645983432175904 (-208888385241079292575049/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3277361106157692423285416555230325753239732339232094054137779704549531454610842327653908174682099295455712542333159238570329447770204184053965489663494533452124218742744535942222630345513839133287009412768731606969788041582956596734742027978305825 (-208210781131741715518897/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1571805018053602349689309630291709687387364876371183681012250761611606514422179047407756089790864526228524239897332538497840368426858716238850455528157095559398206482493299358574806365164010804003268679072273454223118441245211500906941456709120290 (-59812546845593330986777/15500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2943302855777982761712927239130311280497800441666925388476678817499635930769922738009135162160307814807309847100792366726370707889775869231137162555900027293735656878901329707817345099309669015632935284347712439611528149099493278336695819013963906 (-104168737312906186898911/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3158502316310383290868792019929611975157695860813062014679396127195694122252224639915559545782973422747053288568100659557488740213714663623156783947751841676347691543962612069777674229858123246804568212436612057647293958783233504872870354220982564 (-51835272502106582042343/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1635429935472504388046650035172070185626051805317795616624219975347983823460104260260788129027363717850853745480767842242345776640308666694593931959071777076305415361034828970312779292917871574399972641193465800728692140949332972868189045939892516 (-207520168636750600989173/54250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2694884545499818264976941014505549323304014133643378521526869344301174897716281041708564975653466244727170879971590431188644554838727828296415120424055347426532431761398112643591893405395756716034536773590362837594062336042855386436957479849537825 (-298695300226270054533/77500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2056369861313364244757376040174104405377114623028474458921923646570921376379321768940770146223308586912002697754943018270064738824387190921840272754631206594618585213336067875582964999634225301689870339186848323858246565384454327857523604710433058 (-419462070842420003245451/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1863823234672270062986336490335859142717734397809928029229935292547772569221449329821143340294301516128677854270507804369098989935754520610181879571040588430460549012763315232273243243500759617575483311859567399137157338741654915895657903375790369 (-104780937965805587735933/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1097204662815044440673927164465374388769524169133574350549245681767735381769108731436915507726157904256767325736977867813640726802124931486053651037908435731177963347488700649962810117213434730690634844850565178624069049002069314245123015152075042 (-208682851757150872666419/54250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 934086744840975797638111508480533019287605995652080373570287611073156678476239685826366980065391817860789832435837450466659307172111573485170247628799059169485929539451791813643164268919705970809459321882819907236049837482029214318224650310152322 (-208702894334907062544299/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1122361544501348787291263855437835483141032155396078845214851182224850585333350852380257500356927281089661202793947531855896015574437130503221091474267914679092810834416885775003050740466424755055779171633841665484985942142319452758519483256258852 (-104776805059361578113413/27125000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3353216256017614234220611124983894795935095685863787056031751340581321734280584743815678536698952525863334987422308648748374546107966274934001034330422719381529716188760845194920621486556368700873113252851072352534455385676751055111675913038495874 (-209520251212023771532713/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2730721059755251871429024805608044096880232961794997035360144018801332784863357202965405678503611887141113842302717489172752449536117625835086606961525567664969435965463754496843971311675884109114461256328810585607077419177150202290684044766351490 (-205374072664281229106117/54250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3273677991919987455892248184915389735885287990724987597610170905949328043234486365530559797923021017608223282396444920016758807996699950483434908553052391904688155886078161217733280672261157109082948922488051145464857206675261024240241529021014304 (-41315283578644213933873/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2910593145399873320171681806916302539536769132968025975242192777381552195236907057585125278582476420779133355352746167710004838324084107083873200679746230205454942367100472310822993578375287724600482715029157795860282683110356457793584748557988128 (-6720812817157467881/1750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2655389791826144880071279264753908534094968406401475427241100085902448069030893009413544971840164652024843920631356060199502359926997132511574552910230589332612308404073746846893857862114204324928518944924824612133339196041581686676965571963867428 (-416406394355752478109471/108500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2213967809401988918552201359079527800759440557002518155252617668311210327531592205690421954135165329918962494564771121348150325407360736554215777816604097864434682721904161516740928158439990163699977978856079175454556451199991117273414885659799840 (-209120225552861293071241/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1638651524133115520769073623728390092256332726318614418283271324998704208904861441788746828663105817009230875600692259062975170207524991977160966532673358734039291496413907531767862958790042052404113830251212826545702447444477503796156993989857410 (-209060419019354568312053/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2475353923077016872528635071489451871390050558880230275353608333542260106025951848294864989087067401059243830769009884795824993506883840049430186697189957555589374648190829971807664613003137415846045376612019782475910052350908943421206368134541600 (-417508431099010022949139/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1800919296313923379657631909225622087202139236549967197185437971011421419317440583994967565761505346532167844253543998250234598651254310633925004785336334991210653822061371872169200084096183724901698650595736125282125991426077564733468478862045472 (-8375160066491276666039/2170000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1179412138299539137709771914495455008129828750400034158326811185536062584058727237110845089525425875002575192340742415138439510200497045248715837953486965370424916025236785340762456442846538878927034150047585990445780026311595323480215095698604162 (-209117085039263810323263/54250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3320647042787360248773914568354983562117761481652626429952131725524822283204004723457368893354856223274273239934812344096027646745636907361715398121736133243797188530292469663736961325122339106032749881808775427661126945052874379339359997732409475 (-103742608744678324059921/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3025702609709913367032928438132170864926597588385546041126656499519181397508739523728525917103074038597234346518992860251441583155851700319603013933621239652996494465245207463839702481951025195957165153368532529022711891341621155180462444426641695 (-104853419343488140013951/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2452781079311972995631961681220735943497195722058001370281570056264423105743949596148998399887437201437287307710382411154106680105233261159472960920386466506537388497800402634689623595692467843055702430337607506461641361697406203916398538650894605 (-25775267592647087972501/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2528756045056235395546697397771285016033789698767369813588022269223454684053888862100584533566438302337176641195441258091376323941744776035897436265064005030658784356183107571495582032742793766525189234547738096147053274401954243373737054197596429 (-25810079656743646518687/6781250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2904688644666489018862658531605146803062272271563362273267717546364743637019163783042783374539507136297276979407386277386614679336239130069808130433544006471631839623102811017104469227410161948075850918297001803713399609480964946264947516246409489 (-25890423646181195455437/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2417889912383987612152711435846586988552472445880818891310265616357685421376793388938740745301248068633514124301229296483899287928419438040107353925463056862373476118724691814175326341958227887098888148642330871312667066030857699140885902667366674 (-483283226613684818299/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2329113869650615970806310055428869530524858999993712893861220878106901084427483577402257487016848913160316486661212008473993612387497506751836226774104423820331678735947275311694603689618105316976683174107526525148296659560926171196553808140648720 (-13006035107262529128827/3390625000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2293446191604376550920040801754531003167205213406199800738655378677515959424925073449453209779504927107686745331933495318734576821836361517552739196981900046689350039228787818597192084224875184362563995062396486240096591923091706231379768008589585 (-14753222329375291113357/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920647636918370339924709344041985173871163003216390211911001225485297613590272496307098282083087909166918392463648754422000315970314948794758403570091587578272606982284785210873048789244845664853242197289665805194659170590592485308703911400341633 (-14902104366354623449289/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1826551143793913309741205712147261768732454500917059349148341425522372196564574779614969359391429666612918821047878002998866173947508127028355703479584250821906201883427112379340940771911925047522617892059324413806416948127891653805365996508496144 (-50432581838244488115941/13562500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2163789073321646262854917542284210720314761054572923905092438255731704820558075023596513063018648448563284776816453349552792426309712973902429368468466403276974037938793942531704997068557740182696481828526213120900325555218560199169652435366265104 (-2097861414836813699953/542500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2537003675642560559317945623957497771922235552551990074810661820315607565546322531016545106448778398134008753745235181079463934987545982307651016488122605511715773119713732197059828034101067657964353466400049342655558420695564147613739944912752913 (-4146119367796585790203/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743517824303133800546216789095199341466790453698706016374220553145969699947779843634845230406861785704007028856263982403457739187704606712596315555531812611979824996223778728925092635292116213316189361411701091358240270108162472550576822516617490 (-209582576315730243286597/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1584167074014328360749444381012212637917791693554804125154812878654251500446564135656579502278365747769502121109770035732691039181145575358765473283626229297549086731650575783318304832420793032570035762579400760455601400487159216431798577044734224 (-40810604075659555564783/10850000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤493) (j : Fin n) :
    Fin 493 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough493 : ∀ j : Fin 45,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h493 : j.val<493
  · let offset : Fin 45 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough493 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357083704388684939710394601566821056936281505729248629623700123530338213266213159832765255023242348586318776102218569737706061987772277041878166611427679480532950083976717533005961621062458049710693804165939131636273533583271622588686388936655104 (-2622023794957371156981/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339382496340143839175365166277024466681050354076431455678746421548116959669294031472565293466604345956725401575007618641247295678371492697133456759618279562137086428229162914442700458375950884199449844827568125454997209661941988200594482393334016 (-104327934738146507558403/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352211573780485008409622920089034897858677565734312003210529202854561488663642055767001629947478154772429462420066511789410610222407542702942736456188097644928645634696559372123207456505727046102220701284877147427257991995486696830925617357996288 (-52364368883702025924117/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335996681777192177187557640992176667063433623840311788133268617293396606829079246783212649446982760804778527692197219227174636874729542075102250923364341291468453691072303372901351503301996360309739335952576015919869646545040970645728007777763584 (-104222155904752031914833/27125000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357083704388684939710394601566821056936281505729248629623700123530338213266213159832765255023242348586318776102218569737706061987772277041878166611427679480532950083976717696538595384470617659689501531476228862241718915364578649040902886561779840 (-10488095136480197040759/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339382496340143839175365166277024466681050354076431455678746421548116959669294031472565293466604345956725401575007618641247295678371492697133456759618279562869928628151554933140831780715809857413333155335750103453430869286740654228366664378364032 (-20865587094025147072941/5425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352286172191953308876202372305426709082194164619415802398816115902847158567890767300335105529114154802765917638176833329064590892742937703399808715102753176090356108675753158288078416993408553807707195299762828286403225388238018345635931785064576 (-20946214098523621545567/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335996681777192177187557640992176667063433623840311788133268617293396606829079246783212649446982760804778527692197219227174636874729542075102250923364341292241235782302690813912555232902758342407537420518025683464537944236877868358229311173660800 (-5211107759866334191101/1356250000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 493 37 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 3315210110519150648959460077769018302334128539303491112140523994398062320052790499082857516144263925514103042419191162857440354334976394644896216084360437494666659749845401312982526502695436605885562037967741027442320373841205368228010046582546690 (-20714550066906120539547/5425000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 493 37 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 3338688137243457888646657982347660502501403418050974078283145131148891621204939168225778224088901999832638608213522056831956773026803798943603246763064213505564281357581501201282004846908141185954335712264677587697512143048471156532718136825651458 (-20861248382412279291477/5425000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 493 37 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353963933182832071925233701813795951608664901814317622624750103887976757681016585383928429121925648618860924833759189031529766443855512693861717841513178008760873435617535220714095724218734553011002868961797458059207921687096977718788703795765378 (-104783485817327649142911/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3349092193278603347586677784055465747111560848418475359046514872561600594618002013641250746213726654780784846008206187948364894439125255534677452970306648457959792803846525113094984446477748507608416239903700367917139181780772606052908493174591618 (-52315641640861156527369/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298186565484282816083778435693573614814410171908858281043634479669459584282187688793897288638005065354794072835172897525336314454760247250839366707791405424888462093123450612714309264038640497441057643248930196702594006451895299404929854926569732 (-103040903589966457396563/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313122605250756834114444072159763892550890832069102522014606378164517177108759248890156274846516907598844407294097315894151886585580565950204791490239183615666140865251148981133962300285493203062708373604050477428315568770805258793544495472656644 (-5175376566060193147317/1356250000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 3286743028511686300453753379545117322225939122575450091391503926385322560145805383195281727243722638664314779975422474757038234190974305202479884066871967059916342971399664731095390302237768949442840528965798260714719863788442576640647573480607874 (-102683390054413303772037/27125000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 3353652958869105223194671784684352839801631963693723634341000520845684570711083880821918549551044987880386669812513762775352960720620712195682898848689594843983590921749760065096099597942085276557655261379953511482269915849366553106208729589956871 (-52386883649843759518041/13562500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 493 37 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357892487654916348910365976310976664405131066044717575357014180795064900464468027669120312709595974317626545738070593882544310300525227521238617747322121582266382113256587424127494442144862697976827149874631686943833567699580175537151169976942853 (-1639159673307074079177/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3327577974945573851229872487737907924095381499410504405632020637878172917709660959409523975348360225449125155344926554867343019146695869545480488780137626824523172823962570834701494873609078329544695871294501349586399530873036401657101617507680517 (-25989785597781416174313/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298300442668268898183576639913679148018452527484262927637583141676134699205710331577031123211819996585376497963341256561001619942129587372035953548755929354541329830764602462183904382369110937881187459689385998984272088450318360169587435057836162 (-51522231586042814866977/13562500000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 493 37 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296868668897328010039018411701638927705085540735085406088580545713445900337457110934470984975058673066356735877056275193023423550905944686161242168105019450648766229901199458714004077146313174088265138567129383000179678807622778640569612582654081 (-51499866326629460441157/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3328458647742409765829119753813578192536218467834241792105945444230828251169937040795830880249165206369497365530352202119739813445672503773237349638370656724555072439039209131163649187156355344854473284675260491781008186120164577994416553550233868 (-209758609623871448082009/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2754794389096213455169841550479731993252668664044398301791186715213078206721369479390170968476918725885470512234595567304328675630902324738710375879037577280992531820636580414299880552128783501473799571974030735388736060734547479140475822633222274 (-52300939084694802418859/13562500000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 493 37 4 :=
  .split 1 false packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3255874289196472700924698758415861315480437351950693345053670934452567402964193761782686956391315426800182132608935200643698837681721146762834141110430498475749278280830503739300389084912734686914077956844723045842695987658386775984587862207447303 (-50859499092754404922689/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356341236609742300964245541061699566147011481772662119336108454610988002950833903690179816268978608740791038371160227230029554472599700697755378825473462941696367047394567824015913224037545578832158967312861755236674590295716834466820624283762951 (-10485775581001903246137/2712500000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 493 37 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 3221090357484972939308786161664277283346523262573768788175172774713455124297080238886216728770441369001659913934714146995600483965891688774285644431835945556480221164251298706711113625983934760007719368246771083669712510416136878348410319637135623 (-52276688198674681909203/13562500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 493 37 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 493 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3351768385243081238119669514825289771286160556605567032632206433151228561569379539329646034407362519072734246609759330446381698610315849629657387497292778542793776075494092127510415742160828791222081821649173021323579032014468028918874182322045192 (-52357445571218263223301/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318559407284309201945142994204798363361374084948956308236331846301876733819435600205265585570685220359236663002507282278655980851124578946124743248074880422233213447623275116030783091422169591677710109587044656798455806483177951134749129068331277 (-207354773661355611830907/54250000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 493 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3307725290365174187163462342241777639092361274936838274368817204736730774089341455580476539408344266468927119202879826317384650052347667944139310178626254936054118659546642594750685972675621517513829264075790514298916751430160273173045995379179792 (-51669455734439309879421/13562500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306234442153866803751119658616805535480112549310189159832237980504901727394422614853482122372484711965988326115132157497889290473215459010302831203790993882960519420077208748829927713774847772904400741129122231787880690193999440105060276091670801 (-206584671133710326996321/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2590650586682873337606609966803115661544986856750624625829061643892704479425607067712631507031401507203471486663902309159263334098481845299267618362818109768626543638362792878191742581475691049582521644098509959540267865127475729650355806246232338 (-104421086925749834241613/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2342071957542074289715313201971545779202717329362753062878248194669791476250280915436123772395814883590910034047677702618171712877463573079262830430669945450071071388429265590662339103111144147622302606475539070371891570679216736707244820288323856 (-25926938456910842598431/6781250000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 493 37 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3294463755723156966515994465452910273800648096832277524687028982381514445134775955544037005784485243069759549511216453746002463868221757969380129811007809780983033029141739139358961548403683598305215642343007310755680888115182610577604308628459789 (-205849197526331534073527/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3219303147288441020463611026995218531542093194582286766052114665857874385655156283510310730797048550929464505853607180520315583942137411520633351812387958564359858304240295621786196792140403439821961928504553467202036785735824227417394060028846352 (-207887112206620331043717/54250000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 493 37 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 3355401880076510125387008196142635911924182575953388760509052954039836880801143900588911607879960037460087990347580256621056121017213481742274760093577112461624594311404881948417899725439609165438772790273656884120638509468053056411245843061227795 (-10482841440400967565399/2712500000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297933389311284050143681325700593069058725346618638588342467085972968201587156552552772292949415114018524236297349565754677458576472288883139592363479091377625526125781687493319769373906999639965012542385997067532245240524695701950606031196602644 (-2959569720598048352739/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2109870180223879235519863453853528333501232238587114373999308176064297309511152553214510565513024240398218043172455613674776559221359070885000230348598019908892343418672197077875357182163332520516159561678693760404467239899857253859289998099280150 (-208979113834324543036877/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3172269838641358084264317285674378386734569522363334292392602576686286647584982578371297291197474870994286934496075280273137070470872448204358746387449305450087745645124200530522330842640842290307090120803792137432452912975061766696644711433978132 (-5155119687111135803627/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973574312909756829386716042434885456653721075056044390515839735291723960605127159015701071212310666670624762679536845570793112192734692518119820829579236374472873312493098382566494159645415300400255174063531030096450327256293341393430588258873622 (-104012968625684159368807/27125000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 493 37 4 :=
  .split 0 false packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2877784430635594031388689105784227381969305857857331966037986416297731598208779218565528582575836958330934508478731826122702713923681950486366431338337945586942772053702280157005404690420317847112345874569791201831103657195246330048659098284183683 (-209458884783209551177987/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2694974589741593408692111378177669495456580500570638477010182673574727302031765516510281975899695148832162962062062705281428789211027031744594198382647290502271787067165225193729854075278229667687409101147812112277204145554223004436162656596775043 (-103481011498492571019053/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1641530465411442340201622086226912484833551546096718174418615471834764315138518031001605403861129109503413146703162486122702254308590170547251738522983787527786626234090927607242945275390012215964934161046492190418265117054043068805757743466901635 (-51744204396847058316161/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2878536014840518570492259565662976628379606263056843944590624149769259531114660523562210685569672098170327604379272823111655779017472184158897958948656634210727163126865332053194715396606255821287907286139504719223834997670944678065190785857872003 (-52081801935324617861231/13562500000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 493 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3147304974933175920581927593329520674111047592408733614179307162759582987641929841632118252491400914150098268971979020199517295165882637773288186643792151409681746109842836123605049253593881766410932287580498635087815567474801027078089115235041561 (-207579622438428064541931/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036798718014233820651831979198597503736656483030525238934234279129022951621379579227564943612407598530148722615908672459319775183883135656032627830501811768794931570853290066872562196628623345188747838491161842781256544128241628228552412053352728 (-14914094401010248773097/3875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2251034494179495415596829509126565477440457994557629449825385638552055445107034656796572140932541997839262959512118584651740437476806424477083359146143745651343549789252164346727723025651597213007818103852353267052817544821281458617426731504247066 (-416188298599559761535457/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1407230112879018273225653672189033556887029906306321985176235573289273775724171936262326215294003866173492466591485267893831561946749337207165323221829459351821352052895497007138150598480887751281566054832177144809761133214372210075637374721085722 (-59335296425388369024411/15500000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2894276644317272933766482371832443174935661069968889078747786585096154790739237581346776793883251468539836114988044719094519968664358965744903759162138448596473313751856451490470066324594596813831231957300004813491592138555869588986984309532479619 (-104182167355767291387683/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2272071376448083889470187253827302262197184505107691275907436362044893235285509366989577869728260133813134687426612392502542291390075979254203867559089831963976557543131345028538630215098353742442195498251698798032490281251784794658155000674226307 (-209057247128379970908557/54250000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 493 37 4 :=
  .split 1 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302762594576571782898093813209548092967944652513393262356024794862876015200645370402484759953795670525756093283466163493713619494501792840177020485315661822774378247388031228315391362316494605202160191471288283933259978798239058558772302736859413 (-103183869284126386527817/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3092987511691456858319327826076711257173625198785002776830551891896843391949047081269936112674337769863071946233726011843445278375077042120297244670479442527015096498184292504872045916111358378800000967643714315176699242241584362538983387645432092 (-104053643199389201102507/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2750680510707372196406890875404960910788456559317852441904397400141110149631014283446869610725595177024700846607900091854153742726348440543457933215802607663465023214559454029913852294354956111763539034232561604833655432093310517497386512872325251 (-25656699484217508248253/6781250000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3320004282661734560490874744419633630641393086397090512861232198845927689668273858840445615192396467815569328333455199382479672344715769793652513633352454278370433342969040838414552297827246885492463255042190621962337227176264624680249513685549343 (-103722528377509266540051/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220435850193295478632429109462814123879846296082992393889653500918866729711886873252631281570254617809361342097512330740437785352975241986859486081599207808579633352263525867999329763318227169915616662648253290962255960589369920250205868873662745 (-25850192348308873185077/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2834509147200860868384784342363394750448404392043608100209560324390440764673226024084101658802195661214719894584071911153799069506135719210245850266530856653311528997767386774015955795416661077169954639745828216607984228401327523628630551351148826 (-51823297694189239916687/13562500000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325123598648714912440906127984697503811389526157091396062444178054342408701288121605317498821388295722509444704859036518778426226927037826993873022111066757222835785301364099884848197910069884280161092682530175852837163337033010698187898080157982 (-103882464148685657789371/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2427827754394390626052624143434231261081575356851451653280913241381445115197946074834830439666442931871222049575519304234108702431261867878855207305892770676828145388589577795040318138042399193862421796667512023728676145086690111792058971366502686 (-13102877306454314268109/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2674471956082507325949643289299314490731786780399373379341956772194597384257197643523644605001394215264238317705657503726509943886916940222609437192465506475444540909624885978763545922780892173695364958653847708959269588125001915254518134171009155 (-25749891954467014470749/6781250000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2759671182105129650808607608066307483846699720241156010120432802817628694907897479401372888647537661372795209210405482973135924666252255052264540546771157579919315750579329285370151008770459006390865453373883071792933868013254595040305009788342552 (-209353490362216936179067/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2423473749345171701954364087627817999443263260405626154792768885492895835546143007406271227933909728973480683736264066098874254439523343614131993107258519826599352534114615077889120207128467710989790358015369149258122056770428614265806777651155226 (-419555642741782041979073/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2771086093500141259950017990990369136792545925456607488987464849664396701627523158049652028697045539112722767625249898275694651207104145115939358363138461769226626708420083946021296929084544787235218237201621039010306790823841196570144738767372569 (-104479238930448671809991/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2475593919502737165845434840595747933297230995697654417015009968490592857289814987521041195488173595566939489731520118537873480336985623432304122510999376186348205805192810063665910041875061117304749235777172727334304493018178285875777701198881051 (-209160094345782824529483/54250000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 493 37 4 :=
  .split 2 true packedTree34 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3343103639097661858739318227527853947179357441565217525159436798298997579750014234588234751910206759067438955063395108966443766116282147872358595704550317229297263755692376712969029744013699577817932604191121408946079335540759779211645983432175904 (-208888385241079292575049/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3277361106157692423285416555230325753239732339232094054137779704549531454610842327653908174682099295455712542333159238570329447770204184053965489663494533452124218742744535942222630345513839133287009412768731606969788041582956596734742027978305825 (-208210781131741715518897/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1571805018053602349689309630291709687387364876371183681012250761611606514422179047407756089790864526228524239897332538497840368426858716238850455528157095559398206482493299358574806365164010804003268679072273454223118441245211500906941456709120290 (-59812546845593330986777/15500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2943302855777982761712927239130311280497800441666925388476678817499635930769922738009135162160307814807309847100792366726370707889775869231137162555900027293735656878901329707817345099309669015632935284347712439611528149099493278336695819013963906 (-104168737312906186898911/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3158502316310383290868792019929611975157695860813062014679396127195694122252224639915559545782973422747053288568100659557488740213714663623156783947751841676347691543962612069777674229858123246804568212436612057647293958783233504872870354220982564 (-51835272502106582042343/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1635429935472504388046650035172070185626051805317795616624219975347983823460104260260788129027363717850853745480767842242345776640308666694593931959071777076305415361034828970312779292917871574399972641193465800728692140949332972868189045939892516 (-207520168636750600989173/54250000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 493 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2694884545499818264976941014505549323304014133643378521526869344301174897716281041708564975653466244727170879971590431188644554838727828296415120424055347426532431761398112643591893405395756716034536773590362837594062336042855386436957479849537825 (-298695300226270054533/77500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2056369861313364244757376040174104405377114623028474458921923646570921376379321768940770146223308586912002697754943018270064738824387190921840272754631206594618585213336067875582964999634225301689870339186848323858246565384454327857523604710433058 (-419462070842420003245451/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1863823234672270062986336490335859142717734397809928029229935292547772569221449329821143340294301516128677854270507804369098989935754520610181879571040588430460549012763315232273243243500759617575483311859567399137157338741654915895657903375790369 (-104780937965805587735933/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1097204662815044440673927164465374388769524169133574350549245681767735381769108731436915507726157904256767325736977867813640726802124931486053651037908435731177963347488700649962810117213434730690634844850565178624069049002069314245123015152075042 (-208682851757150872666419/54250000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 934086744840975797638111508480533019287605995652080373570287611073156678476239685826366980065391817860789832435837450466659307172111573485170247628799059169485929539451791813643164268919705970809459321882819907236049837482029214318224650310152322 (-208702894334907062544299/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1122361544501348787291263855437835483141032155396078845214851182224850585333350852380257500356927281089661202793947531855896015574437130503221091474267914679092810834416885775003050740466424755055779171633841665484985942142319452758519483256258852 (-104776805059361578113413/27125000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 493 37 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3353216256017614234220611124983894795935095685863787056031751340581321734280584743815678536698952525863334987422308648748374546107966274934001034330422719381529716188760845194920621486556368700873113252851072352534455385676751055111675913038495874 (-209520251212023771532713/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2730721059755251871429024805608044096880232961794997035360144018801332784863357202965405678503611887141113842302717489172752449536117625835086606961525567664969435965463754496843971311675884109114461256328810585607077419177150202290684044766351490 (-205374072664281229106117/54250000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 493 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3273677991919987455892248184915389735885287990724987597610170905949328043234486365530559797923021017608223282396444920016758807996699950483434908553052391904688155886078161217733280672261157109082948922488051145464857206675261024240241529021014304 (-41315283578644213933873/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2910593145399873320171681806916302539536769132968025975242192777381552195236907057585125278582476420779133355352746167710004838324084107083873200679746230205454942367100472310822993578375287724600482715029157795860282683110356457793584748557988128 (-6720812817157467881/1750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2655389791826144880071279264753908534094968406401475427241100085902448069030893009413544971840164652024843920631356060199502359926997132511574552910230589332612308404073746846893857862114204324928518944924824612133339196041581686676965571963867428 (-416406394355752478109471/108500000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 493 37 4 :=
  .split 1 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2213967809401988918552201359079527800759440557002518155252617668311210327531592205690421954135165329918962494564771121348150325407360736554215777816604097864434682721904161516740928158439990163699977978856079175454556451199991117273414885659799840 (-209120225552861293071241/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1638651524133115520769073623728390092256332726318614418283271324998704208904861441788746828663105817009230875600692259062975170207524991977160966532673358734039291496413907531767862958790042052404113830251212826545702447444477503796156993989857410 (-209060419019354568312053/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2475353923077016872528635071489451871390050558880230275353608333542260106025951848294864989087067401059243830769009884795824993506883840049430186697189957555589374648190829971807664613003137415846045376612019782475910052350908943421206368134541600 (-417508431099010022949139/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1800919296313923379657631909225622087202139236549967197185437971011421419317440583994967565761505346532167844253543998250234598651254310633925004785336334991210653822061371872169200084096183724901698650595736125282125991426077564733468478862045472 (-8375160066491276666039/2170000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 493 37 4 :=
  .leaf (decodeClippedLeaf 16 1179412138299539137709771914495455008129828750400034158326811185536062584058727237110845089525425875002575192340742415138439510200497045248715837953486965370424916025236785340762456442846538878927034150047585990445780026311595323480215095698604162 (-209117085039263810323263/54250000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 493 37 4 :=
  .split 2 true packedTree49 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree42 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 493 37 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3320647042787360248773914568354983562117761481652626429952131725524822283204004723457368893354856223274273239934812344096027646745636907361715398121736133243797188530292469663736961325122339106032749881808775427661126945052874379339359997732409475 (-103742608744678324059921/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3025702609709913367032928438132170864926597588385546041126656499519181397508739523728525917103074038597234346518992860251441583155851700319603013933621239652996494465245207463839702481951025195957165153368532529022711891341621155180462444426641695 (-104853419343488140013951/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2452781079311972995631961681220735943497195722058001370281570056264423105743949596148998399887437201437287307710382411154106680105233261159472960920386466506537388497800402634689623595692467843055702430337607506461641361697406203916398538650894605 (-25775267592647087972501/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2528756045056235395546697397771285016033789698767369813588022269223454684053888862100584533566438302337176641195441258091376323941744776035897436265064005030658784356183107571495582032742793766525189234547738096147053274401954243373737054197596429 (-25810079656743646518687/6781250000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2904688644666489018862658531605146803062272271563362273267717546364743637019163783042783374539507136297276979407386277386614679336239130069808130433544006471631839623102811017104469227410161948075850918297001803713399609480964946264947516246409489 (-25890423646181195455437/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2417889912383987612152711435846586988552472445880818891310265616357685421376793388938740745301248068633514124301229296483899287928419438040107353925463056862373476118724691814175326341958227887098888148642330871312667066030857699140885902667366674 (-483283226613684818299/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2329113869650615970806310055428869530524858999993712893861220878106901084427483577402257487016848913160316486661212008473993612387497506751836226774104423820331678735947275311694603689618105316976683174107526525148296659560926171196553808140648720 (-13006035107262529128827/3390625000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 493 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2293446191604376550920040801754531003167205213406199800738655378677515959424925073449453209779504927107686745331933495318734576821836361517552739196981900046689350039228787818597192084224875184362563995062396486240096591923091706231379768008589585 (-14753222329375291113357/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1920647636918370339924709344041985173871163003216390211911001225485297613590272496307098282083087909166918392463648754422000315970314948794758403570091587578272606982284785210873048789244845664853242197289665805194659170590592485308703911400341633 (-14902104366354623449289/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1826551143793913309741205712147261768732454500917059349148341425522372196564574779614969359391429666612918821047878002998866173947508127028355703479584250821906201883427112379340940771911925047522617892059324413806416948127891653805365996508496144 (-50432581838244488115941/13562500000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 493 37 4 :=
  .split 2 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 493 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2163789073321646262854917542284210720314761054572923905092438255731704820558075023596513063018648448563284776816453349552792426309712973902429368468466403276974037938793942531704997068557740182696481828526213120900325555218560199169652435366265104 (-2097861414836813699953/542500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2537003675642560559317945623957497771922235552551990074810661820315607565546322531016545106448778398134008753745235181079463934987545982307651016488122605511715773119713732197059828034101067657964353466400049342655558420695564147613739944912752913 (-4146119367796585790203/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743517824303133800546216789095199341466790453698706016374220553145969699947779843634845230406861785704007028856263982403457739187704606712596315555531812611979824996223778728925092635292116213316189361411701091358240270108162472550576822516617490 (-209582576315730243286597/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1584167074014328360749444381012212637917791693554804125154812878654251500446564135656579502278365747769502121109770035732691039181145575358765473283626229297549086731650575783318304832420793032570035762579400760455601400487159216431798577044734224 (-40810604075659555564783/10850000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 493 37 4 :=
  .split 2 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 493 37 4 :=
  .split 0 true packedTree59 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 493 37 4 :=
  .split 1 true packedTree58 packedTree65

private theorem packedTree66OK : packedTree66.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 493 37 4 :=
  .split 1 false packedTree25 packedTree66

private theorem packedTree67OK : packedTree67.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 493 37 4 :=
  .split 0 false packedTree20 packedTree67

private theorem packedTree68OK : packedTree68.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree67OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree68 from rfl]
  exact packedTree68OK

private theorem numeric310Signed323TailsG0S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG0S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG0S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 0≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG0S2Grouped4Support16

#print axioms solution
