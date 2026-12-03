-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off02MinS15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T20:31:15.963531+00:00
-- url     : https://prove2.me/submissions/001a79dd-87c2-4a6a-bb5a-261bbfc3e796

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

private def supportWords : Array ℕ := #[400083300995695226520395041671899564887044765962837377242758733352042550618225122077284858076064982034692795078471845589271975979446561191724212716050772180362312396981745559772958946908258324240815397510725648455260824165332497105704704491928123838247512920056168104754395263566003297573790017869131065290580735529428805917747427008063564864613989747435355255943516174815811032294804247870665655802514619827503848,
  964552729151556570750009696823559195756411953123291734043681038690871720422959679433633660764253774130256034480878865858329519618889103238876177079938390735952488101626029939274859144461205726334600053562607134991959060749230927297062259898615739343308866942178353785977702228390998803041512733660155111219693823610080993686980807419543390665289849950744677695648767797022486040508378919618672129945618445464768952,
  969454017189419237637401375976488522575912703696616373335473216349349764073258775097848534407803426132138682680972772064220233261202562005821696568304700065173199308998274920869549261304405154155988029219479084685556391672151463381342542141469098607486362155183114222477495041345013513805235766138250791822439574090269644682949927426635334455819425583913008168654283070793847808923595942760925822268243346809166745,
  912035088612245087526854611606971969887762009663306401422956487457212696358873002888191618749771660270826910681845583254824868574177273830317714524006598155623837812138786189717809001249230961630255992702966350839187967893032644845155079522705084923254934342900942210527546678144837277237643978531019958096265767817278158703797794351327085030306291274740234998407487223576725951216748637231733951605115699573943231,
  979501403558404820614373908652269359597830754796280270920998214693510519290360650488981297108267579503469791296848126028482869837195308974761190210365515486401292398794610484511215266210231548004285316170122438236966455040033392386555657372544871809404241456451824395383255273621070531351726266786502432357806153837072169161201154916057032644588862532688439589726750556151820113987298316467888801005556757832695512,
  865173113820826390545729239484263120599834935902091935313365013103854266973694025327454801694486895147370749897913006685856235266853522344887988442440399294217937585526664081407819604660253706296115414145474928518115479794813697076917016299656316008821465453635570308815634519553081672447638166156897762625800181314359776016621696331324046940892239654770623211295536889404051786426947143177189854232831180926747123,
  967799011435058041236724226037341299088457380688742715999516524110885729677777285417078011068001694424361699200022340418686356207279022664028797037632967642324133351649703021428414874763449885136689006956163655365050760521184627876616812356414356525501014618387868337711364685904748481223920269599293756750278063734550179541851382871929102878947038884605437268842521724015054855074484598283566798458160510139222314,
  974539316998713357912838173266888849336420552787497000804044441720812181927739501983139345387461841927880659529386781626146200250692099537187808326140948283684123803368062938612649564604140834576490967705654924988855494414549370385504805597199306936754458433390239611396834001564924634110083753901246292264058947206716670712521301179541795032909257129061134133369863743096616227458158128357975089804950079147870297,
  53566747048755989736922800998836982362822616842291843219216980611066317207312760927485459627612267752885019134048781437075465392988645563155237083321298060092385052443494203144547665520801905818769554242681715136047775845133180445784]

private def model : ClippedChartReplay 128 137 16 1 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(81713/25000000:ℚ),(71473/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(81713/25000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499201940003/2500000000000:ℚ),(16341/5000000:ℚ),(582231/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(71473/100000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499201940003/2500000000000:ℚ),(35733/50000000:ℚ),(582231/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499201940003/2500000000000:ℚ),(582231/100000000:ℚ),(16341/5000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993616188753/10000000000000:ℚ),(291087/50000000:ℚ),(291087/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499201940003/2500000000000:ℚ),(582231/100000000:ℚ),(35733/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(530589/20000000:ℚ),(326559/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(326559/100000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(81713/25000000:ℚ),(744949/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970923834323/10000000000000:ℚ),(372143/25000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242737879873/1250000000000:ℚ),(331323/12500000:ℚ),(331323/12500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970923834323/10000000000000:ℚ),(530589/20000000:ℚ),(372143/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(744949/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 137 16 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3432279059429858879533782092407922547940093820211896401583539418745642996914424841911408094528086581077688636271687508513068586250590267414337594170725160040775456367741363756917917394199671586499991278163422054759756673122455327545896184318312579 (-31311212557845551343/7920500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432357825350347200400803214751985951983322617444955247150094635014563737423510012440182885284876620871021197678685639879350543409446852877843778231753075506257166433167327794237199593878288750467574162091678927272657976688341252163635302342242562 (-31311931598598596081889597/7920500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3431831156397875061290065343127297530145052552686888044901800366057216742667720187963778365708174031523698657099748450308131289977339308099013919249788431164958637280212015399953993564921352252616101267079159254921527191914284795591782618897760385 (-1252285074949796897357169/316820000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3432654265476365597588405314957403861951381734820976281607932709849869667999978587000242826447264485266884489576017324699470620623029323578196459256218925247319645675595701165109799166595504743408074824155144171298694765712272339219934231843221766 (-31314635859271034721648657/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432343655819677198241033398642553285557504619408423504183875106158456609150895086784483374217375296900092184042572056345064109113875331451943541816193494155646595706312802265944661473199102467095641354672563891988274217871249846243103832862273798 (-31311801675449744228298657/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425754459401148560140451724113483803206235179574913867635263726221039226534769555134766074799487951050823576808095483824230567076279328644497019596837494696095980299992759593326810015856659992202447664737323570460108075122426200786783916064420102 (-31251691413837975653530599/7920500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3432558490909686643125506994367939094595026630877670116926900183982915687140048915279707338369322733330980596712310757782823974159278391317555680175793089725369701905431656356622912443598332670021771276909422131283170381285728466203103680727789825 (-31313762168521081918018593/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432642648544970259501653629463559251269239618359830906883566421280167727841236152335511243679526976092115238907652105172065968638859677622977379519776419780096799100176581250627256281140070202620967988938105787420938984854786374213789286205141249 (-15657264701572208000199969/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432124679267578881418469318029319842194523051716342576081060522746026936929116015472624015652972118794726250424799901663391938507036590993173669403285093070355583431015767556392488007588220011410174859390576539025071513177372193355914640586092801 (-978431397216104120241207/247515625000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431403465784641568395258513984197418210097299821528352306988241600187408852338271950266765137699500803047291980372020919680642829008953278518272056155549498221926282358469662481108218439954536575012684043891662536931347267590883344454150614270082 (-31303225454858902041868593/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431080379647823555400685267179868189391780810118041075448931050515194468931650313369030113575300732234802892236158888411899770476777020635486738139132905122984811060261194227870431452006471222993708082289559521411240817743080965604191746960109698 (-31300277971701421256387217/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431289302084409677412849239609228881700721950182045960037195845170651913714896855579062490301434664052116387620901064196883952590299480732269124148365348489317182538006190509269658146860256385353637498332568524844128461414693129078151129768136834 (-31302184746228790625731407/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431018518185799857916461495747945404309045186253515359801743156361604281478776524845796370263853830107983235428492694966581456051061434360642614351035980503038886831387408118396668790429479193877169249156398347584675843336622235461386676806660226 (-978116078083117357865043/247515625000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3420877822673820624537288050836051521462303836037612943538995287107326703309607813513235443154642440252047684382401182671381698810379340173885280981323472917282064809607356910053017748128683154598190785933151805193491210692362726526155023332847882 (-3900900524015339324221761/990062500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432371708364771922654606621511987337096004158401314335092094501818476899800540900618915146455852072522269344439852509640876887142870276685756426535310154319820504344654477975545596053003815185780498781493937639075563516261721369879352234676027520 (-31312057586229876576568593/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432072507264028179520301862171760558375196962604895256136139812508806135130171957119042488583583556328821956978872295623452786816471609630402213911519938941413491910649618886066209063779470719951850366044027051791091270643194625835607392181350528 (-31309328174519669045968593/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431415030622173217357131571894470749391390624814972546403428490268274015849554141940619878147724396795506315552876628256043983053935075942834148790709345538161205055258533264515083784698744300626134447669380620477315437012888133068844374173708418 (-15651665180399919592695717/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431089183510629166927901071568061870750749068934396968547863896815130205614652500628014248240750141465032235540653603785290270268985210814756556521733368190686294460630735764619734521898260896455158946325252474794959829159129110488471360956842112 (-31300358291801911428760089/7920500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431876035260640262439814200251381126953080070965653670915569653830229804140437316194363422763575450030722508544671626206011759674523806448679454644411991948732877031220947884549469818466623004901829757516167375257784966444064790397246741516771456 (-31307537095286341457087217/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431719389015330254261632054597457914913012792451884078337734860410805077540105439785901447662231056358144817325221573482958093149130102632352875397441930275603737148484842135669705266997675217605945289072460198075108999416951117531503169403793672 (-1956631709356072527404289/495031250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431310712662002883484425276653190586052332800402908470361462458482752701605719478197693315060895437164604315183220764384120747460652415704565130726292677280353234700710809594824838591983467736386874191737615960483498488876359244616949168543780994 (-1956398730058831411470711/495031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431052040586483379692635222587697509367229215459208459970967057020082639366840142038105962854388838867502188676253327146065197857401673614830994824555653392589933562822639346358613135895429295784052714638880244538976126531215747061350972345659520 (-3912502400594965250091093/990062500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3419283776520392021624744900093771068057386267059014315976831560168485194943143168651497037231786684183589771953389955475615034088165044273676233861731775855887287473317350975216653211204443009147009270572943399254812988610972217806543223328153728 (-15596331310403918862567009/3960250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3431110698275948231605066446789975700781318452793185902070260575735994496410237911722512349606606889198583823078029021268472257710557886483813373530837630176224665428401683196899882459759935819047127451367618491119046027869136299379832881412223244 (-7825138722909019420903011/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430081167266284141135900927704073685941140294890971510847346541811772270229781456229245053963791011264127192012240042023163225082193169470860089314125028408818639361506853770489040849004299237064950683172369686999420991811523854392460963449401474 (-31291162415196642601298031/7920500000000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (511/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤137) (j : Fin n) :
    Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough137 : ∀ j : Fin 9,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h137 : j.val<137
  · let offset : Fin 9 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough137 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 137 16 1 :=
  .leaf (decodeClippedLeaf 16 3432279059429858879533782092407922547940093820211896401583539418745642996914424841911408094528086581077688636271687508513068586250590267414337594170725160040775456367741363756917917394199671586499991278163422054759756673122455327545896184318312579 (-31311212557845551343/7920500000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 137 16 1 :=
  .leaf (decodeClippedLeaf 16 3432357825350347200400803214751985951983322617444955247150094635014563737423510012440182885284876620871021197678685639879350543409446852877843778231753075506257166433167327794237199593878288750467574162091678927272657976688341252163635302342242562 (-31311931598598596081889597/7920500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 137 16 1 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3431831156397875061290065343127297530145052552686888044901800366057216742667720187963778365708174031523698657099748450308131289977339308099013919249788431164958637280212015399953993564921352252616101267079159254921527191914284795591782618897760385 (-1252285074949796897357169/316820000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3432654265476365597588405314957403861951381734820976281607932709849869667999978587000242826447264485266884489576017324699470620623029323578196459256218925247319645675595701165109799166595504743408074824155144171298694765712272339219934231843221766 (-31314635859271034721648657/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432343655819677198241033398642553285557504619408423504183875106158456609150895086784483374217375296900092184042572056345064109113875331451943541816193494155646595706312802265944661473199102467095641354672563891988274217871249846243103832862273798 (-31311801675449744228298657/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3425754459401148560140451724113483803206235179574913867635263726221039226534769555134766074799487951050823576808095483824230567076279328644497019596837494696095980299992759593326810015856659992202447664737323570460108075122426200786783916064420102 (-31251691413837975653530599/7920500000000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 137 16 1 :=
  .split 2 false packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 137 16 1 :=
  .split 0 true packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 137 16 1 :=
  .leaf (decodeClippedLeaf 16 3432558490909686643125506994367939094595026630877670116926900183982915687140048915279707338369322733330980596712310757782823974159278391317555680175793089725369701905431656356622912443598332670021771276909422131283170381285728466203103680727789825 (-31313762168521081918018593/7920500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 137 16 1 :=
  .split 1 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 137 16 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3432642648544970259501653629463559251269239618359830906883566421280167727841236152335511243679526976092115238907652105172065968638859677622977379519776419780096799100176581250627256281140070202620967988938105787420938984854786374213789286205141249 (-15657264701572208000199969/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432124679267578881418469318029319842194523051716342576081060522746026936929116015472624015652972118794726250424799901663391938507036590993173669403285093070355583431015767556392488007588220011410174859390576539025071513177372193355914640586092801 (-978431397216104120241207/247515625000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 137 16 1 :=
  .split 2 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 137 16 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431403465784641568395258513984197418210097299821528352306988241600187408852338271950266765137699500803047291980372020919680642829008953278518272056155549498221926282358469662481108218439954536575012684043891662536931347267590883344454150614270082 (-31303225454858902041868593/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431080379647823555400685267179868189391780810118041075448931050515194468931650313369030113575300732234802892236158888411899770476777020635486738139132905122984811060261194227870431452006471222993708082289559521411240817743080965604191746960109698 (-31300277971701421256387217/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431289302084409677412849239609228881700721950182045960037195845170651913714896855579062490301434664052116387620901064196883952590299480732269124148365348489317182538006190509269658146860256385353637498332568524844128461414693129078151129768136834 (-31302184746228790625731407/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431018518185799857916461495747945404309045186253515359801743156361604281478776524845796370263853830107983235428492694966581456051061434360642614351035980503038886831387408118396668790429479193877169249156398347584675843336622235461386676806660226 (-978116078083117357865043/247515625000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.check model (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 137 16 1 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 137 16 1 :=
  .leaf (decodeClippedLeaf 16 3420877822673820624537288050836051521462303836037612943538995287107326703309607813513235443154642440252047684382401182671381698810379340173885280981323472917282064809607356910053017748128683154598190785933151805193491210692362726526155023332847882 (-3900900524015339324221761/990062500000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 137 16 1 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 137 16 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432371708364771922654606621511987337096004158401314335092094501818476899800540900618915146455852072522269344439852509640876887142870276685756426535310154319820504344654477975545596053003815185780498781493937639075563516261721369879352234676027520 (-31312057586229876576568593/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432072507264028179520301862171760558375196962604895256136139812508806135130171957119042488583583556328821956978872295623452786816471609630402213911519938941413491910649618886066209063779470719951850366044027051791091270643194625835607392181350528 (-31309328174519669045968593/7920500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431415030622173217357131571894470749391390624814972546403428490268274015849554141940619878147724396795506315552876628256043983053935075942834148790709345538161205055258533264515083784698744300626134447669380620477315437012888133068844374173708418 (-15651665180399919592695717/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431089183510629166927901071568061870750749068934396968547863896815130205614652500628014248240750141465032235540653603785290270268985210814756556521733368190686294460630735764619734521898260896455158946325252474794959829159129110488471360956842112 (-31300358291801911428760089/7920500000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 137 16 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431876035260640262439814200251381126953080070965653670915569653830229804140437316194363422763575450030722508544671626206011759674523806448679454644411991948732877031220947884549469818466623004901829757516167375257784966444064790397246741516771456 (-31307537095286341457087217/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431719389015330254261632054597457914913012792451884078337734860410805077540105439785901447662231056358144817325221573482958093149130102632352875397441930275603737148484842135669705266997675217605945289072460198075108999416951117531503169403793672 (-1956631709356072527404289/495031250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431310712662002883484425276653190586052332800402908470361462458482752701605719478197693315060895437164604315183220764384120747460652415704565130726292677280353234700710809594824838591983467736386874191737615960483498488876359244616949168543780994 (-1956398730058831411470711/495031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431052040586483379692635222587697509367229215459208459970967057020082639366840142038105962854388838867502188676253327146065197857401673614830994824555653392589933562822639346358613135895429295784052714638880244538976126531215747061350972345659520 (-3912502400594965250091093/990062500000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 137 16 1 :=
  .split 2 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 137 16 1 :=
  .leaf (decodeClippedLeaf 16 3419283776520392021624744900093771068057386267059014315976831560168485194943143168651497037231786684183589771953389955475615034088165044273676233861731775855887287473317350975216653211204443009147009270572943399254812988610972217806543223328153728 (-15596331310403918862567009/3960250000000000000000000:ℚ) true)

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 137 16 1 :=
  .split 1 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 137 16 1 :=
  .split 0 false packedTree12 packedTree17

private theorem packedTree18OK : packedTree18.check model ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 137 16 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3431110698275948231605066446789975700781318452793185902070260575735994496410237911722512349606606889198583823078029021268472257710557886483813373530837630176224665428401683196899882459759935819047127451367618491119046027869136299379832881412223244 (-7825138722909019420903011/1980125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430081167266284141135900927704073685941140294890971510847346541811772270229781456229245053963791011264127192012240042023163225082193169470860089314125028408818639361506853770489040849004299237064950683172369686999420991811523854392460963449401474 (-31291162415196642601298031/7920500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 137 16 1 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Signed330BoxG4S15Grouped4Support16 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (511/160:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330BoxG4S15Grouped4Support16 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model.core.signs i (model.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model.core.signs i (model.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model.core.signs i (model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG4S15Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG4S15Grouped4Support16

#print axioms solution
