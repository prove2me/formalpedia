-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split331B0S11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T21:25:35.473677+00:00
-- url     : https://prove2.me/submissions/399e57a1-aaa1-4ee2-a9a9-b70873b77297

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

















private theorem receiver310Coefficient26 (K : ℝ) (hk : (602896791/523900000 : ℝ)≤K) :
    (0:ℝ)≤(44257/200000 : ℝ) ∧ (44257/200000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (44257/200000 : ℝ)≤(2*(602896791/523900000 : ℝ)-2)/(2*(602896791/523900000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell26Anchor0 (p : ℝ) (hp : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (44257/200000 : ℝ) (3/4 : ℝ) (8493393/10000000 : ℝ) (30213/400000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (44257/200000 : ℝ)
  have h2 : (⟨(44257/200000:ℚ), (44257/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44257/200000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(347/160:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(40/87:ℚ), (160/347:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(127/87:ℚ), (507/347:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1337205815131/2500000000000:ℚ), (5358449165189/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5348823260524,5358449165189)) (right:=powerIntervalFromScaled (3/4:ℚ) (5348823260524,5358449165189)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(236722871041/2000000000000:ℚ), (1185744423519/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2236722871041/2000000000000:ℚ), (11185744423519/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(2943464669649/2500000000000:ℚ), (5889440517993/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2236722871041/2000000000000:ℚ) (11773858678596,11775603917889)) (right:=powerIntervalFromScaled (11185744423519/10000000000000:ℚ) (11777132339189,11778881035986)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8489770776569/10000000000000:ℚ), (8493392245467/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4011617445393/10000000000000:ℚ), (1004709218473/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4011617445393,4018836873892)) (right:=powerIntervalFromScaled (3/4:ℚ) (4011617445393,4018836873892)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(887710766403/10000000000000:ℚ), (22232707941/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(150729218453/2000000000000:ℚ), (94415554611/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8493392245467/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(94415554611/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell26Anchor1 (p : ℝ) (hp : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (44257/200000 : ℝ) (1 : ℝ) (186727/250000 : ℝ) (413199/2500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (44257/200000 : ℝ)
  have h2 : (⟨(44257/200000:ℚ), (44257/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44257/200000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(347/160:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(40/87:ℚ), (160/347:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(127/87:ℚ), (507/347:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2212849999999/10000000000000:ℚ), (2212850000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12212849999999/10000000000000:ℚ), (12212850000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(2677705998001/2000000000000:ℚ), (13392076672047/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12212849999999/10000000000000:ℚ) (13388529990005,13392076672044)) (right:=powerIntervalFromScaled (12212850000001/10000000000000:ℚ) (13388529990008,13392076672047)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7467101813173/10000000000000:ℚ), (7469079882157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2212849999999/10000000000000:ℚ), (2212850000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(1652357624727/10000000000000:ℚ), (413198835431/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7469079882157/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(413198835431/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell26Anchor2 (p : ℝ) (hp : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (44257/200000 : ℝ) (4/3 : ℝ) (6037301/10000000 : ℝ) (3330239/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (44257/200000 : ℝ)
  have h2 : (⟨(44257/200000:ℚ), (44257/200000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44257/200000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(347/160:ℚ), (87/40:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(40/87:ℚ), (160/347:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(127/87:ℚ), (507/347:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(3732423203701/2000000000000:ℚ), (467392523221/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18662116018505,18695700928840)) (right:=powerIntervalFromScaled (4/3:ℚ) (18662116018505,18695700928840)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(2064823171577/5000000000000:ℚ), (4137078180039/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(7064823171577/5000000000000:ℚ), (14137078180039/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(16563693026179/10000000000000:ℚ), (8292009032757/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7064823171577/5000000000000:ℚ) (16563693026179,16571281506501)) (right:=powerIntervalFromScaled (14137078180039/10000000000000:ℚ) (16576412203525,16584018065514)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(376868861051/625000000000:ℚ), (3018650485793/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24882821358007/10000000000000:ℚ), (24927601238453/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24882821358007,24927601238453)) (right:=powerIntervalFromScaled (4/3:ℚ) (24882821358007,24927601238453)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2753097562103/5000000000000:ℚ), (1379026060013/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(1660090788147/5000000000000:ℚ), (208139884299/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(3018650485793/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(208139884299/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP127D40N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114249074312, 10114249074315), (10228906074487, 10228906074490), (10343969302308, 10343969302311),
  (10459437079559, 10459437079562), (10575307747641, 10575307747644), (10691579667199, 10691579667202), (10808251217751, 10808251217754),
  (10925320797337, 10925320797340), (11042786822172, 11042786822175), (11160647726304, 11160647726307), (11278901961290, 11278901961293),
  (11397547995876, 11397547995879), (11516584315678, 11516584315681), (11636009422886, 11636009422889), (11755821835962, 11755821835965),
  (11876020089349, 11876020089352), (11996602733195, 11996602733198), (12117568333071, 12117568333074), (12238915469706, 12238915469709),
  (12360642738722, 12360642738725), (12482748750380, 12482748750383), (12605232129332, 12605232129335), (12728091514369, 12728091514372),
  (12851325558194, 12851325558197), (12974932927179, 12974932927182), (13098912301143, 13098912301146), (13223262373130, 13223262373133),
  (13347981849190, 13347981849193), (13473069448167, 13473069448170), (13598523901494, 13598523901497), (13724343952987, 13724343952990),
  (13850528358648, 13850528358651), (13977075886475, 13977075886478), (14103985316265, 14103985316268), (14231255439436, 14231255439439),
  (14358885058842, 14358885058845), (14486872988595, 14486872988598), (14615218053893, 14615218053896), (14743919090850, 14743919090853),
  (14872974946330, 14872974946333), (15002384477784, 15002384477787), (15132146553087, 15132146553090), (15262260050390, 15262260050393),
  (15392723857959, 15392723857962), (15523536874031, 15523536874034), (15654698006664, 15654698006667), (15786206173595, 15786206173598),
  (15918060302100, 15918060302103), (16050259328853, 16050259328856), (16182802199795, 16182802199798), (16315687870000, 16315687870003),
  (16448915303543, 16448915303546), (16582483473377, 16582483473380), (16716391361203, 16716391361206), (16850637957354, 16850637957357),
  (16985222260669, 16985222260672), (17120143278381, 17120143278384), (17255400025995, 17255400025998), (17390991527183, 17390991527186),
  (17526916813664, 17526916813667), (17663174925104, 17663174925107), (17799764909001, 17799764909004), (17936685820587, 17936685820590),
  (18073936722719, 18073936722722), (18211516685785, 18211516685788), (18349424787595, 18349424787598), (18487660113295, 18487660113298),
  (18626221755262, 18626221755265), (18765108813016, 18765108813019), (18904320393124, 18904320393127), (19043855609112, 19043855609115),
  (19183713581374, 19183713581377), (19323893437089, 19323893437092), (19464394310129, 19464394310132), (19605215340979, 19605215340982),
  (19746355676652, 19746355676655), (19887814470609, 19887814470612), (20029590882679, 20029590882682), (20171684078980, 20171684078983),
  (20314093231841, 20314093231844), (20456817519727, 20456817519730), (20599856127164, 20599856127167), (20743208244666, 20743208244669),
  (20886873068661, 20886873068664), (21030849801424, 21030849801427), (21175137651004, 21175137651007), (21319735831154, 21319735831157),
  (21464643561267, 21464643561270), (21609860066311, 21609860066314), (21755384576756, 21755384576759), (21901216328519, 21901216328522),
  (22047354562893, 22047354562896), (22193798526492, 22193798526495), (22340547471183, 22340547471186), (22487600654030, 22487600654033),
  (22634957337235, 22634957337238), (22782616788076, 22782616788079), (22930578278854, 22930578278857), (23078841086834, 23078841086837),
  (23227404494189, 23227404494192), (23376267787948, 23376267787951), (23525430259938, 23525430259941), (23674891206734, 23674891206737),
  (23824649929607, 23824649929610), (23974705734470, 23974705734473), (24125057931830, 24125057931833), (24275705836735, 24275705836738),
  (24426648768730, 24426648768733), (24577886051802, 24577886051805), (24729417014337, 24729417014340), (24881240989072, 24881240989075),
  (25033357313047, 25033357313050), (25185765327562, 25185765327565), (25338464378132, 25338464378135), (25491453814437, 25491453814440),
  (25644732990288, 25644732990291), (25798301263577, 25798301263580), (25952157996234, 25952157996237), (26106302554193, 26106302554196),
  (26260734307341, 26260734307344), (26415452629484, 26415452629487), (26570456898305, 26570456898308), (26725746495324, 26725746495327),
  (26881320805860, 26881320805863), (27037179218994, 27037179218997), (27193321127526, 27193321127529), (27349745927945, 27349745927948),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP127D40N128[i.val]!⟩

private theorem supportGridValid310SharedP127D40N128 : supportGrid310SharedP127D40N128.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords : Array ℕ := #[870696666256646878871650438043232588894265222097970237960292119478734729001743461514552038097355846267806966290544162325605479947624407036004192695666614935691995602229632367439490711226931739856325849172129138750460358339975489280218000696108700432190289341651899593070493414461365585795383448117729027697341214773070911166505387228668094504883293105265487623118208592827803152552541153713021965417435226600253540,
  388366587812559152598595911326209540441780481380893506036057290735329181969151143592052249128259440298456917777379280731723695257461824255343612326885634071686544728944128199091778211073043079933734231539699717449419296196351818345242547147571413203251381353173924314632708207356803231787618108755553135582763731179508435707909308619037339711685518525723909188247906174135323415350571026133819420197973642394661611,
  927903225563789774138456604913500756350299645818471229029891443435295487526953891154511882284649467599636255474190910920117320063509975213256761864655049613424912505231739886914683558637389924169325464454717702498393384919426233153995689229468591190977878410661191486030525549325874528492711617288736413330836236530193866470455611323894583776496398687847534449579841193751199406477627438432321807993523818680268445,
  937840503413784262905378298283542790229228944640613302946441925137510463858379230878714242485344367872593019468258830553035417469285226629972771667205205131524971238631293525290575834969202080427858866069236923565520337103497182171191698371035959848946913826602567640433403283510000371279183963464453092393079424292244153595587832314102641744714064482106399576093364958747268060767262960735032952141717042956824618,
  951501513579427679004684763166198941223098466267845778417927613455397558490679883464693806088094316673220304986573817591865600818929364513717067267901317398054214919045309415668460473797783489697941060439720301176445875342234777835298217515952212719025339600945913722489283117032982587541937312535643228320512666579788514542299489115620459957630714712124512150076082350160328185030644729046245104997090654015138691,
  948876979831055097401933665051661575047497441823961796545736154476191353466028399363254340877434763189523525791251644130558296718914868765978562877863961324006126163744784104893518276904329569848269066230958409303697076037135146055154253488579506670081757294424601781649882561286898834588862325646512759922557897267564902589813669407489847641806524443822714152029500325793944328410023845400630139487440631788976366,
  1006813538517403695352925675857359840418971568725305546026037069139336867169462197269754225735612514718912919515559415661032254477682198416094768341135556387727956025583838903571983289326882823635735202533353468062403695376907683128468916756217138880199176483461894649125723144452391021082404362324165671360162804894633144520204356337784962128941711797540288146027085572922023623751683754422633974111376990999989148,
  937289832283015177135011084889758879861079972050739531770179344461412082277310248978317945880735338025906644000606409405647936224060182175177871541940258836607413497829338717614153195471765314061391784876284490062295366778103495382230224836429241173964350419942526397241767643908224057915381682104723473233503391308814043292303412268763296926094849177128214123555138086572756370424484807146398746274826134638528294,
  921278453629927392160255335391331677864485457216319273200317665784646802378868745788373042088495848931186992192098610637072013164237675308771815490236878389337355011777918185087399129447675182866129481638789979002360916666525922396998183892876846183853622055601267245022167799599092695965322646223896290345160343732559892755180479617241126918107356326564658290969541257350418441797713513331902146371499421570483381,
  922709550231250487955408432829888216972590235072404113954517648609317166505549652386745322832143337888245736699206346074603584425047009756994996240642079614111483151820754358338911077815836038994678642461044268768431026978784869204279797012012783820152901540715316164271913410543080344036332364055208858338822325661901142000767234065368298557227381774277800198789108733686961622062341316989609804432258195809145226,
  528956038462860174237006145367340057182447838182274736558875297986920128793683267632982816724011659812263082910912413434731475089855355724702646053376284742580613865925945049770767352934903493747871775687730535449416859247692728502403061455373751588471251128603894132695218993360642205144139488122808716568221385957049816079709767604643188468914040853886439408749243512865877189502335062678018054823811947992047989,
  1054142083030301581273944560149458257537209086653223160104313405980990169731983084025200540773823450204053213845697598423582361439134652918944749083008957919034890704947539352746307090367395964239731434640425668840386693057657321444547755977022834473152186264304327555343273934893685788468957792514349850045017244665534236747581618499628621104237762186994773339447455449659342507926133570682898191944728650990979159,
  1119563363374435711277883752464741969853129743368812629545300726122815715437284166797782672956727829487217279720994522790359679771591885908480645536759150009969693169143468737403020251299018483030521793400840291772565816140752877582650032239956606648368850397232037540269596544123284831948784951885671004948802928428095560431585250239808460330182313184189394280783196779818364935183026138559380987098146947424373485,
  1157395364518049799808926109655259056169369853993903661690908407414310573406617964740523529403330111048349388626152319070551102156632532451038393557641066260145747104217449921514949588532976158061873335028471613111318435346994464831027918439415407407656360915672128796251285321920883211722230014963458287167747147390766219169821254933688325984652504488124583389557012820430996132105313709809949491008477152049689483,
  1181860844174564388887723480034704646279635355353095843154055857105727448229327404149393829748872966303602920711347500288572758367829353248713820943737070947283924064274156904021128237304647600171226956149588949686407152275100274342682539731547750211311793881144492876109878927133920600450413935837974212155014402413039135885242297170633599644989560616799986135114071678769567685051153013277625115805243842576292229,
  1185206108604504205725547555363202870018918739394686733787306967578061875074857876796692974633235757428643133396886877458444809986712174406936188540749992114683330656655920406756042896677480660755107824358912436726742061331137447459548403240950392427514160215571371725583445317721960492090006939546014460993867743115262241509166253052814732836389490890168938676372436757797151412567667858815678444803419055330339336,
  626893162088467416448089089080808190227904763117326381428388350836499751126347793325235302061169597702069865555154027258166800093592940090672946419746672854794114414203942907875174561667557240194723465334908662995179873743637342622175910421819320942184419979092985272459978907082185981615867419261185456860953784575547281359012439085766611968640390875189926179724756640272208575882326938979623993901513809371168428,
  614885333068522999132308096256294680355968897045470084987423748749726964966559802396650349483710731780895082176456291852337133333649046830622948821199829955544493801672946854290687929615805233866245428088972249193640031003619638408030544473059518370484983924085514697653460524421011763695818432078750072492355856436252111356773881839476580952345068438640342840100601781986846842549990545870893502815411656192800662,
  1133068593645131853805396700028381785239634415671718448573331810450352046264947616368994123799576412866930553656434469759455631844620097888836243052543399895206481210735666766190150881904520598908307136795759297351404308440440217699298604900073131286979837403234151521646514848875888927124088393345083448820271476694652701954342499020886182283616875360894184333003511295701619138141924063347586964829695875081831506,
  683279301381437622980483027399267232423442437395482451385136499851490096112243084357332803691246960446514476340503845292682616190297342359707166614920685657061512749819238693330771548695223416000667975080796281852734725801793862882303482442938380388890888879813196996444258781128679611905590617150218479603944143337423701937311175032535798146535589354503455688991252045030707648039192471771743450243789094552919083,
  666409061928531386810848215662916396174155474057264268528271607230768031304970182967669508167058534951177715533906145115799109792345091979985192066907498098246750237144956964380976807413976106669681172540623141794204395341011667961022892677735368328679992645433321526772003128035515594000745828699670550528834716762527273579758032912744512319571078605887526800835078578578839129158420271867162696601645601128737541,
  597151282222299111216765301801975528920255625899713810600841236359844059546916388017363082293660324398384932150169235950279758168901589499186531098976556021309740115624658330120115820646796162724183858450890243820092490559147690542735538184267457765241549733307127184923045156024478904122248448978313052909988318607245927349283045787263694985381523530497886205109308076470515204466889152515651208165143401933015452,
  614890598272878440302118857089274557947428686583486165710330413509808036167074098385940842507146612714628652705164425904381263225842839191623746312124728689023313222569769255687293694596603446617320952631970864451121257947832653306314209593341183010925920893656234078613984345723998129299727330445330632365037996494977641740055031533052211538625828154470320783066731330015849524320832197378907006061290041027441218,
  1004246246120909762753148732524635191103320963925192382070700847380275953874385406059868247209374926289453303446700179176585998590744167473943135293398576293968596038289075344888036200390559912454757037387969372034376725735497032329552655760606394156065400798216989081799749773304029633882496534568840439401335117424771531500163819163572404113405504046809996194437202220411848944929277469399833023416259218331291426,
  1130073037057489665156565315953834052084850441921030887603691325117073607208963279971924771347449437826096529128086721853992901407141305002675944164568077667035150936095031427671480550195127190555008211828525708201960694013494808457854080616707116226176848481374813720932771544492447680425202672777439832868790579301646367337438728690175967755893802814232485532458998027015775206328154785061964375634377302042361544,
  430459611104929163241139789003111283237106484100889486885274970888660998345034847308156031580443541460423651154728562669100413178477851672611620572721753217165658881683689640464199045017270611428777709402670463565304260213458523276535222770073069462333775710863260037849077652439560667029993738290665165157303498191494477272937758761864459766166530562017293550796385272421760644509216008356831491493745142022460196,
  1068943319571376934577952305342373544682793478470360966105933554417585616951630086989360058989051727511780521997330024520466324502560825693130925849511208647995780900814487385713048361995260072720004305999853327002139912795013364982288449340548309800064740886523783478873762882433631686358341360163565898384661675888454232052209110507570709897176817170385329340990488335518058290049187141381580495214750245762285230,
  482351862234475690720854655291861256096492625174445949286624962206507259694357745876846563239413311212850605388073533422407210557923456533045568809660218371810425374618214116062362769140099850321630669788535149103241654028562487856900902760467060999840402192125300233641063360078359101701817556541488454560324298616371903922800506749335956124774474743862274064974355238805668430609704130223038210394109760696682691,
  615209495792497583125435924188352079811261634406962333742569081657196350392575382952350553126026022366275055759574815387154699632712745548739451018826314524424917455881124590428239277883428618140039993041790290239515769265895077401969822854689774409320839431171417488183132445655035824564041386018468372562701579770787361904314190673816625869464829130423405816317932033981048754372261894428494554279943981643502253,
  1002111488281970418470975648075176351926544202521337517556034504504847484241892870851852617988181209086587643517925467426945456959855902806608678819831565711346433193226817559162305643631684586579190719766066079698085977425882153925149006313719374243741044566947911871060927069665357448068447562241640554026228003174367713187097024250429406324120018782568396120244542396869830159330304291161039357110349702455080496,
  765232712562154722114279142816841380838064217959483860308028843881389644742692342567266782086600882139613384802587936077286540151173664382296957153741709944006590622816867871008510473591329914592695377835231532816357148266659154289635268818879929700566238890307211245324814303761946712267930923011507795299762143179718552739311130501158781102505479069744794442084716500012426827034163236351031097540830227180485735,
  945949472353634831794352404372520038267736269899620125441099154037713586528476263673048070294083514166282516581151765783627493910468476532848051376656676356472216868984859709552185999569740751708989694190936431358757335019798668028050796723083966109237625568921210378918361595785811664982293229484096438049933531699094100577059711986389722005844643867415167275792670307203468406269129543587969454048278817070956988,
  809098671017507516486348700340549054396497110865883145756113547563348656023979268259391975026368407610250277657096540564716448019594020764531609014191986251935507451827043000068137446850495837365027100655913058831677922145881213697989834933780720140391651457625496054076918945495757092651269558873720731567327011813553692744145242988429589383607908426483347920483769785116170839351868329746314461352987598833160967,
  268136001466278499262268861384406736945931241443584846116759697661822458335288367740066965962747376070227610211635055253703059259933664399649657575159351348438391099726319534665905521060872794449342253173143541302902911501265555544232874664996712290026954889390826633428350455526698503]

private def model : ClippedChartReplay 128 539 40 7 where
  core := ⟨⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2168759401/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969814801497/10000000000000:ℚ),(17261358653/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(107530289/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34490484767/1250000000000:ℚ),(-12909760933/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987988996371/2000000000000:ℚ),(34490484767/1250000000000:ℚ),(855887407/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4869683220429/5000000000000:ℚ),(299493795251/2500000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(338354031359/5000000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2436025060047/2500000000000:ℚ),(148563447793/1250000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(148563447793/1250000000000:ℚ),(-109864975819/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9500533265793/10000000000000:ℚ),(148563447793/1250000000000:ℚ),(27973678257/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(338354031359/5000000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8231573288357/10000000000000:ℚ),(2106780743003/5000000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434706385759/10000000000000:ℚ),(1002607097151/2500000000000:ℚ),(53585010511/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4869683220429/5000000000000:ℚ),(299493795251/2500000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(876508157727/1000000000000:ℚ),(157327245409/500000000000:ℚ),(63181318149/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9500533265793/10000000000000:ℚ),(134581742579/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7392200232547/10000000000000:ℚ),(631616817727/1250000000000:ℚ),(53585010511/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651089823703/2000000000000:ℚ),(523710706981/1250000000000:ℚ),(3028986637/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8780964155289/10000000000000:ℚ),(195335508593/625000000000:ℚ),(15437807751/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7164556710531/10000000000000:ℚ),(660072257979/1250000000000:ℚ),(15437807751/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7164556710531/10000000000000:ℚ),(660072257979/1250000000000:ℚ),(67812730637/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8532102988221/10000000000000:ℚ),(195335508593/625000000000:ℚ),(27973678257/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8231573288357/10000000000000:ℚ),(2106780743003/5000000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1445264795339/2000000000000:ℚ),(631616817727/1250000000000:ℚ),(47527037237/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7999944229041/10000000000000:ℚ),(523710706981/1250000000000:ℚ),(27973678257/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8899048581861/10000000000000:ℚ),(1449180779/4882812500:ℚ),(67812730637/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438226320031/2000000000000:ℚ),(82093799597/156250000000:ℚ),(3028986637/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8689548890317/10000000000000:ℚ),(1449180779/4882812500:ℚ),(120187653523/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(876508157727/1000000000000:ℚ),(157327245409/500000000000:ℚ),(1446792327/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394997637241/2000000000000:ℚ),(82093799597/156250000000:ℚ),(120187653523/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3582284030163/5000000000000:ℚ),(1002607097151/2500000000000:ℚ),(1484478367477/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2130852124421/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3582284030163/5000000000000:ℚ),(1002607097151/2500000000000:ℚ),(1484478367477/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8268830129907/10000000000000:ℚ),(1002607097151/2500000000000:ℚ),(47527037237/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7597075362949/10000000000000:ℚ),(1002607097151/2500000000000:ℚ),(525985532427/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1438120181341/2500000000000:ℚ),(56968763979/125000000000:ℚ),(19169856701/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7870611727807/10000000000000:ℚ),(1449180779/4882812500:ℚ),(649843888301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6306852497989/10000000000000:ℚ),(631616817727/1250000000000:ℚ),(649843888301/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(111201642299/1000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩],![⟨(4018836873891/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111201642299/1000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(4018836873891/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4018836873891/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8493393/10000000:ℚ),(-30213/400000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-186727/250000:ℚ),(-413199/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6037301/10000000:ℚ),(-3330239/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 539 40 7 :=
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
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389858662329897129955885890885036079556186903497620291315721118739140260988393306398992149530975968945988471243817751186878803579772878916907202244239723694833890590602828420405353274953827771778304478183807505070920873640158710254261670686527744 (-10227387062096449472131653/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389224706067077478368277188039211387735008951390839796814970809493452691626093614111403628519519863665716607219867428745384745454574623589548795049765798342488138891704075127279929610843991186114256504776585656373573128295425459997015318124597504 (-10225474483588580211889629/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390171590163478255101842602033781600917489181848072729767750256237780147105925031029875923805628184987448731583161555710085737416655836731004012801526565898326202822455082447149420763295658527637450020803204675718093148947257148054871035175653504 (-5114165551659595857830811/1309750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388666911031608537608215801132397791066342114392929273680649802623841376864861194146624807185042131549883752092917875789065202244364545192841853903933207503569709197312290142545031280924254776091208545460563501061135405444814992122497566332719363 (-1277973952225595917171803/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388336271284690714164245967737803891947560901838217251005876259799103323478174989696403464072009978290941797329493650055951476326032412434760010451375757346396593901007255830547670566864639562716639113798314657048271833857444975827786486588936451 (-1022279384416503755987607/261950000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379389749435618843315264707213324443002853884346521067651233398751716826058300789316250665242416364443745958480749034502525091042663022192642770171299910593961183063369513817966324467625762529633433946901143374315567087957500817701012975367524611 (-10195801955770571023818813/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379762637305232480810229258735018340543257667370442300269838423783495413516906057468513753934719684595381243697133792804084578731040723175036424997774230665439655633355205784264040813659382232394566018855234880832797530584549098592578404206497920 (-10196926779443202633489117/2619500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388718249533355302891649109300159466444542374050007542569601051396609643378656652425386619165929549870531512113244976722335970697282185454351142209186274047220926133506272831093962495933174929595265052209266851258431533077109730303095268041453698 (-10223946444204051346263939/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388547642132826708705296025682984643353493761495667852926126057757477332748413855051205323158304679833821228544834884647341590998162474290213533656406314784475965228379879298038749835810206496930279773865778983529136391949007512200866285470519426 (-5111715794153451872326071/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372699152313234046630215334381824478454719167452549482094716185881600519404842056880928801163199976691248180431621557144767825734029312748117940867515984782240766867529045073715337460600321185947705549090071881953424469571048696656695528084156546 (-10175615963418789887735181/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372661644732048866845888036621362353419565309670667426862326632228346010649540636167504067921248578484334985536314081881915694524785179561182230572014750360602847540668024687835629111492643298931712206841893640565815592840437178345608858893504642 (-2035100538687989675819799/523900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3383744457751985450580839745314697963097788625210330442879769133875367830995677021136041195856672062694359865006152802279804723779049334373803088271056626954082530305644611606998072145946131386615711732322170376727575473277625114883395629747048709 (-2041788023912279984519073/523900000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379299991710088744460061884221955048223664957234096132626112363170549234826003942993197412496347276400286650588319115863730976320907303725942073083285161386691793713307189961275310521696953265008132969297074292204814707185301527222845665928057093 (-2548882785314711156640279/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3369336233002963978552581103035169774486176110072235941189897171934149424844735868866984206579965711797209377320360219969710198530631100484218487503615401694610463319123150312738222949781304238485700543603572318631207647379748569689791044012249349 (-5082734898107118542791713/1309750000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389871216950821875713317199519529118421607807371656276798283553034301933695741630899848526398546680180021581369170484882388351070318437789123453234200292307924070570141181797499087437524666262072466496888517320962064607954092374980071525902553216 (-2045484994335544166401593/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389407321102971605292990522316534556703107480676783554265783305917657554356155980587877357415542582491027511797342349123711262038059774903340995739168264779051884154995001436377069483596034363217552255270716224971628248882797504642644757783445634 (-5113012650459423818589459/1309750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3369501188219383727926141197269440290953031197637925890551521362314124524863573901802342196445247595707942801727438599134515584893596383862871259326558047687589437414387067758719541755939133936870382902284483810295404027285536333058912775457616135 (-406638693530482569852363/104780000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3383265949575632335248293815887366468340461950964754910297342018269998377227303994157984458894629442278102147096757047322654591872300304758905857695906085966596346256408483657608004166544753477100982029887611536753719264208019957726142447879430407 (-10207496584292844063205233/2619500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3377553492867301847258724940325422579417370930987373265580600219721988499664643932356343118023796702167898502908601826806977769675478153575930057249992957273971225702935139557553931809353254868529693108343053021246492317145424850110909021633187970 (-10190261717748214667181729/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3376236039078180842894682714441398724180436887596171719509889355955818757430865434685670635719729163461186240559745012918484594366626877169623678504215246516661488218343587749234890641576487412844059250995213046452531883543700957715130421631344770 (-10186286932045845978394539/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355378932729966268458605212807396524911553445240651978528534410166246624314815398125959429544476349542783570290743466593338626781738050956605823175138026101784065361059482076507729006573922473127241119476727696657289278124444888100404433950187650 (-5061680050655582097263199/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338906384481477481745947487471455075255703986373323313102430559570075399582520689488760786696239844426931286823458765537513365265474051402531266760459696086487667719732556132560963061671894698380028702106347502267777445701332425288198167082078474 (-10073661328455250633091187/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3387926396772519197924885602223501515047498401455673827313108846660111211156343604207691958262161434815527084638679861587668658509251783467407111622182147188117502444344495688117486371490823553639109658851812579298497776537788935898205908841042187 (-5110778655775400840861919/1309750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3389654115777782166346854321239153168785364249307658663701695495588949091373739148510067379377247494147168462561619458231956262820224639803094974913210746822213013395941280112521304096867545199086039814057827065357515028163089306426091738066882827 (-2045353990756393735332303/523900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3352150936524236447882428218710241801231448922365175911354540946361983708172841082642767010339791636269238924340800721316283564612476947834630899858747109315981516348004193958266777610457362660728490008082985731623368735708753955372041642597716237 (-5056810439240016121282089/1309750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2914194368085324295343464953059704239849101316550624224329246344081137502695711022163512675872331948775296828764487929626496561061549357081728847951750212070174861639547041721658048310943977980914697386848978906192939024941341788884401341775778063 (-10227947823769192803481593/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2667598379267189140645937615492869452187021514159003676885622848734813414037605610477622066652677400696944859897028184732324402982475855970275221896026733328567932861318466390684049436358735382299542107845471833095865451383184602051539326577099025 (-127832217054692140196769/32743750000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3385238978580617502449371761794364602308836629087559921483131749104029256571325436400269130505606817063771629810970542151375663804990349930788398084602888347779954689528300988446552141899299044667902879331597336152944556370345261366428349620850956 (-2553362296159215636016053/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3108558601691868453520867694868921173958412144228944204651588775004231802244153316816423635185120586457318906935626355426533927173192692130503560805111782962986715035037271171057228367902198716905377335970486915132090762648469573928492843965264142 (-10224558653856978863998899/2619500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3383381806326403606466960529617830522361884565407665674516439325991453958102591272624307994661644419920638686612385442518875887635319348444307014932188791247656844690915819504468514811998523214237018142901176430102021057829370611077682163812700435 (-5113035248403442693931901/1309750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347861189254727000227401346827288846771682097116878997198315543102585488766993516176720946579324226105645740378787306192288896492749053001809554768826001394647754160686719272663538053423928758833867412243472953193166153073891364003626347075563796 (-2020135691035661576341293/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1547718535012294868046083466891790116921893917300169726728715433200889809359550756407200825467191611145299138264564200733128912853228969926982132528477288431859506944655703704182075083087965653214233313273698156985292509311814056244140803175670037 (-495564002538352096023/127905273437500000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357616181806854186504743172238527616426949824621707896146438742672352115720210265759287839869210442000098951188882455778337110629330092337256485169816292186115677329962577478205334109500614435911509800109713412451978359822679043977923493124411671 (-1013010971299460991623733/261950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3032778232571933877726803540563639267828816853635869387525277314600521792363273159497265591820942649223436264982685010226386365259942310041216906475766804776481887753631398355738480691178220914685418223175001964248989951179900841450735751717261593 (-5109247414969841511164613/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280485487670398988774616009753293271405502135873330250547398504573646833567382809196357231245034844617962509496182816980693118369088341948475422610120752196242138958583590475876217657348812554480766666885848869960277929835397141333647072041877786 (-2555427062359982273354481/654875000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3358074112907418261164488401394616671932782757864506249678935843076726569639956389664784833108743102493520383131801508550625457619425341735875955414468952552869084053582755826353761227424715281666514342588903279061232972637059654541325086008217731 (-5065745625987944896092891/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2354351653105781662964758355099995174883034545470202556350418330142724750722640351481448539772042668794787176222509733448103292749873595510149535870473196366723759561972118552419688201552720807730963099113923130673677147428002755902379514582528284 (-5085481142454059126784231/1309750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2158828851991524545516752375783814224933698339822299851402192988794274982793080367166000001829402545622183749156038160100880617820116934224262043165809310231403894193457061422386801693991278339828960716909097950912982950096965469748564253175341332 (-5091612187954711551499833/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1526757475360948841488765384361754058284657092037308025942301466005953732660936995299052712838782724901502249586206180406570366674149088102044395873877626440655365985812142448756071451556866357931543768240768422175219195637532764022183045570232450 (-2537888033066781234007647/654875000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2806077410879276863038039105031616021054314040516590301240847466574552458154521208349704361578669028705725730678969025966061444570339236829997705576198373414773469031362571609254541394352303335669191491074940762106160927063258055302184516737118493 (-2027552332669706268760749/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2216847115337355296701599159478254494871648032290691421776878711382664100016520192278594475914308536215002892902444281562581007354629991648704260859147940677320779775241504013520809681806157961262886677268380893493139817135055391169933451678241047 (-1271029581363186431029773/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1718548610757410968963317748887354053185375254097179243469376880541924340065240040550583415638043128236373941088466668283703276890424504396537136914438266537729682895680694035800531518240851823172650478519421165212856435370806386276870501966754079 (-5113880557007373073399857/1309750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2467781324764294665365250488481193856784736446371138496632639850042688698518627736789734935531196148197837655025970793123688956175769374250145852534290879294206006053857868065210622139983026389770243143665332028752881363101927554260161769076703511 (-638457777692990660706849/163718750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1832570980339441211501336501988859896911547506317001873328482895335328467242024820545310304852319685464740073427065946786682924314872925658092948743198350667385682608941480202932989430487814822120352196860534631313691770396602236199225301530833025 (-1272972739248134325251709/327437500000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2956630263109456124674648177660440306119533244361250414955034720442230986959661241246602502128269930576470672426055157807513790483430958981805367019895267982460752666094830959594563904423396418266144938989204126428203751387915076297098614370242827 (-5077415501758818365272233/1309750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3380443998983160962829764851753892248571796228200369236417626887673857707405286100491605722692262264517475650141366880002514234384536251908063647839438178703861184572181742700037281218510295032364058539465047993427991915357340236711547730604261643 (-2549745638968444749527073/654875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3348696123640063133658485071412046340567359608531943426495372123006760335857550381539641124185898250613944291855926033808015969890892229802873467474370850937072245979053637411567565474555851209577447122582673976594964460131929179375993302324506893 (-5051598706491836502488937/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2945426566280992010651074295705917230623127208280259933858938151715943691753177393270008804180709930252910016050833476214462791361534302757047263293935643557167230331669679805940194253360630951073938856018645491046857561414109646847994931122581775 (-10222786109280526386156729/2619500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2582355342305988788251408188046210438842995011824205796869366571217078426712301459857887657313063840522740187475925751250094435105207560625439792801480483233564478576851301330404448303695586560763503287740994877163819680117909553309535992737656960 (-10125965310880885095930633/2619500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336362276506020525377796364800881220993193775057747015329862238969162537720377300859027889770341460854035420857644637739848857061763474308879937546308646386771392600430028072755611384874458992498088168873781130146945556041241445575656419490857235 (-10065985852419128051200671/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3109841777719295888378044885564842197940902909320270120660418336216316148317905092102257560789880583842911366059592568756789103556365212967723621085533854502985485087593147088993879367953021218367069869878528880936387329790061421955927024936440088 (-10191904187824818616028589/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3387991435960170976982787959076538883709928508483977627976136834657180216350885451596682968014269754585469428336471043972099056823221489584341032414680227795644663612383765803678828098046284173919384014762170777792277841535294095249210687883014426 (-10221753501560508766382817/2619500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2849295521299634258649916709528900811410685744555554896376196344869780941704983123325755809975428170005977360293377465832881432772179911622542161876283970509782203975625679025783267308909017259681751692912146368669840721126883479806828345363906691 (-318570972622797285790071/81859375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2558759140654017706902834581849545403945031776087474157830730209776432083560327782814318743396629647950215081690961088557994512842125044084886502907861736550298657330072696588888542588461366504642834545298744865087034093166808628642453879143084307 (-786656214899891125955319/201500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2636765558670346725236612067769322462852760454759963420105024240044736552042020024276084644901429528968757315130819795469999547541873356676031388233434989699231258764748510517821952496603949531921228272581733235297379488950794430003443699248836738 (-10212659460536142711944187/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2452421136767253997308843168696386403637862568604136159191174233832612468963149195367402002782088843501216529390913898980038411675860474944474499134765287288116765833048066541585473116663474528295223606816188462836720958576340203298317538259906840 (-2040774554343745349818257/523900000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2963266552379917019966090608855064948316409550743836112411104697807366515308953335985753120594459684865215122804289417078396560657345501419057813431494011648786601738411276030111014384948572888830048504898784857310456887065497548862152808166904099 (-10155906135282166504759197/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2459880274646891270205994037677658498527336430337403503586627321707507790745059276921069770735086406144895613377958009391892254645708897934887508024065699282636572088752081797393152965889117335504651741100876649325515125436227331048534342737924378 (-2546065171012464441173367/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2600599785155357834690645338874785486035492942978167480483941179821777434601489921531412276210282383148841247032517607483787875568657581150785388467312738971591914225104287594923341810830715671597891598346013697159999830922613689705093686038409344 (-10156067353252326709528683/2619500000000000000000000:ℚ) true))))))))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2907139660909199915587174014780001607171551979747898521254923255387650252831505514887446526582601307106411158400255991424928718407508095702943009832260893921312099319400399245865945314486822471910221945696076100911898640180119557147260531582472459 (-2531920169113076818598433/654875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342952019910107745910997320867044194776259949684803623892624839907966195947373990352485105790646376437011821555192952086819096341598285156212746866120600640736058262236035637891402761013049679233594479882672184392999515552118990583042008753672459 (-126073339280976045893289/32743750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345883471802094162390786654427037076359884764889800106448904070732979468394770828532444550873191957424463936430438120509290793549038693998075862675595006141212329117471445542007299372664285053540690191882903738391084965464109534571223727138771073 (-5047355797115932666341297/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3020604548018936879484843924363513990363081629093155580917418104096257477310642765793616398802585272624879812552725938801695442136693907629848872393301262131669157374344727705323562834206640996607334765016152506100678437029859341784929651376533775 (-2045654866036558782275001/523900000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2839034254542304877253516069934303298932994150613725092107758834615348740428414808629780111532348197575475082238114535509905240780524486571090360971340560430592076557819759112425245586966871450670932554461462717464798597473109041814304633192943746 (-5098163397971107653398667/1309750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356135986790480574811987584532935805116277585500594520658610414707500093636017471665547643058442831881509216418438821917953277020601107985714546908602144842576025736167570649180531960778120587396075444438498346717300516778865567759779513184997644 (-2531411057121491921589621/654875000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2237432395909705110385945540389474996667393553674947484864809471456056946422949268941228953743233037313361296013773808501466439803537825109669149649433642547452638969798059906897883126777963688915594071895181237755147976977480406774173479617843328 (-10185435161331887750180583/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2434424764892333386780734236537422966349388172867169668368010553281026807642253588385711998805027999576423125168914711349128029338347291487546570485950877212359151344768494621735134452894419042816319351681677027944492362043798983967329509016481922 (-2549069204637192665921433/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2248922088044704010460259051758680087100499468632017676100385972293276002379987189920697484775908128601207104135745216314048321013038312216405484696229629300387760358586519823187147030231152528816788387399650171366152302636048104320955854057742466 (-2007945871432052012939391/523900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2367219514426945502786114888941421378602274157839241519217729108356426094728205965756989471950360556714219625912347742589788037252167194030819578725971173860591272247923004154189392587437377448154281512080486563884233080428562276232122392718348570 (-2550760298267289539983011/654875000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3375809859186966544137303009384363606048251819545233677859376530064576214413346953865069691096082410761217856672058789389695592336082930047748803156244971652390340309334240900524932665182180397009772595185992770325115274694963649243370526159393035 (-2546250298202186554255269/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3033013254033762014946666822836140963722318402703027991261957464011153026809722842118240153180623874246594133927812037060333928942771123927975287684448040144598614613874972325858817190308144026135197363917355170993892466399167752836219120691667074 (-10067596717295157019589787/2619500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3346977026169086460543831186095100126022764095947887068669038253875453331933594110610261026471269583082622068174869855248009436873947930659469378196615231487368927773484970978558060547247756446415939547527916530100362240152753840259642025409187970 (-5049005337733739538204273/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2690091389187558237137071882098905122262345440682231884204975078607605867702557577865028050076274901910174994230621574206843980562114583245206249904821578428115736064670607619998137224256204001196831018811577631687553839737011282068175781024313632 (-5106466106414982795059883/1309750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2734700770400563590995920560473757603988120808467056529681172039797793422733380546662320240963476721309476801199500765141876033779195114125146700446503197863388487668978961444493356740918105187927076339681535899002123633639974041336422808245498144 (-2044752933139277891484369/523900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2143718401972540756264167713314469470690493985718823862856592039506817765643754337081818984557540644989407492564716901957204146969676925196806324845705341239236536684102826785663163842663958572079982180983353747013198105764067098358420575279235202 (-1017616521342203252625807/261950000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2296739461420140829046829567143159985261688971416227569493932806389324487114965128290689198322981893381991641915562166173192077123352118066566215428345766017995877297775735909271746147361049999316486914922552717588489376004986967550577479536324902 (-10214403501872297943508677/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1399896052363859862961897846129673159971394684132775403297002854791157782471845646018581328395140697408744721908854225768347040960677459566087269319944937421093276449168336466718616879148926743572879686056772719906544106487973447159481186001887527 (-2547913184547324450934443/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2120917439182484276651740364756715169088470127052417290702551970517549226403474034784084636877991637836817613586739834796809071896955062688994214521274564156838875524740482585154268604597788802231158423705706097825297083012887843365522656919281794 (-1278003166317078758964819/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2075389044089653407553037702864885833291843899918960755339167090590711925289933755628950424639183681324089210943966603981730969126653202596532017443830843193180744434786628757137876167827135319056327412120155907487369645983723547653424991121674370 (-10204830132584245069415031/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1222776502239586774954999485906808831121713664921210658786007245718474779758669811818258260843356877648746127521406365907756619298099613744604202831473561019308659775214188042925878613621034081010965920179129840363703841467239520704863192605245570 (-400766506439160655269897/104780000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2765785803433943424380976332631986959307804688988691743623613710448902996031410773640805077989205903600527623609881063848335037713610613689352113418734810239818340455639677430131220601104630518080686121947686290118045594032394284113966194635952416 (-5043202122706153778398641/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2145454195526531107929265239344560146952202999551238932221666588201478386995533224491466522545071749127845445462808404618708569906168183317183602347461203898259610909472484086524581210144561010833591937324816853410786465906193867697174199670460546 (-126204789490884403525659/32743750000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2748085897731971576765123076398758174290847505532873181964004360407800968187182412514021853827541695138903238755496324715401048320575618495315020760769993539427414295690208324634423263390657056039107300668226921389096736441016010583973691314229536 (-10028470981353811258981833/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2395845274340366819097193836464283914818108146720359482326596302022972821683073901063812926543360612800372517022012369403809754011436186837096429879590306541271918233404160711173745908728397610227279372982412816216003323547729600233161010891763842 (-40260065301972497273823/10478000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3111316971724845042716021136114986833978199141497918436320127130445669524956763028478028780848310225147613215145611025385761414641219349437501219516199611056710514182062704229829228101363361805129265070487763245621157742637847073084745572338245762 (-149970098937774688868781/40929687500000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (507/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤539) (j : Fin n) :
    Fin 539 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough539 : ∀ j : Fin 27,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h539 : j.val<539
  · let offset : Fin 27 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough539 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 539 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389858662329897129955885890885036079556186903497620291315721118739140260988393306398992149530975968945988471243817751186878803579772878916907202244239723694833890590602828420405353274953827771778304478183807505070920873640158710254261670686527744 (-10227387062096449472131653/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389224706067077478368277188039211387735008951390839796814970809493452691626093614111403628519519863665716607219867428745384745454574623589548795049765798342488138891704075127279929610843991186114256504776585656373573128295425459997015318124597504 (-10225474483588580211889629/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390171590163478255101842602033781600917489181848072729767750256237780147105925031029875923805628184987448731583161555710085737416655836731004012801526565898326202822455082447149420763295658527637450020803204675718093148947257148054871035175653504 (-5114165551659595857830811/1309750000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3388666911031608537608215801132397791066342114392929273680649802623841376864861194146624807185042131549883752092917875789065202244364545192841853903933207503569709197312290142545031280924254776091208545460563501061135405444814992122497566332719363 (-1277973952225595917171803/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388336271284690714164245967737803891947560901838217251005876259799103323478174989696403464072009978290941797329493650055951476326032412434760010451375757346396593901007255830547670566864639562716639113798314657048271833857444975827786486588936451 (-1022279384416503755987607/261950000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3379389749435618843315264707213324443002853884346521067651233398751716826058300789316250665242416364443745958480749034502525091042663022192642770171299910593961183063369513817966324467625762529633433946901143374315567087957500817701012975367524611 (-10195801955770571023818813/2619500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 539 40 7 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3379762637305232480810229258735018340543257667370442300269838423783495413516906057468513753934719684595381243697133792804084578731040723175036424997774230665439655633355205784264040813659382232394566018855234880832797530584549098592578404206497920 (-10196926779443202633489117/2619500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 539 40 7 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 539 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388718249533355302891649109300159466444542374050007542569601051396609643378656652425386619165929549870531512113244976722335970697282185454351142209186274047220926133506272831093962495933174929595265052209266851258431533077109730303095268041453698 (-10223946444204051346263939/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388547642132826708705296025682984643353493761495667852926126057757477332748413855051205323158304679833821228544834884647341590998162474290213533656406314784475965228379879298038749835810206496930279773865778983529136391949007512200866285470519426 (-5111715794153451872326071/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372699152313234046630215334381824478454719167452549482094716185881600519404842056880928801163199976691248180431621557144767825734029312748117940867515984782240766867529045073715337460600321185947705549090071881953424469571048696656695528084156546 (-10175615963418789887735181/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372661644732048866845888036621362353419565309670667426862326632228346010649540636167504067921248578484334985536314081881915694524785179561182230572014750360602847540668024687835629111492643298931712206841893640565815592840437178345608858893504642 (-2035100538687989675819799/523900000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3383744457751985450580839745314697963097788625210330442879769133875367830995677021136041195856672062694359865006152802279804723779049334373803088271056626954082530305644611606998072145946131386615711732322170376727575473277625114883395629747048709 (-2041788023912279984519073/523900000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 539 40 7 :=
  .split 1 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3379299991710088744460061884221955048223664957234096132626112363170549234826003942993197412496347276400286650588319115863730976320907303725942073083285161386691793713307189961275310521696953265008132969297074292204814707185301527222845665928057093 (-2548882785314711156640279/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3369336233002963978552581103035169774486176110072235941189897171934149424844735868866984206579965711797209377320360219969710198530631100484218487503615401694610463319123150312738222949781304238485700543603572318631207647379748569689791044012249349 (-5082734898107118542791713/1309750000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3389871216950821875713317199519529118421607807371656276798283553034301933695741630899848526398546680180021581369170484882388351070318437789123453234200292307924070570141181797499087437524666262072466496888517320962064607954092374980071525902553216 (-2045484994335544166401593/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389407321102971605292990522316534556703107480676783554265783305917657554356155980587877357415542582491027511797342349123711262038059774903340995739168264779051884154995001436377069483596034363217552255270716224971628248882797504642644757783445634 (-5113012650459423818589459/1309750000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 539 40 7 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3369501188219383727926141197269440290953031197637925890551521362314124524863573901802342196445247595707942801727438599134515584893596383862871259326558047687589437414387067758719541755939133936870382902284483810295404027285536333058912775457616135 (-406638693530482569852363/104780000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 539 40 7 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3383265949575632335248293815887366468340461950964754910297342018269998377227303994157984458894629442278102147096757047322654591872300304758905857695906085966596346256408483657608004166544753477100982029887611536753719264208019957726142447879430407 (-10207496584292844063205233/2619500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 539 40 7 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 539 40 7 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3377553492867301847258724940325422579417370930987373265580600219721988499664643932356343118023796702167898502908601826806977769675478153575930057249992957273971225702935139557553931809353254868529693108343053021246492317145424850110909021633187970 (-10190261717748214667181729/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3376236039078180842894682714441398724180436887596171719509889355955818757430865434685670635719729163461186240559745012918484594366626877169623678504215246516661488218343587749234890641576487412844059250995213046452531883543700957715130421631344770 (-10186286932045845978394539/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355378932729966268458605212807396524911553445240651978528534410166246624314815398125959429544476349542783570290743466593338626781738050956605823175138026101784065361059482076507729006573922473127241119476727696657289278124444888100404433950187650 (-5061680050655582097263199/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338906384481477481745947487471455075255703986373323313102430559570075399582520689488760786696239844426931286823458765537513365265474051402531266760459696086487667719732556132560963061671894698380028702106347502267777445701332425288198167082078474 (-10073661328455250633091187/2619500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3387926396772519197924885602223501515047498401455673827313108846660111211156343604207691958262161434815527084638679861587668658509251783467407111622182147188117502444344495688117486371490823553639109658851812579298497776537788935898205908841042187 (-5110778655775400840861919/1309750000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 539 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3389654115777782166346854321239153168785364249307658663701695495588949091373739148510067379377247494147168462561619458231956262820224639803094974913210746822213013395941280112521304096867545199086039814057827065357515028163089306426091738066882827 (-2045353990756393735332303/523900000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3352150936524236447882428218710241801231448922365175911354540946361983708172841082642767010339791636269238924340800721316283564612476947834630899858747109315981516348004193958266777610457362660728490008082985731623368735708753955372041642597716237 (-5056810439240016121282089/1309750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2914194368085324295343464953059704239849101316550624224329246344081137502695711022163512675872331948775296828764487929626496561061549357081728847951750212070174861639547041721658048310943977980914697386848978906192939024941341788884401341775778063 (-10227947823769192803481593/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2667598379267189140645937615492869452187021514159003676885622848734813414037605610477622066652677400696944859897028184732324402982475855970275221896026733328567932861318466390684049436358735382299542107845471833095865451383184602051539326577099025 (-127832217054692140196769/32743750000000000000000:ℚ) true))))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 539 40 7 :=
  .split 1 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 539 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3385238978580617502449371761794364602308836629087559921483131749104029256571325436400269130505606817063771629810970542151375663804990349930788398084602888347779954689528300988446552141899299044667902879331597336152944556370345261366428349620850956 (-2553362296159215636016053/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3108558601691868453520867694868921173958412144228944204651588775004231802244153316816423635185120586457318906935626355426533927173192692130503560805111782962986715035037271171057228367902198716905377335970486915132090762648469573928492843965264142 (-10224558653856978863998899/2619500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3383381806326403606466960529617830522361884565407665674516439325991453958102591272624307994661644419920638686612385442518875887635319348444307014932188791247656844690915819504468514811998523214237018142901176430102021057829370611077682163812700435 (-5113035248403442693931901/1309750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347861189254727000227401346827288846771682097116878997198315543102585488766993516176720946579324226105645740378787306192288896492749053001809554768826001394647754160686719272663538053423928758833867412243472953193166153073891364003626347075563796 (-2020135691035661576341293/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1547718535012294868046083466891790116921893917300169726728715433200889809359550756407200825467191611145299138264564200733128912853228969926982132528477288431859506944655703704182075083087965653214233313273698156985292509311814056244140803175670037 (-495564002538352096023/127905273437500000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 539 40 7 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357616181806854186504743172238527616426949824621707896146438742672352115720210265759287839869210442000098951188882455778337110629330092337256485169816292186115677329962577478205334109500614435911509800109713412451978359822679043977923493124411671 (-1013010971299460991623733/261950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3032778232571933877726803540563639267828816853635869387525277314600521792363273159497265591820942649223436264982685010226386365259942310041216906475766804776481887753631398355738480691178220914685418223175001964248989951179900841450735751717261593 (-5109247414969841511164613/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280485487670398988774616009753293271405502135873330250547398504573646833567382809196357231245034844617962509496182816980693118369088341948475422610120752196242138958583590475876217657348812554480766666885848869960277929835397141333647072041877786 (-2555427062359982273354481/654875000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3358074112907418261164488401394616671932782757864506249678935843076726569639956389664784833108743102493520383131801508550625457619425341735875955414468952552869084053582755826353761227424715281666514342588903279061232972637059654541325086008217731 (-5065745625987944896092891/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2354351653105781662964758355099995174883034545470202556350418330142724750722640351481448539772042668794787176222509733448103292749873595510149535870473196366723759561972118552419688201552720807730963099113923130673677147428002755902379514582528284 (-5085481142454059126784231/1309750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2158828851991524545516752375783814224933698339822299851402192988794274982793080367166000001829402545622183749156038160100880617820116934224262043165809310231403894193457061422386801693991278339828960716909097950912982950096965469748564253175341332 (-5091612187954711551499833/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1526757475360948841488765384361754058284657092037308025942301466005953732660936995299052712838782724901502249586206180406570366674149088102044395873877626440655365985812142448756071451556866357931543768240768422175219195637532764022183045570232450 (-2537888033066781234007647/654875000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 539 40 7 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2806077410879276863038039105031616021054314040516590301240847466574552458154521208349704361578669028705725730678969025966061444570339236829997705576198373414773469031362571609254541394352303335669191491074940762106160927063258055302184516737118493 (-2027552332669706268760749/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2216847115337355296701599159478254494871648032290691421776878711382664100016520192278594475914308536215002892902444281562581007354629991648704260859147940677320779775241504013520809681806157961262886677268380893493139817135055391169933451678241047 (-1271029581363186431029773/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1718548610757410968963317748887354053185375254097179243469376880541924340065240040550583415638043128236373941088466668283703276890424504396537136914438266537729682895680694035800531518240851823172650478519421165212856435370806386276870501966754079 (-5113880557007373073399857/1309750000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 539 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2467781324764294665365250488481193856784736446371138496632639850042688698518627736789734935531196148197837655025970793123688956175769374250145852534290879294206006053857868065210622139983026389770243143665332028752881363101927554260161769076703511 (-638457777692990660706849/163718750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1832570980339441211501336501988859896911547506317001873328482895335328467242024820545310304852319685464740073427065946786682924314872925658092948743198350667385682608941480202932989430487814822120352196860534631313691770396602236199225301530833025 (-1272972739248134325251709/327437500000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 539 40 7 :=
  .split 1 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 539 40 7 :=
  .split 1 false packedTree25 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 539 40 7 :=
  .split 0 false packedTree24 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2956630263109456124674648177660440306119533244361250414955034720442230986959661241246602502128269930576470672426055157807513790483430958981805367019895267982460752666094830959594563904423396418266144938989204126428203751387915076297098614370242827 (-5077415501758818365272233/1309750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3380443998983160962829764851753892248571796228200369236417626887673857707405286100491605722692262264517475650141366880002514234384536251908063647839438178703861184572181742700037281218510295032364058539465047993427991915357340236711547730604261643 (-2549745638968444749527073/654875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3348696123640063133658485071412046340567359608531943426495372123006760335857550381539641124185898250613944291855926033808015969890892229802873467474370850937072245979053637411567565474555851209577447122582673976594964460131929179375993302324506893 (-5051598706491836502488937/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2945426566280992010651074295705917230623127208280259933858938151715943691753177393270008804180709930252910016050833476214462791361534302757047263293935643557167230331669679805940194253360630951073938856018645491046857561414109646847994931122581775 (-10222786109280526386156729/2619500000000000000000000:ℚ) true))))

private theorem packedTree37OK : packedTree37.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 2582355342305988788251408188046210438842995011824205796869366571217078426712301459857887657313063840522740187475925751250094435105207560625439792801480483233564478576851301330404448303695586560763503287740994877163819680117909553309535992737656960 (-10125965310880885095930633/2619500000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 539 40 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336362276506020525377796364800881220993193775057747015329862238969162537720377300859027889770341460854035420857644637739848857061763474308879937546308646386771392600430028072755611384874458992498088168873781130146945556041241445575656419490857235 (-10065985852419128051200671/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3109841777719295888378044885564842197940902909320270120660418336216316148317905092102257560789880583842911366059592568756789103556365212967723621085533854502985485087593147088993879367953021218367069869878528880936387329790061421955927024936440088 (-10191904187824818616028589/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3387991435960170976982787959076538883709928508483977627976136834657180216350885451596682968014269754585469428336471043972099056823221489584341032414680227795644663612383765803678828098046284173919384014762170777792277841535294095249210687883014426 (-10221753501560508766382817/2619500000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 539 40 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2849295521299634258649916709528900811410685744555554896376196344869780941704983123325755809975428170005977360293377465832881432772179911622542161876283970509782203975625679025783267308909017259681751692912146368669840721126883479806828345363906691 (-318570972622797285790071/81859375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2558759140654017706902834581849545403945031776087474157830730209776432083560327782814318743396629647950215081690961088557994512842125044084886502907861736550298657330072696588888542588461366504642834545298744865087034093166808628642453879143084307 (-786656214899891125955319/201500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2636765558670346725236612067769322462852760454759963420105024240044736552042020024276084644901429528968757315130819795469999547541873356676031388233434989699231258764748510517821952496603949531921228272581733235297379488950794430003443699248836738 (-10212659460536142711944187/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2452421136767253997308843168696386403637862568604136159191174233832612468963149195367402002782088843501216529390913898980038411675860474944474499134765287288116765833048066541585473116663474528295223606816188462836720958576340203298317538259906840 (-2040774554343745349818257/523900000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 539 40 7 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2963266552379917019966090608855064948316409550743836112411104697807366515308953335985753120594459684865215122804289417078396560657345501419057813431494011648786601738411276030111014384948572888830048504898784857310456887065497548862152808166904099 (-10155906135282166504759197/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2459880274646891270205994037677658498527336430337403503586627321707507790745059276921069770735086406144895613377958009391892254645708897934887508024065699282636572088752081797393152965889117335504651741100876649325515125436227331048534342737924378 (-2546065171012464441173367/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2600599785155357834690645338874785486035492942978167480483941179821777434601489921531412276210282383148841247032517607483787875568657581150785388467312738971591914225104287594923341810830715671597891598346013697159999830922613689705093686038409344 (-10156067353252326709528683/2619500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 539 40 7 :=
  .split 1 false packedTree38 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 539 40 7 :=
  .split 0 false packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 539 40 7 :=
  .split 2 true packedTree36 packedTree45

private theorem packedTree46OK : packedTree46.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 539 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2907139660909199915587174014780001607171551979747898521254923255387650252831505514887446526582601307106411158400255991424928718407508095702943009832260893921312099319400399245865945314486822471910221945696076100911898640180119557147260531582472459 (-2531920169113076818598433/654875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342952019910107745910997320867044194776259949684803623892624839907966195947373990352485105790646376437011821555192952086819096341598285156212746866120600640736058262236035637891402761013049679233594479882672184392999515552118990583042008753672459 (-126073339280976045893289/32743750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345883471802094162390786654427037076359884764889800106448904070732979468394770828532444550873191957424463936430438120509290793549038693998075862675595006141212329117471445542007299372664285053540690191882903738391084965464109534571223727138771073 (-5047355797115932666341297/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3020604548018936879484843924363513990363081629093155580917418104096257477310642765793616398802585272624879812552725938801695442136693907629848872393301262131669157374344727705323562834206640996607334765016152506100678437029859341784929651376533775 (-2045654866036558782275001/523900000000000000000000:ℚ) true))))

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 2839034254542304877253516069934303298932994150613725092107758834615348740428414808629780111532348197575475082238114535509905240780524486571090360971340560430592076557819759112425245586966871450670932554461462717464798597473109041814304633192943746 (-5098163397971107653398667/1309750000000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 3356135986790480574811987584532935805116277585500594520658610414707500093636017471665547643058442831881509216418438821917953277020601107985714546908602144842576025736167570649180531960778120587396075444438498346717300516778865567759779513184997644 (-2531411057121491921589621/654875000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 539 40 7 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2237432395909705110385945540389474996667393553674947484864809471456056946422949268941228953743233037313361296013773808501466439803537825109669149649433642547452638969798059906897883126777963688915594071895181237755147976977480406774173479617843328 (-10185435161331887750180583/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2434424764892333386780734236537422966349388172867169668368010553281026807642253588385711998805027999576423125168914711349128029338347291487546570485950877212359151344768494621735134452894419042816319351681677027944492362043798983967329509016481922 (-2549069204637192665921433/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2248922088044704010460259051758680087100499468632017676100385972293276002379987189920697484775908128601207104135745216314048321013038312216405484696229629300387760358586519823187147030231152528816788387399650171366152302636048104320955854057742466 (-2007945871432052012939391/523900000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2367219514426945502786114888941421378602274157839241519217729108356426094728205965756989471950360556714219625912347742589788037252167194030819578725971173860591272247923004154189392587437377448154281512080486563884233080428562276232122392718348570 (-2550760298267289539983011/654875000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 539 40 7 :=
  .split 1 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 539 40 7 :=
  .split 0 false packedTree47 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 539 40 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3375809859186966544137303009384363606048251819545233677859376530064576214413346953865069691096082410761217856672058789389695592336082930047748803156244971652390340309334240900524932665182180397009772595185992770325115274694963649243370526159393035 (-2546250298202186554255269/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3033013254033762014946666822836140963722318402703027991261957464011153026809722842118240153180623874246594133927812037060333928942771123927975287684448040144598614613874972325858817190308144026135197363917355170993892466399167752836219120691667074 (-10067596717295157019589787/2619500000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 539 40 7 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 539 40 7 :=
  .split 1 true packedTree46 packedTree55

private theorem packedTree56OK : packedTree56.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 539 40 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3346977026169086460543831186095100126022764095947887068669038253875453331933594110610261026471269583082622068174869855248009436873947930659469378196615231487368927773484970978558060547247756446415939547527916530100362240152753840259642025409187970 (-5049005337733739538204273/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2690091389187558237137071882098905122262345440682231884204975078607605867702557577865028050076274901910174994230621574206843980562114583245206249904821578428115736064670607619998137224256204001196831018811577631687553839737011282068175781024313632 (-5106466106414982795059883/1309750000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 2734700770400563590995920560473757603988120808467056529681172039797793422733380546662320240963476721309476801199500765141876033779195114125146700446503197863388487668978961444493356740918105187927076339681535899002123633639974041336422808245498144 (-2044752933139277891484369/523900000000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 2143718401972540756264167713314469470690493985718823862856592039506817765643754337081818984557540644989407492564716901957204146969676925196806324845705341239236536684102826785663163842663958572079982180983353747013198105764067098358420575279235202 (-1017616521342203252625807/261950000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 539 40 7 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2296739461420140829046829567143159985261688971416227569493932806389324487114965128290689198322981893381991641915562166173192077123352118066566215428345766017995877297775735909271746147361049999316486914922552717588489376004986967550577479536324902 (-10214403501872297943508677/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1399896052363859862961897846129673159971394684132775403297002854791157782471845646018581328395140697408744721908854225768347040960677459566087269319944937421093276449168336466718616879148926743572879686056772719906544106487973447159481186001887527 (-2547913184547324450934443/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2120917439182484276651740364756715169088470127052417290702551970517549226403474034784084636877991637836817613586739834796809071896955062688994214521274564156838875524740482585154268604597788802231158423705706097825297083012887843365522656919281794 (-1278003166317078758964819/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2075389044089653407553037702864885833291843899918960755339167090590711925289933755628950424639183681324089210943966603981730969126653202596532017443830843193180744434786628757137876167827135319056327412120155907487369645983723547653424991121674370 (-10204830132584245069415031/2619500000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 539 40 7 :=
  .leaf (decodeClippedLeaf 16 1222776502239586774954999485906808831121713664921210658786007245718474779758669811818258260843356877648746127521406365907756619298099613744604202831473561019308659775214188042925878613621034081010965920179129840363703841467239520704863192605245570 (-400766506439160655269897/104780000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 539 40 7 :=
  .split 0 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 539 40 7 :=
  .split 2 false packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 539 40 7 :=
  .split 1 false packedTree57 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 539 40 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2765785803433943424380976332631986959307804688988691743623613710448902996031410773640805077989205903600527623609881063848335037713610613689352113418734810239818340455639677430131220601104630518080686121947686290118045594032394284113966194635952416 (-5043202122706153778398641/1309750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2145454195526531107929265239344560146952202999551238932221666588201478386995533224491466522545071749127845445462808404618708569906168183317183602347461203898259610909472484086524581210144561010833591937324816853410786465906193867697174199670460546 (-126204789490884403525659/32743750000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 539 40 7 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 539 40 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2748085897731971576765123076398758174290847505532873181964004360407800968187182412514021853827541695138903238755496324715401048320575618495315020760769993539427414295690208324634423263390657056039107300668226921389096736441016010583973691314229536 (-10028470981353811258981833/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2395845274340366819097193836464283914818108146720359482326596302022972821683073901063812926543360612800372517022012369403809754011436186837096429879590306541271918233404160711173745908728397610227279372982412816216003323547729600233161010891763842 (-40260065301972497273823/10478000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3111316971724845042716021136114986833978199141497918436320127130445669524956763028478028780848310225147613215145611025385761414641219349437501219516199611056710514182062704229829228101363361805129265070487763245621157742637847073084745572338245762 (-149970098937774688868781/40929687500000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 539 40 7 :=
  .split 1 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 539 40 7 :=
  .split 0 true packedTree56 packedTree69

private theorem packedTree70OK : packedTree70.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  exact packedTree70OK

private theorem numeric310Clipped331B0S11Grouped4Support16 (p : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(507/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (507/160:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped331B0S11Grouped4Support16 (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (602896791/523900000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(507/160:ℚ), (127/40:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((6145736991/2619500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient26 (602896791/523900000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (44257/200000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 1 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 1= -(-((1:ℝ)*P 2 1)) by ring)
      (show (1:ℝ)*P 0 1=(1:ℝ)*P 0 1 from rfl)
      (show (1:ℝ)*P 1 1=(1:ℝ)*P 1 1 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped331B0S11Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8493393/10000000:ℚ),(-30213/400000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-8493393/10000000:ℚ),(-30213/400000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8493393/10000000:ℚ) (30213/400000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell26Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-186727/250000:ℚ),(-413199/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-186727/250000:ℚ),(-413199/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (186727/250000:ℚ) (413199/2500000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell26Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6037301/10000000:ℚ),(-3330239/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6037301/10000000:ℚ),(-3330239/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6037301/10000000:ℚ) (3330239/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell26Anchor2 p pBox)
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

private def θ : ChartParameters := ⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩

private theorem physical310Clipped331B0S11Grouped4Support16Ordered (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (602896791/523900000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((6145736991/2619500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12445134774363/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)=(12445134774363/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(3535988295971/2500000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)+(((1698818409521/10000000000000:ℚ):ℚ):ℝ)=(3535988295971/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (507/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12445134774363/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(507/160:ℚ)) ⟨12445134774363, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3535988295971/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(507/160:ℚ)) ⟨3535988295971, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped331B0S11Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ))
    (hk : (602896791/523900000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((602896791/523900000:ℚ):ℝ) ((6145736991/2619500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])
    (hMinority : (1:ℝ)*P 2 1<0)
    (hReceiver : 0≤(1:ℝ)*P 0 1)
    (hOrder : (1:ℝ)*P 0 1≤(1:ℝ)*P 1 1)
    (hActive : 0<(1:ℝ)*P 0 1+(1:ℝ)*P 1 1)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped331B0S11Grouped4Support16Ordered

#print axioms solution
