-- Prove2me | solution 1 for Hlawka310.collision_cases_19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:52:58.26316+00:00
-- url     : https://prove2.me/submissions/43065264-5e70-42bf-b1b8-dca983337836

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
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





private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
private theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

private theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def clippedListBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ)
    (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i * (rows i).bound).sum +
    3 * (List.ofFn fun j =>
      |goal.coefficient j - (List.ofFn fun i => weights i * (rows i).coefficient j).sum|).sum

private theorem clippedListBound_eq {m : ℕ} (rows : Fin m → Row 16)
    (weights : Fin m → ℚ) (goal : Row 16) :
    clippedListBound rows weights goal = certificateBound rows weights 3 goal := by
  simp only [clippedListBound, certificateBound, combined, List.sum_ofFn]

private def ClippedReplayLeaf.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) (leaf : ClippedReplayLeaf ns nc nb) : Bool :=
  (if leaf.objective then decide (3 - 6 * M.core.parameters.k < leaf.lower)
    else decide (0 < leaf.lower)) &&
  (List.finRange leaf.count).all (fun j =>
    decide ((leaf.rules j).Valid M R) && decide (0 ≤ leaf.multipliers j)) &&
  decide (clippedListBound (fun j => (leaf.rules j).row M R) leaf.multipliers (leaf.goal M)
    ≤ (leaf.goal M).bound)

private theorem ClippedReplayLeaf.valid_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (leaf : ClippedReplayLeaf ns nc nb)
    (h : leaf.checkList M R = true) : leaf.Valid M R := by
  simp only [ClippedReplayLeaf.checkList, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · by_cases ho : leaf.objective = true
    · simp only [ho, if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho, Bool.false_eq_true, if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← clippedListBound_eq]
    exact of_decide_eq_true h.2

private def ClippedChartTree.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) : ClippedChartTree ns nc nb → Bool
  | .split i s l r => l.checkList M (R.bisect i s false) && r.checkList M (R.bisect i s true)
  | .order i => decide ((R i).hiM < (R i).loS)
  | .leaf c => c.checkList M R

private theorem ClippedChartTree.check_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (tree : ClippedChartTree ns nc nb)
    (h : tree.checkList M R = true) : tree.check M R = true := by
  induction tree generalizing R with
  | split i s l r left right =>
    have checked := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨left checked.1, right checked.2⟩
  | order i => exact h
  | leaf c => exact decide_eq_true (c.valid_of_checkList h)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

private theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

private theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229753962435, 10229753962438), (10461157906628, 10461157906631), (10694198412365, 10694198412368),
  (10928862367981, 10928862367984), (11165136958817, 11165136958820), (11403009656264, 11403009656267), (11642468207377, 11642468207380),
  (11883500624990, 11883500624993), (12126095178334, 12126095178337), (12370240384102, 12370240384105), (12615924997943, 12615924997946),
  (12863138006361, 12863138006364), (13111868618990, 13111868618993), (13362106261225, 13362106261228), (13613840567188, 13613840567191),
  (13867061373011, 13867061373014), (14121758710415, 14121758710418), (14377922800571, 14377922800574), (14635544048226, 14635544048229),
  (14894613036080, 14894613036083), (15155120519401, 15155120519404), (15417057420863, 15417057420866), (15680414825598, 15680414825601),
  (15945183976452, 15945183976455), (16211356269424, 16211356269427), (16478923249297, 16478923249300), (16747876605434, 16747876605437),
  (17018208167742, 17018208167745), (17289909902786, 17289909902789), (17562973910056, 17562973910059), (17837392418375, 17837392418378),
  (18113157782437, 18113157782440), (18390262479476, 18390262479479), (18668699106056, 18668699106059), (18948460374977, 18948460374980),
  (19229539112288, 19229539112291), (19511928254415, 19511928254418), (19795620845381, 19795620845384), (20080610034126, 20080610034129),
  (20366889071920, 20366889071923), (20654451309860, 20654451309863), (20943290196458, 20943290196461), (21233399275306, 21233399275309),
  (21524772182815, 21524772182818), (21817402646036, 21817402646039), (22111284480544, 22111284480547), (22406411588394, 22406411588397),
  (22702777956146, 22702777956149), (23000377652941, 23000377652944), (23299204828651, 23299204828654), (23599253712079, 23599253712082),
  (23900518609210, 23900518609213), (24202993901529, 24202993901532), (24506674044376, 24506674044379), (24811553565359, 24811553565362),
  (25117627062811, 25117627062814), (25424889204293, 25424889204296), (25733334725138, 25733334725141), (26042958427047, 26042958427050),
  (26353755176711, 26353755176714), (26665719904484, 26665719904487), (26978847603089, 26978847603092), (27293133326361, 27293133326364),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP63D20N64[i.val]!⟩

private theorem supportGridValid310SharedP63D20N64 : supportGrid310SharedP63D20N64.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[487927372930771631952143957637112437830634411948012243821252504800144812294080414337089727636234732000852191237932778748562013808857013480720744890681618500042485454301016732607866741546153204682425647844395071516571718827682262653249173944258829083611596061737733291898675076241385109396180164661391911579214706281768670086610521293955891040724920678822560527143736194210801905832931062500304022303492744473597231,
  648153190054817754327869715165365909938707157096706994905986158288136969017114450531368895288117453529809249091036002831087882806724183750845785798920192705757541078833301745041749654381419774292960380201620529934594632930798686390900436472583249950125451812599611938526759427614928685386437432050993299981295175245912441961789426861274944060381526154423176534653992403877043545147297046343225817126426936086211618,
  685356831831620575220651638505945156561558514867177839654196410726636474988088564562781387715934630930407281667292591476447554231667226457420851680158383318233304112820533546268181986443283239857099629314292048628822550500661676188607488043859578445690276013121051391160640246493892012760042201585432977138778329609925523018106802877665770214818959110616947458226385950531264502826618072907742963239808712918999149,
  386839108696525489695910713144471754253956916711193595671315550743743174473548055748949666398558324812706107174987283180661394520503610164804635436395704124323770299161300042108455665271669110885425155869386804069141238912042025855576684622472229180022376245184650161040271942189681393274416808120762986559942028042940502957942819802876776077193988550025536014384916775641444693439030424564188148345503307110796085,
  194582261411244416461199717812987242150501262278712289698706190559064354737843797534017596498493329206733870075708372730493415078033820362415001961621685495102877989220797572303330495953530458265687260836658947727112334283436077484076963651516729326397127193764589305332419608418450917204999515084764038388860585698737377375490883131745481790650670331446244845345384028162608648429708189467114507013875020540093929,
  458080163249976058899100367426136703905751837215230525408304022231144522062899535266867675928358896408482833904491345655625040537876907929137593686944855531134986415123917634757530378738273851244029381370746297216976446219620836181309675913624361167656823177441099462147460425026000266964166246904312492045843277381678633520802284010252641749289146029947041775777434182182435005171962641685894714614328361691946980,
  619429146036458825568586680664444948464442218492940530147776839757376945488313815353701227295300065908083164994790467813627387881535869753158156311970665002616427409271558293861109576389160678739152773616549556817693118263312661675961490590741951906777452135715280746871817470623736236523302363117993902018497185048336895287294925777207718546704135419154446834606512166672661314562982160175294886650741295001418465,
  563538102293007962208450557805878736194261387200585276420915668013362061549140602106943162240178857219988954769708734284134047611432155452257292865848664257460481119242388629520130185367049744600546704271190730157188421289445277920841978221533185842929723594718948257880354384081766964822665203573409379581530234166461976009270485655863866203842915237525674106680232218010137695453487982851582680613183241263081593,
  675848228551328130961028961575183427205292543664430148790093935019076304498090263804868614940925235122123632827403126757839153913209482287488339369815351368559248031689740643426799185077797019648484804213883656866644894758213999712945015298578147722098950921444390342806078147421339478133773533493570644281958949041020987223245418009611688991229080994516599806114383850203420879872310836676516727759518666812325511,
  671827470396068943272544127423610689237559228238156849094586188617490892448325723904118986395654078994133955159883066374041968334047415363123343160506493177198607436488176990794533943726062402958287759008255552509058762644730353053392315424919710787512792668948517288398365793677981300798089056598625957657026995193951858165361012742060051105193480272996914259417857407694479266345178237205555410516260159522742631,
  620800556272007084215302006820184125665441304725041215398392600563548537492286511544929750932652192047831502700885534930221953327279577445621047449440580961747692691727447168229251419062528830895196433082934427614683591510883445111660100593926200741520249672106612438212309850176278211451225740130785005823771009411673553420227011693580528423233567426533864158950285560383435710671913456310005649567197179675794716,
  316043353588507819494735201928700794581443696506370179733424960600462871954588306599305608681350843563630949935380449552709775267394568182437819164531580381335882602639642417720981418014726858680901134559116775399650259089020469247155897512104152327819235645921853385709476387659961991274400051357685678828561405722341555662071624329265016196847285973927375131410841762857337832223427686767912343419457773784991025,
  324280069306196428690774075233817725048505255899455485691464189845348238862411336829587820751012549956347798500178467610253347488195053620388134519421193868315451615720908418767458759939668391885472951993574858702253759692503443975816031745089875622307772725770135818761411425448851195498311675623224578775279069012643569324894341388588649229273478834433378271169931607316548013589786295817643043768635834664916100,
  786020347091339955243042154526821861169549028658169326652531890751293230918790240547321465935580236844587143206293547083888669570050277416146564188162913215203066363715617427879879838768167836296359248331067380031445415751276580162354949323080742813500379344578473546435291146835062384188310609115081327806667029245974600830250036045538423538093246983259149981458927802801057383017676547700807313026830042269941563,
  762212593922620433715111321317545399054247981579769480862210673443738875809573805626906917436893390547354299941546730352283910699038562785650628792902196669203924779260843114314729015741253778074837004079637111884547525711975777853067151713371493356826814853038714857761058644295211482173373556611870478364081802226483451198719065479662068002204941502680045190148760996679779251256368811657582975805092389996096915,
  737377395187031907132919052946239470582372450120181488179290658732538673569103959614194502537675214148135553398362194162766796768390188471370125210265755494997755279078424687915959972039759985288399141177785181189689380922216321026513263326012719409695986101856640336769304939375086919990837565548271129932802759396241183937591151600017628009411669477282904050447002401298348484404737515909243624386494000663831614,
  468315444120021598852110112863558751227060963980740462729853993808195329989077467423556485155221418290729470669701475982541398591788547884699001095673148896830373711226513547491265001449587489837698733710476902547260561340930270895151646512068970691179428486867458935726815100820793490539446272968873096465859278460697918409288582350546528333540964979754235572435920891115836619728306647929734081562640926422565863,
  794744472539216858490158597102863677574507828380118113223270759794730798485646608054776244418596823128064828573480579165708522006523651312762586002977483446596892184697634538773475305051049941484269981114333683182221622239180449214260366867969167661927333782870994744923210900167716405261999561499723224498787814320049042911510046619310240248055243577286301980562406812641334805500380632865830793354176627239297611,
  717951720691107250374843908651817045512558138304906737582503267438925182377866773755599676115301777130420112103649372773280832080954028682551876234012409996271679700296586202718602434201196514379533450246426072992939988471458561051992723900443445144807816853644073867919466369263719871735346215575532225590283566692470076166751714888339938643024222960406803352839048921236971137861677485213711303939074832639069387,
  770942942713253016339575989707458680995005055426241424048480605648616504829786898003786877760374066266869065257588819145419080070702317160091511653800640424534684909004293005385920168880410231070276284439403158775872033279032278836215211367320640749433760826611116001316519878205426499395215107760241951452176013943112417393438198525725432785129005893273363823828007458957003530210509436380834899511339898366489333,
  671301222280207729491049465319762267465632372466175532932205463455310094402657614301292706830848776588951340390668344022874465538312400812120565540763313653911210828811247477019925398488138571293885150321162698545542933259109152644857952117402257185387139752993979354179896725681342052746602795542968144647680657546066716111414446184089648587393313204073877479046730563318756438225612047318607713509356782460766027,
  791082706171641553602183752175183112679254832061594687799131490674414053816480831933648066503887802786988226263759971650250382250283368060919307480683438238406858137687719881144482047411484439275451412503679015747783847546575101562702865719750358190763785428866162677815499963293951902081633255959920571112816911230400571783984134810089551579937687988194718205387091402609084735545691126026204936499877349106331859,
  781931239684895373323015101135932463120034783890976697855880209913315958844920683428741039206902555638210159147474844224271838975114988761849768334026113908305606510622105134283020930268648481423521522686672932424478558698190636214610107039764305763715393867224139077017676874458778899069871196662819371773401683820127200205781720836644983764143445512303537684396431630968191892212168300488754227556860138281938136,
  256349646875099826806742838464506662128713864379205883421718234240075971893853504368432570256184694582845818268642774018141171869611856127205908247591812547843314814143940810546673949606669182925132997304860393918617913129208973450087034558996565379918333040326116797323156554413712910728158223231253423114293725591194514105009756528763078272872005974909297184415035701903338371355435242551633597931657165130853293,
  501513551874699247430238729755213054708025482389812159139179920770022742475984372528398022065423638537088655429058599568954110649567330954405256347911593876874807912459395197500077512536598963911267745137614166919960479187099429969638489579605411539330341658561782423911848190361990379593452314527123774937571617611590915850830356799187019805862283036929831980919090780806474075739142220598391989622087053199547207,
  350611574575939130631799158154294275449048625076983360600035448736434850952658378166456281835747487348256904864923233358167128135952058572460922181474096019028545477908779104311931042815585401525766944357076332323848646429315425044717635901416650441216746019108008941606065333398107684599889614831027157597914777071066619422140097814660139743413375907601516672280244878298847662076633786955007912618002578930569436,
  238647665535246735981252014234379653896347679004386569686969080198446593371778428325471552717248300614284903050973621611331300319071331974140830923253741447323807760171900839574264290936184286040616407549611747673311286773742905484160419043777401569499146784078154600574328970603159434736207817883072634430874011408156032377230143913929673005572055849997257441964952687234490651583566433254667559319201843610849359,
  190220857857694173302494359051149567708124636686193608537577840040331259792431394059089701799580593953588180483074400146227973615906338773075757919229191336713858934615879926301990692203314106019662353836584317327116828002991607018502255988412064035218800992759027266563092813316668978]

private def model_packet0 : ClippedChartReplay 64 443 36 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N64 (by decide) (63/43:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1575330991154301397375816591656236992436224497739178779387733317587480214176969211070406643369391152983166595828533548835445511222478693521674792412538542432734474045984464077156855497461488311194768752115444998499064287270612934386922096273817856 (-75235325014627652733/20000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1647182206722729521810906786415700797405432942810630992559212502155486404414571870678423459155349726239568396034144584841996042465789160565620503345004613522991152479918522902933705115638213724710816074706190565099100768061586441314553758117949698 (-1869545080860326534157/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 5193279891203291668698993804215879061468937983837448332344274456651895979911100100372801342217243896923956353808984971105123539319366130288149456077456195394274122812004211947772018947 (-939938007812771412651/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 296171426592471166035379104661601271232479175082386179222892452865478408151574442843345827192295445204887148194458425935591222981062191751283914228653110382869783191101347540944477365304867989558355050506149243746873314847369513256770731646025985 (-939585617615380890639/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 516784898093467867446708051904148554748794579494864764098132521677540586310788502347508226026102277112258397106906638463088417587526080693109736322748843285847246139167037342569027431521174846367770469310500808917177781654405729634798233681035520 (-93389525363616760203/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2458901091263963884247818235451900744111487605138321308331724205533511190307847692676318131146430670248300898993794593105195108943519829018053245135487263469508918390813240679072923907 (-1880685970364061558387/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 5772055128338700302601933122955801188300248908494363450161271390926639486596554085538469313276176567659474868170193484847183232160867728996134995215089484268973537137250367577301876993 (-941083063469128802421/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 642175476922547945261435685935986166040259558955332740215300712819296483769081453567756738730728680108889755639123129317413448881787728749815156237654493607018183201577819827677526925213393180746005559067183841908949855198219798641128550461001990 (-1872987911265416339193/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 104323951683437061097569268237670568148817864056118366515914921678750848795075721153386436133141288556146867269084247818283334931691030086932137746744224086652917913275534418971651022023284667372820018381213733138497536509674236536534598208065799 (-1879152866313947108139/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838236109773456651050948433126001971755486617217615192140016564089937462361206378354910639090111341825396990291545974780230632825927968914058278012870087536593460815489069942844123183551990875603718259755100021323004116480833901583067201899340040 (-1877583469391748983361/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1107245259969735594137962541693446141537110776660646568000436508387748782916536225995982647966634591352998905353644403007882011703416449823725988564660589142081069244263169796228578613468854737748987021861636058362974268623278469701660965827211394 (-1868690584721562112119/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 524826601640315462979841308921664692500255232478679897585602013334398542388729888236098822054467912168178438730833804607686474670020861934901632397825418962740251980499784577283963814674503305106810611865730860724530146732587308383179092964098313 (-470541413208131803689/125000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 884770604987092260467566282121003086860398415783039907846141863344555825398496924860428769436369963378728975090993185453009318105658818328438823989623127139325940843204337978341858507303053340511220909951557130604515053753128051525764092634513670 (-233191750390255847667/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 694447162079942207230647215755792746091700904876681683671158165510400739381954612542396024849754559879377948325860281798792836849459277384265265412240681649180508221978444760761122148385462535102439274527839615342464080249251850084310406247551238 (-468281203660599901557/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 445816777686494101903883937086999206122756161003229683425377762128297353314079304023322693589160556590575764800180473285166303350623075673035406298590812452793406832009353510181010460400238529834247501419192818358033329579644230760828198406160651 (-941388985283791633833/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 972731847613083843871566773545968966362658812439740660887920856553883538494425974874844369671763652794655918616323840086216951592773933015450555741520535075023155484886020433619421816777399372338480160530707991838489866177445087792132654383341833 (-58841834538068569761/15625000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1105805411650067054752615329551561401758236260123450334182764111389274157747677847816746034899434533119204871274057565294434520311136696971567317062683933133182090566959414570871989253618595402926586554399200791755413016338090389150510029486825602 (-117201950897149713291/31250000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1242411356332868488863033285594057961381875917918785479140483057227272443498953061242587813058046694674851191482808317948745502806353978408480399732501273048495713852768902706647926560561887220127634820242215297366522314693845231176208613054288000 (-46925034420174499197/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060670965044954034182200268693425434917140265890674292458455262595003710814474795223953894800287675741539142645475279180819303217584972551322968602808583845383562111552923062218468617832268671371638917919794030312774205756000896742211517943537794 (-116933221345146628401/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1529189998282381349990274596769481395113051274334332384990828710709671390105482694097322843834272527117161499926656873465066109483522746484601559058890373670671795046756608922419405287996937321999869507779253225141132868707923994869907646537339010 (-930005611010791424007/250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 804236644843661973245725066113905323784789932551471221463062748328745568672024800212080652984019545185946623163447555091293985658571072376899157908920161879018216331782779973722633962407993523844765672582721327063010286675899542469923172035113089 (-1872025167136656669309/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 101885047263817119384366725513581299383413815043722059318714263191274937284879555258836915614412828572681382554548617598662260103106980862828948062230787894725868127967298505916629809427431334934655233049660986684662560493251188794855092568322307 (-939563687007160960479/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859441724063514960604089953084494978977121580274063784864240459350014110708927052299494471948479067685957302731743503076180336030678028600437648804102922625044902645866173915312705549319899638725585321311281972838337395076869794219285119222620419 (-93801979801756090881/25000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 853696928415793624356813190832482172917531307261409140347631108234640362080861567180895714723957235130452528292783035034792804225039277061504629355859888812259486229218687890418695306069363783365793584537438533569851025860015330591853207891669121 (-932229486265233785499/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 508499317128124448094867257014228946072680220104472489973413612776418528608206890626819675037489577138812247041971964053125555262852227659073688068015850117432218122503559948452780307476258811535250657186397637418291386872473837449199048925643010 (-941075219998208309289/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1247107930623577495986741531835513008505635540961427792558156496173398828463508706455584846658082642683566143530560267489436592810243948109882737066607811733721973757537559608007460789547851188373425805402880048244934410374861965012658049010290817 (-116305638093820713699/31250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 905890550919847207765691906364498199079909243841353455478576021928392159606209806694811962540503014766117084451358151362582504951512709913724102340009404624876596739014375478304314088670730351447509400143957626322742621447592022021611075829317763 (-1870735373560825337253/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 575264426547079405859821069693014411427193012970399095574309080079283629222010703162535447227318534507642121886914260819109881924718486993841118619349835102986438756892925934477822159503773885789365461443527002555237126398823640943016559177097484 (-1881674749955282697393/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1005929495156705779350126333224204699511534635149882896475791981730844098557428234120567927499501912568767110356636069661202397882635169357340867772459308795500790475426713185642735916257717029798642496509703548890538546186907898140791063744688385 (-1882944843786315549753/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 985884532128870946771736724727414584116931708130392584494259378767661229737609430370365778854336031220046361513928447099525873147859767386874281721623247291612879900809047142754989226711568901949225083984470061915654709863932596241185630404378881 (-936753471113522037/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1051163612018823377524676317861663546177490939871793247187935823314084589621952038534342252665250905717565904104744578831688352857639829015521426841688337657781964240414353222637572923947622273096783301405264493659534052393703558119330115294757121 (-187590444615021814521/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1962983016834312440476795075382134039151987558085107065440087203312737050302810181867997484358167945177462631049735212236897562038221041103476052916364880791436896161156944606181810492927142407465550884797203312332740970371368907258237043592823041 (-933182726764545530121/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1479930823067422424814682086954557480675720979647904586449030138476215590720145861100728411460963325600073201788266594749144638035032064280051771155731344378746287148077066767954094180034506598633875380983811166580417906329187659571278061659652353 (-464292058067525015571/125000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 11 18768249224553311097505908775683713741180290712505980518393002494692330551721407197053717982986958757116433299461915958154042467301871321513386396212442023631521743110 (-373874484857021538387/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 239196160519826678116948503487044882985885428459237377129630550060145133872348035025650332715842056571707195774103561471372974135739527040794856787302297876040879182674811355118992857003673391286318589294086614376786286896949870082947460004327686 (-15033201351686663967/4000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 260917035206413211904465646282558244314764641398296176693833516262566349019443627493745958323624425121697507678450689399932626500176242714113309233826435071874002635135228143870932336089834239789423376616035815921183537396903260169180077044834432 (-934071244148810035119/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 853280359842258365425355046735729555942225645581158685835507743738896724075534307139028366745599772888227026281520428465559391943637175040842989589630556208828762871378615272472942373169796597080513340190713618541763276548839481484183746091077894 (-1881367856894895106071/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 674948585531632494324992565321514773359205119426281322865104280091529796632384249534246167659223923935894653304190548053069581257422469320708025787491451020897089788371685929853443432826347923810893755694278163651700227051871250328923579302093062 (-935678472756992461317/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 959631543476298921238257088665940353007876472951266079300802097684760465623012512203153309152165933238471758193084178868705666997207331820898166681814079224416243848056488936783686509487437866921882841717689526402025149053643429489561664106529030 (-467362978946741026659/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 156459489530516214464499314663691180727142629290643352573170217034079194958094562963710991961337786359967489076359324989787349874909671253396712078495621554750032494364876019760798012499644169749058436979411288221172159563186331257128536827236480 (-465682503658760240421/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 74501100850793987236860873686847442249598476869378985806355509250857060012765456304677035000045005687713549940277449805983604291320665646061703635046695391999997903572683140571094581000729525493966367278923472957620266119152949241053080465445139 (-469894850955488320833/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1006238021058883448491481864040578077096033836533083389036897377872932333832238955411554147909152995982716207946417280127833012348846375123418506340564704442536394350337778052611834981604149613572590137665610050967002758976778180459260860337025154 (-1878148039040444182089/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 574620051511708250387585836242423771751488361395651390870999848395691891273461131822601870278823741613362589845602826619513076400355885351393378824838714005628011255303350188572617341188034627125886649426967330470708298873464884986595994709541139 (-375601896709456429329/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1239779444151734592683099323450874407144256256940489723287256805182065579062208950280501999618327461131344194046647600774544162675122695028788470464215251326467023309811291038150301621253639234686332977083047426838159968645052872582162277305712769 (-115633164101707270359/31250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 409743106120859313060617353841566140631134260614554765606438763459267461007140351518485904946394034605409891378914377149637049896347752891994374814832335499934443154266170377394910221059234723784141995861361245850102498981280862400823158515491081 (-1846052322531620055759/500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2867817103498870449271208686916712394739336103670197979228455984303995711783073287899976942276552931057629824141510322194963594388983494570459751275130639348515840501196387199701691911694265711133000695206853663889221915202509474419006376649916546 (-1876304438006368837443/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3145438842534567484156205136070596696976349213243314790228820466738960381891313596905644300258874350183640505590243206857539845421932739765216768915121201409013364486930804964633041853191295065296190568429201579931022828369444848899870097284321410 (-452851659837792792861/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2710398592720510867392359847328059445721369577893766247197212058303239237192713727453033957570586999255916664117113162563869101879121497054459848978086779537928912916369431134551691774287665962884017491822740914017844371624502386348204958443032706 (-1880131919069562271881/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3189832424921102729541988383986847828609745399438109718746388039190223434706710728004562780045534560624913865366999834625468080860075060508997847786969134172462695927998144336236811393345410916125286977103115069583021852345881280297589206625427585 (-918486072630471786537/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2395439723618804823732643953597792558972570636978291652102563994543117644898507303617742653358806585043517519308459605414309033739983128443274781073462535075377793780158431630975560340734031197689822310972565778263295866153174273862816413618438405 (-117303666676999345953/31250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1527334805594952266656658699133471124579876779449852486329689660626111551737098519079607532072149912752655869060970069182289141202329271654641403398676302786334586673629054592342931106629931233797588044651194973957903011724975288556929441229316226 (-1869784084466390036481/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 378334934856799102893132283198395855804256526647712363349590128092117758908235865184146561476033403201373229844682792310593090980068825183403189667862201058010035085355384560679763503350537260113838729376411570240947687058929475137597830732128386 (-938511051766847319/250000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2323333769061495235257339410528061540873181208082616192056609333967342061278216798215749992973882360556542557446240191878086702388248717208858983019930603601709182471502983858811454679851936732022546612966354362389903641763405941789456128530088207 (-939485686529946717/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 571588475215503284715857877046486336574477521983835131797747405026028622940427763512255793122455664950875214463544941088878116132423120146078918566774278557981098511775369683651477321093345815970374023426719245565094918422168147277294611230204032 (-234981036517302906279/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2252133049557312254246238859395166315987357120059082079954612071000630009631175599196492923123518041029032939870393384382049386701511345996022847440384565502822329119740610876302875687358132136164577400745566773704823821865821320686899819041243265 (-7521000373297033137/2000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1030474820941176036328708371803155242947547967973914065996520752438647460796865788166058330088654641195633436503303093113118285509054400491172168402302335198305311140174279707328880015484489345055878115155855788750348168681393729302331919115559042 (-938954549098615390713/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 649237633521046586912459480673585066588517281161709934492064507064693050217867445834359988215394597590766678595818792827539812329083328556989330920895717099052734365912973487465397506294389538157847908810354043830265890922850685675984484285976706 (-58813330305586053693/15625000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1158798258196536394460280087330933944334186136249782537640390395890744177879332223255446604769235365722491567564533181952556831009212940512783181340282083531682847607421413133386330624492688338307761329189275747920834265979012795591316446868570399 (-470574737851779784221/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2184941343496241041749728513252476237830236973280959110315248253825844878823163067524773959331463666688117521920394513306614898527450202331418109616228196503976262523335832270593478907002314974327492608161904486361085739108461269262127919480742177 (-369831378207531832533/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 769173750497099288406831022979129946714214044612186774922367363680613764585841993541139366167302954580361521247056316460903835807912039599326316945062540232239074188256060687911227717714311547992291170219851914797635697188475321843164743513047327 (-466038457715872767981/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 655322431113431483059954085685803427741366514993120040040884080838684952787516794680098386713965095982690200325334075554268757498643508531936041506976556555349366864235821335135450708670224860578846077860662258225118338135772474115284260610277663 (-1872439251221799605319/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2283237357319911803283611098046859997589799572350317359423759685484306072382150756260623570611240343708809113514079740103990355592183693571336608272807791645714370768403446241902036036171207376390094660471441886137620875585198225279502973720961313 (-234604841193350321817/62500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1435350327901315791376597607220318868213621845794050102008091618363886700651511281648504383508209975134870346266694055258908627047389104361171735229610150522282435930991735102641638625118934729427778663543166832325345652245146207609450920180351237 (-375204097304794353/100000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1486093683313148896352155355621679272260990731597019497911790304070605825251862143741821490764440854124907550051492095535113799797372290556270142303659946627474987617735294883527072071258537267669416059925885568840156867679994874267771406406025497 (-1882953115853597804103/500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3147585239914807825189713756933687854436327228636509730509197753519039316998695367460239745770960332151447668499144374266284468020334592690300163696744765109386088067710114596271266277458724310994646428399723417541006177430789006293309660592783489 (-453160680940975120491/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2800149572095377609713713149760952923045345280558426867281103925353021943470540137626621620862693934815862798985580998459760021158215069487849033710226697854018838747858272924371910599881907549423076678247344284943914035890237739624178408581894403 (-1881913765955763412467/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3188798465933104205314150922383669327383046226325499610008083037036920646568493697527306890371655623740105006490278157719200693075990859933172299984963342810485785924985456383965067157318217751143640592611004583055501373848136521559644123763769473 (-1836376696656080228511/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2631742824704917054380959316864441017796256628670478264224292218685942118583758787131053987331033660548182723815355098471239918923327041228883083754456174283735177222184252625515247704052321419669499945277137798395429438615923003860187748108054658 (-1878910558818064141011/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902256966596242174178969958236707453708239991271697589944699700131250061968370327450061401363228398320112888943114830506185735672984466001966164738484529242820758130570081033141922854349091127106372930483778234664558179430202376286331012233724185 (-1869799580072654300103/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1509408890669409521206521652563099147130996806002612508141752547739690385155215022661073156264023455129430752759805107873513815645919508291216757230781179564285382191511461049747547508930870141006064964850080942057056723127557457261137249254015261 (-935631480982308771963/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 675306288040253068050986257494547221095330035235309340612929550092417531867410516082894195474275409892361385912504537087354152286103178160609749304707039280451146307191715346056131007840289635072077334121940006448879469496556187115703651125879057 (-1877490773069030666073/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1989031771497945954965442124471656213257051644019955987183360469716930215329973051097400073445993549822773522600282219283168313312519339144488326513680072714063402527313743587182716092179082140592585626412706032414741478012550818876603436651446557 (-1879376434149740969409/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 769518663962412166192132151021565301684407397161283245013710986346948960164151337062705682587434084811786102395654234467492326918948656373519485552111961621690226171575944628452416576479831620063349441905249248893568788967491158152227740479672593 (-188057974905811084629/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2042804853873856341322297048322414899435387781157021187091704171532091595734896580304672320941839567340947067981440752841906966976302375133262367275446924615015394894819636180921237012179484728073370667577207665873591784045410461952041479157502225 (-9349817670848268849/2500000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1018705124293858369490246140184984280797816586349718730298272206231906756015143835081017235206862097933875082930710540445461624497076540225160823673558754453148604312438828037636016816467026041737033984174785135066210498080344441066858698868326685 (-938630170370903584989/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 665273687293494629376931540906996262035520524569877680494536773531373260888882658290399896960496017100350266170992505405842074826336632854619304330374629423127370598807424963369477522402482815220712786770764551007284825284596513281122157101441297 (-941050422792326631/250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1164248474399748948469797199763217664984380053358351595039768251975442450628167071132021896523001171641388508897178238448724099562754811147412942520691333594488514981390720905306735402381361256133989189357590575093103627981046476287158598881685789 (-1882671797820069226629/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2192449058902899134948082527311692105962617133533649186611186515974599689888665353554944490455429844616040249578444922676662663209763400576901031831126911538809252074189360104149705161023249821496332551920643829665716622983655266381417480560705667 (-462923818499920893/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1238902261643702670313709960952232348348696082901513032424392427198528779217954911510114554826092533827896906471876314735839785727366818823944120067867301048035191705082409855009978977267685178171655770885079894248498193124117865900346292570063112 (-74970755858070633081/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 399791146673649042345789835313557034004591901066038139905440441268180394741208146674169732094039833403083728389254597678004850960964498515236888879830969156132023333511242423463054835406117303801676759926969868439759815146501072480499573880058135 (-940174038089678109291/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2358693103534076474482823086463361927590040507371400635843196266353291109454308981843281832510910942271324562731247059185784708427277913779133350775276961259510923007859740731638310862554550777831081471510985790996569351463148054948363973326442625 (-1872204444067018563/500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1409330094627541752694847980502731612793101400327155704382653854625502670652954518171653933597714237194167198935466149920027482011651525960034525168350724203022018094406588314604066343153234741036692356152258193696560403909139848446981778932924676 (-234840381260713193841/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 938145716298471573682285082268352009701007275720292921202055818085335558682894375022944617029775602766768218508114471512302646898726530773457320001850131805167715750289853645032680346010789298604235656141280076181861221095335045769491539885457679 (-1881871034686302884757/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 165445680856077421298781052625502207446760743601183289402949512101370093209465447560526429325193046919142122961329582693467656912210680176361540486335144605975146629354055124726093014600693027319643318931984789684060070309402295060663648355516698 (-186713847971769659259/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036145799585370445421989835946533202022897260232150317902488450364166634045331442547500395094929874011898884737968081186735800972718126916457833048871504448288258011207453123622879374646325170902566585736501331015153219728218885982165325517496602 (-74942496319026161667/20000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 407880021213222936976200663809250767613630866910993089053844633189351108241934091234191447007995790873365673894725211109006595495516172869285763468185084257633562281737743476585687166007091180162920309449479877521333353350368699306752518082826370 (-1882998837800167180311/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1316035013487736673982698767767877310583222719110528067369824732311163483098648033655294837765946777734132535746568966756984639707519394818902061228254299140325825882014360148009680698356015457652082137895214430976507148895354428705988848447475842 (-941366610690407730711/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1005777615499838011510189781090687662418550250770524924395126443471046886355542468927611451856572570629813356343542619881105463199457004377241844083511205964325549554407824271071153249860494687861584258950976003533442270458697682635558683022360858 (-465959042206906895187/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 707922854591753407560609447342672036163385725006370039360035359452988647847604666965847011330648578044503573111756406022781250645407213446185618015564429436453068218889337605492360134495427206469878927471361239777755374414339702409211662066155803 (-117689245072516234563/31250000000000000000:ℚ) true))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤443) (j : Fin n) :
    Fin 443 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 288 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 352 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough443 : ∀ j : Fin 27,((model_packet0.core.support (supportIndex_packet0 416 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  have packed : ∀ j : Fin 27,((model_packet0.core.support (supportIndex_packet0 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet0 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet0 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet0 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224_packet0 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex_packet0 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h288 : j.val<288
  · let offset : Fin 32 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough288 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 32 := ⟨j.val-288,by omega⟩
    have atIndex : supportIndex_packet0 288 (by decide) offset=j := by
      apply Fin.ext
      change 288+(j.val-288)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h352 : j.val<352
  · let offset : Fin 32 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet0 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough352 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 32 := ⟨j.val-352,by omega⟩
    have atIndex : supportIndex_packet0 352 (by decide) offset=j := by
      apply Fin.ext
      change 352+(j.val-352)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h416 : j.val<416
  · let offset : Fin 32 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet0 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough416 offset
    rwa [atIndex] at valid
  by_cases h443 : j.val<443
  · let offset : Fin 27 := ⟨j.val-416,by omega⟩
    have atIndex : supportIndex_packet0 416 (by decide) offset=j := by
      apply Fin.ext
      change 416+(j.val-416)=j.val
      omega
    have valid := supportThrough443 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1575330991154301397375816591656236992436224497739178779387733317587480214176969211070406643369391152983166595828533548835445511222478693521674792412538542432734474045984464077156855497461488311194768752115444998499064287270612934386922096273817856 (-75235325014627652733/20000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1647182206722729521810906786415700797405432942810630992559212502155486404414571870678423459155349726239568396034144584841996042465789160565620503345004613522991152479918522902933705115638213724710816074706190565099100768061586441314553758117949698 (-1869545080860326534157/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 5193279891203291668698993804215879061468937983837448332344274456651895979911100100372801342217243896923956353808984971105123539319366130288149456077456195394274122812004211947772018947 (-939938007812771412651/250000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 296171426592471166035379104661601271232479175082386179222892452865478408151574442843345827192295445204887148194458425935591222981062191751283914228653110382869783191101347540944477365304867989558355050506149243746873314847369513256770731646025985 (-939585617615380890639/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 516784898093467867446708051904148554748794579494864764098132521677540586310788502347508226026102277112258397106906638463088417587526080693109736322748843285847246139167037342569027431521174846367770469310500808917177781654405729634798233681035520 (-93389525363616760203/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2458901091263963884247818235451900744111487605138321308331724205533511190307847692676318131146430670248300898993794593105195108943519829018053245135487263469508918390813240679072923907 (-1880685970364061558387/500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 12 5772055128338700302601933122955801188300248908494363450161271390926639486596554085538469313276176567659474868170193484847183232160867728996134995215089484268973537137250367577301876993 (-941083063469128802421/250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 642175476922547945261435685935986166040259558955332740215300712819296483769081453567756738730728680108889755639123129317413448881787728749815156237654493607018183201577819827677526925213393180746005559067183841908949855198219798641128550461001990 (-1872987911265416339193/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 104323951683437061097569268237670568148817864056118366515914921678750848795075721153386436133141288556146867269084247818283334931691030086932137746744224086652917913275534418971651022023284667372820018381213733138497536509674236536534598208065799 (-1879152866313947108139/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838236109773456651050948433126001971755486617217615192140016564089937462361206378354910639090111341825396990291545974780230632825927968914058278012870087536593460815489069942844123183551990875603718259755100021323004116480833901583067201899340040 (-1877583469391748983361/500000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1107245259969735594137962541693446141537110776660646568000436508387748782916536225995982647966634591352998905353644403007882011703416449823725988564660589142081069244263169796228578613468854737748987021861636058362974268623278469701660965827211394 (-1868690584721562112119/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 524826601640315462979841308921664692500255232478679897585602013334398542388729888236098822054467912168178438730833804607686474670020861934901632397825418962740251980499784577283963814674503305106810611865730860724530146732587308383179092964098313 (-470541413208131803689/125000000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 884770604987092260467566282121003086860398415783039907846141863344555825398496924860428769436369963378728975090993185453009318105658818328438823989623127139325940843204337978341858507303053340511220909951557130604515053753128051525764092634513670 (-233191750390255847667/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 694447162079942207230647215755792746091700904876681683671158165510400739381954612542396024849754559879377948325860281798792836849459277384265265412240681649180508221978444760761122148385462535102439274527839615342464080249251850084310406247551238 (-468281203660599901557/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 445816777686494101903883937086999206122756161003229683425377762128297353314079304023322693589160556590575764800180473285166303350623075673035406298590812452793406832009353510181010460400238529834247501419192818358033329579644230760828198406160651 (-941388985283791633833/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 972731847613083843871566773545968966362658812439740660887920856553883538494425974874844369671763652794655918616323840086216951592773933015450555741520535075023155484886020433619421816777399372338480160530707991838489866177445087792132654383341833 (-58841834538068569761/15625000000000000000:ℚ) true))

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1105805411650067054752615329551561401758236260123450334182764111389274157747677847816746034899434533119204871274057565294434520311136696971567317062683933133182090566959414570871989253618595402926586554399200791755413016338090389150510029486825602 (-117201950897149713291/31250000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1242411356332868488863033285594057961381875917918785479140483057227272443498953061242587813058046694674851191482808317948745502806353978408480399732501273048495713852768902706647926560561887220127634820242215297366522314693845231176208613054288000 (-46925034420174499197/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060670965044954034182200268693425434917140265890674292458455262595003710814474795223953894800287675741539142645475279180819303217584972551322968602808583845383562111552923062218468617832268671371638917919794030312774205756000896742211517943537794 (-116933221345146628401/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1529189998282381349990274596769481395113051274334332384990828710709671390105482694097322843834272527117161499926656873465066109483522746484601559058890373670671795046756608922419405287996937321999869507779253225141132868707923994869907646537339010 (-930005611010791424007/250000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree4_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 804236644843661973245725066113905323784789932551471221463062748328745568672024800212080652984019545185946623163447555091293985658571072376899157908920161879018216331782779973722633962407993523844765672582721327063010286675899542469923172035113089 (-1872025167136656669309/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 101885047263817119384366725513581299383413815043722059318714263191274937284879555258836915614412828572681382554548617598662260103106980862828948062230787894725868127967298505916629809427431334934655233049660986684662560493251188794855092568322307 (-939563687007160960479/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1859441724063514960604089953084494978977121580274063784864240459350014110708927052299494471948479067685957302731743503076180336030678028600437648804102922625044902645866173915312705549319899638725585321311281972838337395076869794219285119222620419 (-93801979801756090881/25000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 853696928415793624356813190832482172917531307261409140347631108234640362080861567180895714723957235130452528292783035034792804225039277061504629355859888812259486229218687890418695306069363783365793584537438533569851025860015330591853207891669121 (-932229486265233785499/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 508499317128124448094867257014228946072680220104472489973413612776418528608206890626819675037489577138812247041971964053125555262852227659073688068015850117432218122503559948452780307476258811535250657186397637418291386872473837449199048925643010 (-941075219998208309289/250000000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1247107930623577495986741531835513008505635540961427792558156496173398828463508706455584846658082642683566143530560267489436592810243948109882737066607811733721973757537559608007460789547851188373425805402880048244934410374861965012658049010290817 (-116305638093820713699/31250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 905890550919847207765691906364498199079909243841353455478576021928392159606209806694811962540503014766117084451358151362582504951512709913724102340009404624876596739014375478304314088670730351447509400143957626322742621447592022021611075829317763 (-1870735373560825337253/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 575264426547079405859821069693014411427193012970399095574309080079283629222010703162535447227318534507642121886914260819109881924718486993841118619349835102986438756892925934477822159503773885789365461443527002555237126398823640943016559177097484 (-1881674749955282697393/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1005929495156705779350126333224204699511534635149882896475791981730844098557428234120567927499501912568767110356636069661202397882635169357340867772459308795500790475426713185642735916257717029798642496509703548890538546186907898140791063744688385 (-1882944843786315549753/500000000000000000000:ℚ) true))

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree15_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 985884532128870946771736724727414584116931708130392584494259378767661229737609430370365778854336031220046361513928447099525873147859767386874281721623247291612879900809047142754989226711568901949225083984470061915654709863932596241185630404378881 (-936753471113522037/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1051163612018823377524676317861663546177490939871793247187935823314084589621952038534342252665250905717565904104744578831688352857639829015521426841688337657781964240414353222637572923947622273096783301405264493659534052393703558119330115294757121 (-187590444615021814521/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1962983016834312440476795075382134039151987558085107065440087203312737050302810181867997484358167945177462631049735212236897562038221041103476052916364880791436896161156944606181810492927142407465550884797203312332740970371368907258237043592823041 (-933182726764545530121/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1479930823067422424814682086954557480675720979647904586449030138476215590720145861100728411460963325600073201788266594749144638035032064280051771155731344378746287148077066767954094180034506598633875380983811166580417906329187659571278061659652353 (-464292058067525015571/125000000000000000000:ℚ) true)))

private theorem packedTree18OK_packet0 : packedTree18_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree17_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 11 18768249224553311097505908775683713741180290712505980518393002494692330551721407197053717982986958757116433299461915958154042467301871321513386396212442023631521743110 (-373874484857021538387/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 239196160519826678116948503487044882985885428459237377129630550060145133872348035025650332715842056571707195774103561471372974135739527040794856787302297876040879182674811355118992857003673391286318589294086614376786286896949870082947460004327686 (-15033201351686663967/4000000000000000000:ℚ) true))

private theorem packedTree20OK_packet0 : packedTree20_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 260917035206413211904465646282558244314764641398296176693833516262566349019443627493745958323624425121697507678450689399932626500176242714113309233826435071874002635135228143870932336089834239789423376616035815921183537396903260169180077044834432 (-934071244148810035119/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 853280359842258365425355046735729555942225645581158685835507743738896724075534307139028366745599772888227026281520428465559391943637175040842989589630556208828762871378615272472942373169796597080513340190713618541763276548839481484183746091077894 (-1881367856894895106071/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 674948585531632494324992565321514773359205119426281322865104280091529796632384249534246167659223923935894653304190548053069581257422469320708025787491451020897089788371685929853443432826347923810893755694278163651700227051871250328923579302093062 (-935678472756992461317/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 959631543476298921238257088665940353007876472951266079300802097684760465623012512203153309152165933238471758193084178868705666997207331820898166681814079224416243848056488936783686509487437866921882841717689526402025149053643429489561664106529030 (-467362978946741026659/125000000000000000000:ℚ) true)))

private theorem packedTree21OK_packet0 : packedTree21_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 156459489530516214464499314663691180727142629290643352573170217034079194958094562963710991961337786359967489076359324989787349874909671253396712078495621554750032494364876019760798012499644169749058436979411288221172159563186331257128536827236480 (-465682503658760240421/125000000000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 74501100850793987236860873686847442249598476869378985806355509250857060012765456304677035000045005687713549940277449805983604291320665646061703635046695391999997903572683140571094581000729525493966367278923472957620266119152949241053080465445139 (-469894850955488320833/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1006238021058883448491481864040578077096033836533083389036897377872932333832238955411554147909152995982716207946417280127833012348846375123418506340564704442536394350337778052611834981604149613572590137665610050967002758976778180459260860337025154 (-1878148039040444182089/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 574620051511708250387585836242423771751488361395651390870999848395691891273461131822601870278823741613362589845602826619513076400355885351393378824838714005628011255303350188572617341188034627125886649426967330470708298873464884986595994709541139 (-375601896709456429329/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1239779444151734592683099323450874407144256256940489723287256805182065579062208950280501999618327461131344194046647600774544162675122695028788470464215251326467023309811291038150301621253639234686332977083047426838159968645052872582162277305712769 (-115633164101707270359/31250000000000000000:ℚ) true))))

private theorem packedTree25OK_packet0 : packedTree25_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 409743106120859313060617353841566140631134260614554765606438763459267461007140351518485904946394034605409891378914377149637049896347752891994374814832335499934443154266170377394910221059234723784141995861361245850102498981280862400823158515491081 (-1846052322531620055759/500000000000000000000:ℚ) true)

private theorem packedTree26OK_packet0 : packedTree26_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree25_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree24_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree19_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree12_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2867817103498870449271208686916712394739336103670197979228455984303995711783073287899976942276552931057629824141510322194963594388983494570459751275130639348515840501196387199701691911694265711133000695206853663889221915202509474419006376649916546 (-1876304438006368837443/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3145438842534567484156205136070596696976349213243314790228820466738960381891313596905644300258874350183640505590243206857539845421932739765216768915121201409013364486930804964633041853191295065296190568429201579931022828369444848899870097284321410 (-452851659837792792861/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2710398592720510867392359847328059445721369577893766247197212058303239237192713727453033957570586999255916664117113162563869101879121497054459848978086779537928912916369431134551691774287665962884017491822740914017844371624502386348204958443032706 (-1880131919069562271881/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3189832424921102729541988383986847828609745399438109718746388039190223434706710728004562780045534560624913865366999834625468080860075060508997847786969134172462695927998144336236811393345410916125286977103115069583021852345881280297589206625427585 (-918486072630471786537/250000000000000000000:ℚ) true)))

private theorem packedTree31OK_packet0 : packedTree31_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 2395439723618804823732643953597792558972570636978291652102563994543117644898507303617742653358806585043517519308459605414309033739983128443274781073462535075377793780158431630975560340734031197689822310972565778263295866153174273862816413618438405 (-117303666676999345953/31250000000000000000:ℚ) true)

private theorem packedTree32OK_packet0 : packedTree32_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree33_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree31_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1527334805594952266656658699133471124579876779449852486329689660626111551737098519079607532072149912752655869060970069182289141202329271654641403398676302786334586673629054592342931106629931233797588044651194973957903011724975288556929441229316226 (-1869784084466390036481/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 378334934856799102893132283198395855804256526647712363349590128092117758908235865184146561476033403201373229844682792310593090980068825183403189667862201058010035085355384560679763503350537260113838729376411570240947687058929475137597830732128386 (-938511051766847319/250000000000000000:ℚ) true))

private theorem packedTree34OK_packet0 : packedTree34_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree35_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2323333769061495235257339410528061540873181208082616192056609333967342061278216798215749992973882360556542557446240191878086702388248717208858983019930603601709182471502983858811454679851936732022546612966354362389903641763405941789456128530088207 (-939485686529946717/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 571588475215503284715857877046486336574477521983835131797747405026028622940427763512255793122455664950875214463544941088878116132423120146078918566774278557981098511775369683651477321093345815970374023426719245565094918422168147277294611230204032 (-234981036517302906279/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2252133049557312254246238859395166315987357120059082079954612071000630009631175599196492923123518041029032939870393384382049386701511345996022847440384565502822329119740610876302875687358132136164577400745566773704823821865821320686899819041243265 (-7521000373297033137/2000000000000000000:ℚ) true)))

private theorem packedTree35OK_packet0 : packedTree35_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree36_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree34_packet0 packedTree35_packet0

private theorem packedTree36OK_packet0 : packedTree36_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet0,packedTree35OK_packet0⟩

private def packedTree37_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1030474820941176036328708371803155242947547967973914065996520752438647460796865788166058330088654641195633436503303093113118285509054400491172168402302335198305311140174279707328880015484489345055878115155855788750348168681393729302331919115559042 (-938954549098615390713/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 649237633521046586912459480673585066588517281161709934492064507064693050217867445834359988215394597590766678595818792827539812329083328556989330920895717099052734365912973487465397506294389538157847908810354043830265890922850685675984484285976706 (-58813330305586053693/15625000000000000000:ℚ) true))

private theorem packedTree37OK_packet0 : packedTree37_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1158798258196536394460280087330933944334186136249782537640390395890744177879332223255446604769235365722491567564533181952556831009212940512783181340282083531682847607421413133386330624492688338307761329189275747920834265979012795591316446868570399 (-470574737851779784221/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2184941343496241041749728513252476237830236973280959110315248253825844878823163067524773959331463666688117521920394513306614898527450202331418109616228196503976262523335832270593478907002314974327492608161904486361085739108461269262127919480742177 (-369831378207531832533/100000000000000000000:ℚ) true))

private theorem packedTree38OK_packet0 : packedTree38_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree39_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 769173750497099288406831022979129946714214044612186774922367363680613764585841993541139366167302954580361521247056316460903835807912039599326316945062540232239074188256060687911227717714311547992291170219851914797635697188475321843164743513047327 (-466038457715872767981/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 655322431113431483059954085685803427741366514993120040040884080838684952787516794680098386713965095982690200325334075554268757498643508531936041506976556555349366864235821335135450708670224860578846077860662258225118338135772474115284260610277663 (-1872439251221799605319/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2283237357319911803283611098046859997589799572350317359423759685484306072382150756260623570611240343708809113514079740103990355592183693571336608272807791645714370768403446241902036036171207376390094660471441886137620875585198225279502973720961313 (-234604841193350321817/62500000000000000000:ℚ) true))

private theorem packedTree39OK_packet0 : packedTree39_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40_packet0 : ClippedChartTree 443 36 4 :=
  .split 1 true packedTree38_packet0 packedTree39_packet0

private theorem packedTree40OK_packet0 : packedTree40_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK_packet0,packedTree39OK_packet0⟩

private def packedTree41_packet0 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree37_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree36_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree41OK_packet0⟩

private def packedTree43 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 1435350327901315791376597607220318868213621845794050102008091618363886700651511281648504383508209975134870346266694055258908627047389104361171735229610150522282435930991735102641638625118934729427778663543166832325345652245146207609450920180351237 (-375204097304794353/100000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree42_packet0 packedTree43

private theorem packedTree44OK : packedTree44.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet0,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree33_packet0 packedTree44

private theorem packedTree45OK : packedTree45.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 443 36 4 :=
  .split 0 true packedTree30_packet0 packedTree45

private theorem packedTree46OK : packedTree46.checkList model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 1486093683313148896352155355621679272260990731597019497911790304070605825251862143741821490764440854124907550051492095535113799797372290556270142303659946627474987617735294883527072071258537267669416059925885568840156867679994874267771406406025497 (-1882953115853597804103/500000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 443 36 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3147585239914807825189713756933687854436327228636509730509197753519039316998695367460239745770960332151447668499144374266284468020334592690300163696744765109386088067710114596271266277458724310994646428399723417541006177430789006293309660592783489 (-453160680940975120491/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2800149572095377609713713149760952923045345280558426867281103925353021943470540137626621620862693934815862798985580998459760021158215069487849033710226697854018838747858272924371910599881907549423076678247344284943914035890237739624178408581894403 (-1881913765955763412467/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3188798465933104205314150922383669327383046226325499610008083037036920646568493697527306890371655623740105006490278157719200693075990859933172299984963342810485785924985456383965067157318217751143640592611004583055501373848136521559644123763769473 (-1836376696656080228511/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2631742824704917054380959316864441017796256628670478264224292218685942118583758787131053987331033660548182723815355098471239918923327041228883083754456174283735177222184252625515247704052321419669499945277137798395429438615923003860187748108054658 (-1878910558818064141011/500000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 1902256966596242174178969958236707453708239991271697589944699700131250061968370327450061401363228398320112888943114830506185735672984466001966164738484529242820758130570081033141922854349091127106372930483778234664558179430202376286331012233724185 (-1869799580072654300103/500000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 443 36 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1509408890669409521206521652563099147130996806002612508141752547739690385155215022661073156264023455129430752759805107873513815645919508291216757230781179564285382191511461049747547508930870141006064964850080942057056723127557457261137249254015261 (-935631480982308771963/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 675306288040253068050986257494547221095330035235309340612929550092417531867410516082894195474275409892361385912504537087354152286103178160609749304707039280451146307191715346056131007840289635072077334121940006448879469496556187115703651125879057 (-1877490773069030666073/500000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 443 36 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1989031771497945954965442124471656213257051644019955987183360469716930215329973051097400073445993549822773522600282219283168313312519339144488326513680072714063402527313743587182716092179082140592585626412706032414741478012550818876603436651446557 (-1879376434149740969409/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 769518663962412166192132151021565301684407397161283245013710986346948960164151337062705682587434084811786102395654234467492326918948656373519485552111961621690226171575944628452416576479831620063349441905249248893568788967491158152227740479672593 (-188057974905811084629/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2042804853873856341322297048322414899435387781157021187091704171532091595734896580304672320941839567340947067981440752841906966976302375133262367275446924615015394894819636180921237012179484728073370667577207665873591784045410461952041479157502225 (-9349817670848268849/2500000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 443 36 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1018705124293858369490246140184984280797816586349718730298272206231906756015143835081017235206862097933875082930710540445461624497076540225160823673558754453148604312438828037636016816467026041737033984174785135066210498080344441066858698868326685 (-938630170370903584989/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 665273687293494629376931540906996262035520524569877680494536773531373260888882658290399896960496017100350266170992505405842074826336632854619304330374629423127370598807424963369477522402482815220712786770764551007284825284596513281122157101441297 (-941050422792326631/250000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 443 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1164248474399748948469797199763217664984380053358351595039768251975442450628167071132021896523001171641388508897178238448724099562754811147412942520691333594488514981390720905306735402381361256133989189357590575093103627981046476287158598881685789 (-1882671797820069226629/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2192449058902899134948082527311692105962617133533649186611186515974599689888665353554944490455429844616040249578444922676662663209763400576901031831126911538809252074189360104149705161023249821496332551920643829665716622983655266381417480560705667 (-462923818499920893/125000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 443 36 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1238902261643702670313709960952232348348696082901513032424392427198528779217954911510114554826092533827896906471876314735839785727366818823944120067867301048035191705082409855009978977267685178171655770885079894248498193124117865900346292570063112 (-74970755858070633081/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 399791146673649042345789835313557034004591901066038139905440441268180394741208146674169732094039833403083728389254597678004850960964498515236888879830969156132023333511242423463054835406117303801676759926969868439759815146501072480499573880058135 (-940174038089678109291/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2358693103534076474482823086463361927590040507371400635843196266353291109454308981843281832510910942271324562731247059185784708427277913779133350775276961259510923007859740731638310862554550777831081471510985790996569351463148054948363973326442625 (-1872204444067018563/500000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 443 36 4 :=
  .split 0 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 443 36 4 :=
  .split 2 false packedTree54 packedTree59

private theorem packedTree60OK : packedTree60.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 1409330094627541752694847980502731612793101400327155704382653854625502670652954518171653933597714237194167198935466149920027482011651525960034525168350724203022018094406588314604066343153234741036692356152258193696560403909139848446981778932924676 (-234840381260713193841/62500000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 938145716298471573682285082268352009701007275720292921202055818085335558682894375022944617029775602766768218508114471512302646898726530773457320001850131805167715750289853645032680346010789298604235656141280076181861221095335045769491539885457679 (-1881871034686302884757/500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 443 36 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 165445680856077421298781052625502207446760743601183289402949512101370093209465447560526429325193046919142122961329582693467656912210680176361540486335144605975146629354055124726093014600693027319643318931984789684060070309402295060663648355516698 (-186713847971769659259/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2036145799585370445421989835946533202022897260232150317902488450364166634045331442547500395094929874011898884737968081186735800972718126916457833048871504448288258011207453123622879374646325170902566585736501331015153219728218885982165325517496602 (-74942496319026161667/20000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 407880021213222936976200663809250767613630866910993089053844633189351108241934091234191447007995790873365673894725211109006595495516172869285763468185084257633562281737743476585687166007091180162920309449479877521333353350368699306752518082826370 (-1882998837800167180311/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1316035013487736673982698767767877310583222719110528067369824732311163483098648033655294837765946777734132535746568966756984639707519394818902061228254299140325825882014360148009680698356015457652082137895214430976507148895354428705988848447475842 (-941366610690407730711/250000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 1005777615499838011510189781090687662418550250770524924395126443471046886355542468927611451856572570629813356343542619881105463199457004377241844083511205964325549554407824271071153249860494687861584258950976003533442270458697682635558683022360858 (-465959042206906895187/125000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 443 36 4 :=
  .split 2 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 443 36 4 :=
  .leaf (decodeClippedLeaf 16 707922854591753407560609447342672036163385725006370039360035359452988647847604666965847011330648578044503573111756406022781250645407213446185618015564429436453068218889337605492360134495427206469878927471361239777755374414339702409211662066155803 (-117689245072516234563/31250000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 443 36 4 :=
  .split 0 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 443 36 4 :=
  .split 1 false packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 443 36 4 :=
  .split 0 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 443 36 4 :=
  .split 0 false packedTree51 packedTree70

private theorem packedTree71OK : packedTree71.checkList model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 443 36 4 :=
  .split 1 true packedTree46 packedTree71

private theorem packedTree72OK : packedTree72.checkList model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree71OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree72 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree72OK

private theorem numeric310Collision19S0Grouped4Support16Fast (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision19S0Grouped4Support16Fast (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision19S0Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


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

private def supportWords_packet1 : Array ℕ := #[504236920633436244915423863863030068155515330669333386245079853063656364400292296792345564849649027140388942909168232042959030950054113962905775674380350131785352249758240047124822074974746645161293172003714724208506498542025515664959811349248819882179543726461568859460207442710270417618800725437299406293149583634506102594396380753705909385142619186909488757702277395150739870279195364056898858242293389371070480,
  614333692273337091549620947667742275314714535606110860337483320811573656890888633869918073318222709719272547712585182832792874346545163414203668814229173955090766329484307753719281752243191947226251462341302188746521532960687948375924680386071403588033360155543092368439510681375383524616142374149963579809256474461658234678474762759520279686613726114114035450278849155350412027883990764186199005706299603337522994,
  669333675359594207688634291424464288036442521162828161039869303197857038638175652930839624589572129175112060023777875211719582238546235613130659921929320248638474892494899921608248863024313368142774815942326769070721286127244551063716326948584713294379207005132341216282700777496566977051044235983119164316670147492629715661159422500510589814918497151939468129100963719326614117398640542048784542952677134039737769,
  687041905103798888424937313287371308606082151937232840865581531338451219139587329230985527150518309883374040853657375292224187374613323528114365999108239733051790273624354407431307645431139562491206796459171831655661450982482175276353512291788067882742445774886041927807716761283246684542373537812061769529262854077098390462912332413496005086265151952229760635437278544356767355069180975498818905993217514586687096,
  353797261215322857492515230928640724974390192696676814646075443762550797417807673940531609798572413634708586157183217702295941328144579495357578706660484165163370150829182660143679288726153156084051931224711181395283306566864940807217958274195835747051846924921503386595617176338068126176287877159839030960327724120107309130876243261911678087920646186247596048940299865858132027893946309547066567356194176961443587,
  798331235480883942387162154235677197145511030569587568395969686379892867707341987158263047550538687423658119052668619089088816938677379166916770918309595525538079350111584328567147009605510448547401813397747135296695099577272572504956048517848272467985372389348236462301759104323004792663593625767320388101547567939936145802663039802976756351456113178288571309484269838549360656532252091029614303240577994895758366,
  652028710559489136452705734092204171867207668478520980001207847310194795824865103619420783725593192588030185179727442828517752493369199815498933882526820614903720063091616440502316936769294074899577987927883797757553301418785699615352067264516392927650932075407640933952858130703535143345998446073271333024883633458836655543831575918144527490141382102156773787930475758944718479844190704530214377251183129628508318,
  375160492909451191243818334904639761422827377410931512653441195824993326942540195834527970552751465022927380704557956401814361972708790832074946049918910820474238995994803334339129494389160969495250004611775636521290270473101279861922067849855037483111246908237876857463200224208277052277870366190615922561225400451301562346388227239072660905936789778634605142920435846298419569968034018451239481188741832348389889,
  709880333746453576171349230966452447896207273168770486542232974465883930418609418513508410335616698982369574652548568384276545307135073031298735355882302335182491205572006411387057176336690939353011843094700754420475138703997408192298319677284838873241058469860425077087298554817953414853084394662027109127435349417866863810537776611064962628563363146416504182517279194191318716453986048766734478974639738999904721,
  666444677580124508179608629734682775459978316825618464525855397078641953936770023651076547872430746129636950568513902281400152404128595839383329588406432929025592842276094346045053756001220445668601293472795735735354331948505604506830180617385069084446853818181352175685490119014914806108281093560503263103419073771429629391676624870942264029204435759038480809696446166184810145383867054631843247245466150346975245,
  670871767395621284417128437309170265529311231921543589106975557460354952566051112120473151155624203663613263381402959705866595594379111263839416090727504359403003009746464934903488701264314422227884124616876283891672082774107341876871402377120937797240738291864654574474367061437164114372909536136884393491619108778575467615134592733426808384189401162595933853769078900223536265596408204432574440819680517232629977,
  660518064573938812977601378314756002608693511405682608968096564558830575896194616113064761021061648557480456531949589676291172593692994310679634429549217703245573387510271800889977319409679841827683169395589006721683242623907861397505376410412181259042793739739892319826897857208949208819862495922433226237773780256254752784143652894840466220050876299882192508622841903120102672311137916097556371094528937783569959,
  695554218871749501135981761042516106673439326442024217537510294363611735865105868890685265207825806054527269366151390356580812714607812824306053698214403594731591260626136401146049391006419249145539948350043204866088918005173189471193315590621208522188027364499951543751164544954444921846007679526393399009989974829898433855655296222924582875222544477742857150304947517996119385343454996477225905058220380054379249,
  467824656056641730449571373168588671741392113276757626033476599116575558277282361760717816558116011646414920693425119068770980486666682599192877553113010772142022778272594205801903314943857755023540767106226826635830759623824262427919659253148704033794951660710755898965135743007211166534508046511942802376404596107370377382397290824808743300819120341281549522020414462478433885940616889336074914181242870259540720,
  703239465216787615183232727113686815790782521960864264902058478389036995413712124220057843905010886724451398600553928280326353362310616987719353148862136989992501912601464906639304028046264332095998695586080374446711105447877256500521054529563584975339283629021458897794840455122805254713838514289838800879159214522241555372271544060696084719474042382524745821790004189001105496380430305679135420627413292022304793,
  11482433934127168249764822063526259051838327885926484561497321041081007511412201468453638427607127628215777016659342268154877241063478870843270070670913431212669896364492736292824789062533646965074765265802049752709761747132005319447052657038506720142065818899466472250298576444163023573738763790579301019238922]

private def model_packet1 : ClippedChartReplay 128 252 33 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1839884177262564599189824234104866750194830724600433780149001656585034754818265782934762834348516852583788198149727439193899977749866310370545126823952734407180181664924792201850065915977264667943746958792275176897412328286043982004347471317516544 (-52100671380557134572697/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1915589635407854636840757141680027625770729577528488079142181167179533568109433592279434609962299065437136731513295757090083425721466813138270948569080592982737136367790188608802502983238851224398349105136625267596649961594403919741616929598947585 (-414310153214085394638587/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 3013900951211029356768316496716954115283754146282839652338857949231739992466498981633175081499083781782641800540526351504617574665952027150078240713431469094337732623856858550416044291 (-83208727623216644399113/21700000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 385264799090825912440973061273126985778977392373433911484898576229047232595826165999711249118271008609250888173374225105340714014895203192735804582762587998957214358114995907360069150579543229626457926730511768409750657387721126067142147734585600 (-207985784936150073789043/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 496261140373034341267543748069763052810168097091830678736724239937387404342565230366078614353235743558390321947637090528981763511853711331201368077841591810154421745840178084896511191983883613054914424326118773152555182515785468375025613218857217 (-51648467605270246214053/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2888120533378183888796073915797897699182231988418868867310479456643426210336319098529041236305173362865850785446828038826703003555578018826637418657584333691426453042266888838814798083 (-41650797434395718996193/10850000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 6201736275160029332768073934940272429062854446462080279104525906410735955500123782623710232453847459291561081485773069313406530050965184971649655093475547405464643893148516861625057536 (-208643021294356809721143/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 894927970535153109147590796417948930324514411564774954779588493940839262851031213674591425671553495738187272307772499662963478829389950528028672956582732399905096514878811280523733732444612958348208216918015928375906997003213321864657443521642752 (-208808723015427444463921/54250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 734917008676698501898290646207639175475973152707421685298863639816865667279821003991147629869147410381662972234415718255171341835591778896607256475389612420638216345878869987362079439054472879968625292490594173549883433801901108483646614675763330 (-41856368543213160692669/10850000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 291435755857763467629705452788086621328188471048748386730308697498902905987719363129698189436898178890115799415189053544016070684720424438544331921161896160827656872234042682130476865262923235597367263015866462573229351162853227952925980105355529 (-209547228832787122640281/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 493439398156014542098960232019251565515997963630137942740421470968522258912007502765682528428602495088701249384935458038149268139164121321494581320025469685558193347006137657688469811263206356148849360021352690280329909963520443336064550155001986 (-14900963469595316656927/3875000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1039983748132570619173862882171741650336356352563227718330665809038764489717631992945792208340684190794329662993477487162042127132551484249969987649253681161125139935687174742225190907616200969063639567840735788711055598362439533466644482354032907 (-418942213524714362481583/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1067768739148027582753920279455191882638592829785094598765989154025019308746001184426914241328921674266510766147049251740858780280712584705602699583519289735303961149194513179212542406103873162357887104192768588316046481735194928069167365858156813 (-836812985668480113897/217000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 432445898026550109756669211613400806457184355808122850405133142989527695519563591060835871109279804385342575220945252958751421064593464385638959516459589479859401798638667205689989176468825526842100995961147228928127152529129185885704422166499598 (-418047094378875532821059/108500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 826877575287329501707750268803335018183605215929079216235443755051110830222991601304892260909711405549059131552200452404447610717443726542655713171267595985997809005743298330424212347545742851414334440398991285008072393049840569766871914437783682 (-209038508055706952581591/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 525684561512989935845478301191438078406058694809850683908975806075443451977838582081188118515780492295037354736583334428219952836678793387700016922876956868080800988624510706064151917108297935191661769515715055856144240490161104006677248648134929 (-52154311024620592316999/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 979330264645320355710390853057306378396813539936387809175915916913210734899693477126379729041143477831011753915432363225341895388789382393888894963515497968411103653114415442365988332960571787961719834253212660164916361909259247023789484850360595 (-52246074846393183102037/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 676552685800574094549955757175488740922087741296477215722887644165174373003425621831639455188455099063674456532041899283325388787184124998825581222091172220843503335707740387686563054154625170063361877287222649388619918568465200068634575518077188 (-52388662194667425840427/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1341584370336051335020225940047015461040359956863797398883543160001187285340370186916995751564200258228416623264308518580480953349547659757708510010430680481636533767914195476355186325623571317368309835022031545239843241795864708138512945303462018 (-104595300933410508074729/27125000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2811457795259463340690933880279168715642581975327369161000295562329422866033680791269355321481232796102285860895969226740943653261129342924115512551198585128317688746101014726225228906679333137841875456754113806635039243912816746913481365182038277 (-59860457790114461489979/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394804126399308003600951252996211285931766180422445904859791654359881090591712771935364296106187717432543504953771437269877872840255423824420627323499260500946975503068848223564569035062802529083071561820903076244574552130399067640712450236113026 (-1480477869511310232699/387500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 795659728950851256499920683644553087733209495271734701487153728988827497286985212956583737879574024024539099379324351410842580940506222894481570071941538702825792517010635689071904458305263500488528809157551149094977381396300040440041810498846977 (-419404037974781645855793/108500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 302948030682267769731291145023896948663506520648403070232382409565634224334328748768600819385480182355861710022223922329436687668002606553567505731779282236805063328075921743388178250996077851023109204745891635392449574059828767000137616555335939 (-104791734036672089461681/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 502710985708688818956836233229392339781542177342853363023334250132601762753929441992358539433075898989699874272553746438284140690299004015672194937904190359113778791349550433186734001990234639401719371993981268105582760100815447826277640648061186 (-29775258899761700065223/7750000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1210713100394046214610202147674203567988247369292593534435163942384406182193430774251497824633124317215208433286581984235447485110539051525619630182952389543779984780930761946272084698313991269158086063348365788654394370803758772481425013763670272 (-104706898630181730577889/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 701493977035858602422365085268306436240150472013814110687948989090848346902143716697684291335759979197341821975836457242781547607642701787086848866272818607996059405200328476040260322917209159013670430017281119376577585607202683010348211111833856 (-209231249149220860533731/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 815587584975208426785281582070336694917704550515323277149225069691522240525269918616529086802637452757198632811081577073487858316738705071230374558571825634189931267890959113045578966598507900892620324742827253852936023243567842955415079428403330 (-104426450416727006637931/27125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1149335251745162366601620318592127592019123757779319199383538949165680456833645488510954215114997184546187736182198745070938353736209468327088832520001579124311518937884828561279358806953790493124382995764450300912510664966043477529292063179542657 (-206507796050547045371161/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 509331256116351602197204750122276781598334168899680191462207412153020310178683333689863909318005010427820192803093627356396226512296687388929089358786931355447039918754636458413625556814748187165165629504904756512013463662959593589581289064820995 (-8364042153614217114297/2170000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 948918466647279112287045309061430808235172058600948712853682239085492775774009011499814372701330059488139689171854211415165739070505240909395068501392028801153349984376177973058002651667614105991974572070898894840412940407179881842090219739042048 (-13511914175414144318359/3500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 830767528207110861272960398447148291251948859394048136214593316403825075257336762018208957770397336477388152796165694038657909343281873507811819281717791601008003924189013158800112712198665920100297962120337165863909662106227736234462120273047682 (-3743325314913205704327/968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1255059876444894390545680327672431284141935139593046741679804400748273920126784995463316654196005450004490116169964441560476972659223742972647198899873785691102741599260461399116443702954909305661625053332062672309418504221769790432953633948975380 (-13104618322743161033381/3390625000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2875763970168568488290236281718400050379774936029273996315219942311391503572730953770044400870330289526000768143437183462795032724280224666872788564590907473171644503646573708599799526427710448603269419443339591528343190795313032365751409626661140 (-7488369186311384039621/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2632356490408193194020919112442577518852307066461843816307153917590087207762468898138109553822724155234594233868549273644712489577977146198382726117807778189601520586255792360893961096196291651528466343900138144268467709825850683108269851658240276 (-20700049747019560747693/5425000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 186061644713590296647633069231217860968983001083406023325977422173891029526498150779688909375732330915267750453627458983563580461050404762523388824418636610600535724289238494861512316228605060182610277683619981886793051971871017334851563868807432 (-14985582792300749141147/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 526210423010589132930092836185276608875985606441656564462351734418901341745159613781483512120716608045041838080787080553128659384726850642683141501949506240655176764328490214084722792268113135369203713704022435799523612097183450535329742161551624 (-207936655478999699978969/54250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 494047880519945750787018197197361737372403679965756598485325753078952853882129506211416441340975975582047474368938539860307178167052609792034158346707044966183887113458470385899419486877044416567913563983129190824208033948308341504352837758660890 (-209513824863326359000453/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 9944302872260637856928635398552988999933751056113981735354293667393477464075909123198938822219596398880751265465386585182406000633609109546435523493113052280849320365477715531468763418 (-208984954252755864316121/54250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2333199330837323697684337708714796972017159696990143407123929381057444867686588489176024185013153348508596910178387343681111975479722286884416675762058647676945703270783661790848291099626470791873062217008716198351333883493086384955776848229646606 (-104864683367597246628099/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1637679582888728776406435061920858949948771892366512585075138803203456341358399128730465239311251535580859954754230452780695402823166578224124197490950905887179893984162757031825144569802990820273622280841367410293117902123995004142352384033968259 (-29946272975961650963739/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 307960710532184704235677610587997211850936349454120768528820916526284530237017222139591249621262217413475800785232890870677599865497766145251918183605526443519682356745011642937355809285196835921258523385331317271886688131790346909433655467503898 (-8362432328646371527087/2170000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2431286682693722023732888590401106839158001845481088961870001548582978020844404887184034227607727080766274095310996902670993484900778078632913428317740314829045930183201964942239262298078414499564387560137477972802741014665474883824928115309453441 (-20856725679785946151539/5425000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1664393602226698638476693327336608725748665764718381522240102294824584747807957486543057924330912453599195708282899339729049240799720404786573318769304906443401653745942610329338526540191768954967162092896340166018351789654560951031039296427102468 (-207010675875930068591051/54250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2281064392069666140665683255175471802868480486036626723749521738300289237480812731605866472734498725685479144563205708219651621185484262896126300889768639944642327436764058440119510620193639261971137603475300948681291703289382506852909232161112343 (-104826487796649012670459/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1649756893795625665400557133829128552241191573171336011992527020130666976221352999553325962784720630727878581813848427808402424439811154160966343172074302484291560324452666757984851645914960177358192325315290874433648064872401894774552024764989719 (-104796796290031084212487/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 292782017552988794988585418367504589086786131221158819169808482235545718089246955739853690630311867941977952447358264305039980187492224937710052257489158133081051181526422419084729261522627914464291854508379847359624194018923555772558425773768834 (-209064133187665524642929/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362008330912993003329152155183644950276412898290567197213490612735926792613844983830372596062217875451837216509185526471773795891453072163801267079608682559479347625897318965880421207564351945886545907777162256189894916663532003974862556605452573 (-208534916623121805125749/54250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1321775887398200856855801426701127361922914762067272185214980755574065212049439881549172307475383407085665143779645172189500817272881281799744793290928537958813788604570977440982445602528217553381862038240105793861058618090930104789842180346036503 (-208650851743198931466201/54250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 992765870929739854283266763151499124369221449724415253839530861845235338622407763093449052435654404513639131030533629398746721094599766287064699218771513517229581544136095341887726254467151723862845492358853213819903245392346950996772233817702679 (-208489804127058813746197/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 885849599119443999628588412980093518319771469464299355799308916782337489379472675679157425913538324183087275936122826911695037929802998912181650832563663318700130920015487466046606678531778048191426369077519069900996586299713511114080283682750743 (-104901957960976141760693/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1658489778713531043391616430107713433844786731756698840330619641433980249563792771405175326874055843979878086941280088592529480962198847028616792344152836914206588377168965307335037016715128849907433203780134744732083403535752528825569536303776023 (-102388245879375312971787/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 547332687120235948056833184764161720512012666391278229057768026799009483822995331038688547278308067770602848606780986643226795591405197047752858069488385578358114390513922186936390010819748240147452562367080425691830295233818672869068370233082135 (-1631431827558177165613/423828125000000000000:ℚ) true))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤252) (j : Fin n) :
    Fin 252 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough252 : ∀ j : Fin 28,((model_packet1.core.support (supportIndex_packet1 224 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  have packed : ∀ j : Fin 28,((model_packet1.core.support (supportIndex_packet1 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet1 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet1 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet1 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet1 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224_packet1 offset
    rwa [atIndex] at valid
  by_cases h252 : j.val<252
  · let offset : Fin 28 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex_packet1 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough252 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1839884177262564599189824234104866750194830724600433780149001656585034754818265782934762834348516852583788198149727439193899977749866310370545126823952734407180181664924792201850065915977264667943746958792275176897412328286043982004347471317516544 (-52100671380557134572697/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1915589635407854636840757141680027625770729577528488079142181167179533568109433592279434609962299065437136731513295757090083425721466813138270948569080592982737136367790188608802502983238851224398349105136625267596649961594403919741616929598947585 (-414310153214085394638587/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 3013900951211029356768316496716954115283754146282839652338857949231739992466498981633175081499083781782641800540526351504617574665952027150078240713431469094337732623856858550416044291 (-83208727623216644399113/21700000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 385264799090825912440973061273126985778977392373433911484898576229047232595826165999711249118271008609250888173374225105340714014895203192735804582762587998957214358114995907360069150579543229626457926730511768409750657387721126067142147734585600 (-207985784936150073789043/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 496261140373034341267543748069763052810168097091830678736724239937387404342565230366078614353235743558390321947637090528981763511853711331201368077841591810154421745840178084896511191983883613054914424326118773152555182515785468375025613218857217 (-51648467605270246214053/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2888120533378183888796073915797897699182231988418868867310479456643426210336319098529041236305173362865850785446828038826703003555578018826637418657584333691426453042266888838814798083 (-41650797434395718996193/10850000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 12 6201736275160029332768073934940272429062854446462080279104525906410735955500123782623710232453847459291561081485773069313406530050965184971649655093475547405464643893148516861625057536 (-208643021294356809721143/54250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 894927970535153109147590796417948930324514411564774954779588493940839262851031213674591425671553495738187272307772499662963478829389950528028672956582732399905096514878811280523733732444612958348208216918015928375906997003213321864657443521642752 (-208808723015427444463921/54250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 734917008676698501898290646207639175475973152707421685298863639816865667279821003991147629869147410381662972234415718255171341835591778896607256475389612420638216345878869987362079439054472879968625292490594173549883433801901108483646614675763330 (-41856368543213160692669/10850000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 291435755857763467629705452788086621328188471048748386730308697498902905987719363129698189436898178890115799415189053544016070684720424438544331921161896160827656872234042682130476865262923235597367263015866462573229351162853227952925980105355529 (-209547228832787122640281/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 493439398156014542098960232019251565515997963630137942740421470968522258912007502765682528428602495088701249384935458038149268139164121321494581320025469685558193347006137657688469811263206356148849360021352690280329909963520443336064550155001986 (-14900963469595316656927/3875000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1039983748132570619173862882171741650336356352563227718330665809038764489717631992945792208340684190794329662993477487162042127132551484249969987649253681161125139935687174742225190907616200969063639567840735788711055598362439533466644482354032907 (-418942213524714362481583/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1067768739148027582753920279455191882638592829785094598765989154025019308746001184426914241328921674266510766147049251740858780280712584705602699583519289735303961149194513179212542406103873162357887104192768588316046481735194928069167365858156813 (-836812985668480113897/217000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 432445898026550109756669211613400806457184355808122850405133142989527695519563591060835871109279804385342575220945252958751421064593464385638959516459589479859401798638667205689989176468825526842100995961147228928127152529129185885704422166499598 (-418047094378875532821059/108500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 826877575287329501707750268803335018183605215929079216235443755051110830222991601304892260909711405549059131552200452404447610717443726542655713171267595985997809005743298330424212347545742851414334440398991285008072393049840569766871914437783682 (-209038508055706952581591/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 525684561512989935845478301191438078406058694809850683908975806075443451977838582081188118515780492295037354736583334428219952836678793387700016922876956868080800988624510706064151917108297935191661769515715055856144240490161104006677248648134929 (-52154311024620592316999/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 979330264645320355710390853057306378396813539936387809175915916913210734899693477126379729041143477831011753915432363225341895388789382393888894963515497968411103653114415442365988332960571787961719834253212660164916361909259247023789484850360595 (-52246074846393183102037/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 676552685800574094549955757175488740922087741296477215722887644165174373003425621831639455188455099063674456532041899283325388787184124998825581222091172220843503335707740387686563054154625170063361877287222649388619918568465200068634575518077188 (-52388662194667425840427/13562500000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 1341584370336051335020225940047015461040359956863797398883543160001187285340370186916995751564200258228416623264308518580480953349547659757708510010430680481636533767914195476355186325623571317368309835022031545239843241795864708138512945303462018 (-104595300933410508074729/27125000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 false packedTree6_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2811457795259463340690933880279168715642581975327369161000295562329422866033680791269355321481232796102285860895969226740943653261129342924115512551198585128317688746101014726225228906679333137841875456754113806635039243912816746913481365182038277 (-59860457790114461489979/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394804126399308003600951252996211285931766180422445904859791654359881090591712771935364296106187717432543504953771437269877872840255423824420627323499260500946975503068848223564569035062802529083071561820903076244574552130399067640712450236113026 (-1480477869511310232699/387500000000000000000:ℚ) true))

private theorem packedTree17OK_packet1 : packedTree17_packet1.checkList model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 true packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.checkList model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 795659728950851256499920683644553087733209495271734701487153728988827497286985212956583737879574024024539099379324351410842580940506222894481570071941538702825792517010635689071904458305263500488528809157551149094977381396300040440041810498846977 (-419404037974781645855793/108500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 302948030682267769731291145023896948663506520648403070232382409565634224334328748768600819385480182355861710022223922329436687668002606553567505731779282236805063328075921743388178250996077851023109204745891635392449574059828767000137616555335939 (-104791734036672089461681/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 502710985708688818956836233229392339781542177342853363023334250132601762753929441992358539433075898989699874272553746438284140690299004015672194937904190359113778791349550433186734001990234639401719371993981268105582760100815447826277640648061186 (-29775258899761700065223/7750000000000000000000:ℚ) true)))

private theorem packedTree19OK_packet1 : packedTree19_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1210713100394046214610202147674203567988247369292593534435163942384406182193430774251497824633124317215208433286581984235447485110539051525619630182952389543779984780930761946272084698313991269158086063348365788654394370803758772481425013763670272 (-104706898630181730577889/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 701493977035858602422365085268306436240150472013814110687948989090848346902143716697684291335759979197341821975836457242781547607642701787086848866272818607996059405200328476040260322917209159013670430017281119376577585607202683010348211111833856 (-209231249149220860533731/54250000000000000000000:ℚ) true))

private theorem packedTree20OK_packet1 : packedTree20_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 815587584975208426785281582070336694917704550515323277149225069691522240525269918616529086802637452757198632811081577073487858316738705071230374558571825634189931267890959113045578966598507900892620324742827253852936023243567842955415079428403330 (-104426450416727006637931/27125000000000000000000:ℚ) true)

private theorem packedTree22OK_packet1 : packedTree22_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 true packedTree21_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1149335251745162366601620318592127592019123757779319199383538949165680456833645488510954215114997184546187736182198745070938353736209468327088832520001579124311518937884828561279358806953790493124382995764450300912510664966043477529292063179542657 (-206507796050547045371161/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 509331256116351602197204750122276781598334168899680191462207412153020310178683333689863909318005010427820192803093627356396226512296687388929089358786931355447039918754636458413625556814748187165165629504904756512013463662959593589581289064820995 (-8364042153614217114297/2170000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 948918466647279112287045309061430808235172058600948712853682239085492775774009011499814372701330059488139689171854211415165739070505240909395068501392028801153349984376177973058002651667614105991974572070898894840412940407179881842090219739042048 (-13511914175414144318359/3500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 830767528207110861272960398447148291251948859394048136214593316403825075257336762018208957770397336477388152796165694038657909343281873507811819281717791601008003924189013158800112712198665920100297962120337165863909662106227736234462120273047682 (-3743325314913205704327/968750000000000000000:ℚ) true))

private theorem packedTree24OK_packet1 : packedTree24_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false packedTree23_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 1255059876444894390545680327672431284141935139593046741679804400748273920126784995463316654196005450004490116169964441560476972659223742972647198899873785691102741599260461399116443702954909305661625053332062672309418504221769790432953633948975380 (-13104618322743161033381/3390625000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 true packedTree25_packet1 packedTree26_packet1

private theorem packedTree27OK_packet1 : packedTree27_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree26OK_packet1⟩

private def packedTree28_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2875763970168568488290236281718400050379774936029273996315219942311391503572730953770044400870330289526000768143437183462795032724280224666872788564590907473171644503646573708599799526427710448603269419443339591528343190795313032365751409626661140 (-7488369186311384039621/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2632356490408193194020919112442577518852307066461843816307153917590087207762468898138109553822724155234594233868549273644712489577977146198382726117807778189601520586255792360893961096196291651528466343900138144268467709825850683108269851658240276 (-20700049747019560747693/5425000000000000000000:ℚ) true))

private theorem packedTree28OK_packet1 : packedTree28_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true packedTree27_packet1 packedTree28_packet1

private theorem packedTree29OK_packet1 : packedTree29_packet1.checkList model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree28OK_packet1⟩

private def packedTree30_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 186061644713590296647633069231217860968983001083406023325977422173891029526498150779688909375732330915267750453627458983563580461050404762523388824418636610600535724289238494861512316228605060182610277683619981886793051971871017334851563868807432 (-14985582792300749141147/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 526210423010589132930092836185276608875985606441656564462351734418901341745159613781483512120716608045041838080787080553128659384726850642683141501949506240655176764328490214084722792268113135369203713704022435799523612097183450535329742161551624 (-207936655478999699978969/54250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 494047880519945750787018197197361737372403679965756598485325753078952853882129506211416441340975975582047474368938539860307178167052609792034158346707044966183887113458470385899419486877044416567913563983129190824208033948308341504352837758660890 (-209513824863326359000453/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 9944302872260637856928635398552988999933751056113981735354293667393477464075909123198938822219596398880751265465386585182406000633609109546435523493113052280849320365477715531468763418 (-208984954252755864316121/54250000000000000000000:ℚ) true)))

private theorem packedTree30OK_packet1 : packedTree30_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2333199330837323697684337708714796972017159696990143407123929381057444867686588489176024185013153348508596910178387343681111975479722286884416675762058647676945703270783661790848291099626470791873062217008716198351333883493086384955776848229646606 (-104864683367597246628099/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1637679582888728776406435061920858949948771892366512585075138803203456341358399128730465239311251535580859954754230452780695402823166578224124197490950905887179893984162757031825144569802990820273622280841367410293117902123995004142352384033968259 (-29946272975961650963739/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 307960710532184704235677610587997211850936349454120768528820916526284530237017222139591249621262217413475800785232890870677599865497766145251918183605526443519682356745011642937355809285196835921258523385331317271886688131790346909433655467503898 (-8362432328646371527087/2170000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2431286682693722023732888590401106839158001845481088961870001548582978020844404887184034227607727080766274095310996902670993484900778078632913428317740314829045930183201964942239262298078414499564387560137477972802741014665474883824928115309453441 (-20856725679785946151539/5425000000000000000000:ℚ) true))))

private theorem packedTree31OK_packet1 : packedTree31_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 1664393602226698638476693327336608725748665764718381522240102294824584747807957486543057924330912453599195708282899339729049240799720404786573318769304906443401653745942610329338526540191768954967162092896340166018351789654560951031039296427102468 (-207010675875930068591051/54250000000000000000000:ℚ) true)

private theorem packedTree32OK_packet1 : packedTree32_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 true packedTree31_packet1 packedTree32_packet1

private theorem packedTree33OK_packet1 : packedTree33_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet1,packedTree32OK_packet1⟩

private def packedTree34_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true packedTree30_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2281064392069666140665683255175471802868480486036626723749521738300289237480812731605866472734498725685479144563205708219651621185484262896126300889768639944642327436764058440119510620193639261971137603475300948681291703289382506852909232161112343 (-104826487796649012670459/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1649756893795625665400557133829128552241191573171336011992527020130666976221352999553325962784720630727878581813848427808402424439811154160966343172074302484291560324452666757984851645914960177358192325315290874433648064872401894774552024764989719 (-104796796290031084212487/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 292782017552988794988585418367504589086786131221158819169808482235545718089246955739853690630311867941977952447358264305039980187492224937710052257489158133081051181526422419084729261522627914464291854508379847359624194018923555772558425773768834 (-209064133187665524642929/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362008330912993003329152155183644950276412898290567197213490612735926792613844983830372596062217875451837216509185526471773795891453072163801267079608682559479347625897318965880421207564351945886545907777162256189894916663532003974862556605452573 (-208534916623121805125749/54250000000000000000000:ℚ) true))))

private theorem packedTree35OK_packet1 : packedTree35_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 252 33 4 :=
  .leaf (decodeClippedLeaf 16 1321775887398200856855801426701127361922914762067272185214980755574065212049439881549172307475383407085665143779645172189500817272881281799744793290928537958813788604570977440982445602528217553381862038240105793861058618090930104789842180346036503 (-208650851743198931466201/54250000000000000000000:ℚ) true)

private theorem packedTree36OK_packet1 : packedTree36_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37_packet1 : ClippedChartTree 252 33 4 :=
  .split 2 true packedTree35_packet1 packedTree36_packet1

private theorem packedTree37OK_packet1 : packedTree37_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet1,packedTree36OK_packet1⟩

private def packedTree38_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 992765870929739854283266763151499124369221449724415253839530861845235338622407763093449052435654404513639131030533629398746721094599766287064699218771513517229581544136095341887726254467151723862845492358853213819903245392346950996772233817702679 (-208489804127058813746197/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 885849599119443999628588412980093518319771469464299355799308916782337489379472675679157425913538324183087275936122826911695037929802998912181650832563663318700130920015487466046606678531778048191426369077519069900996586299713511114080283682750743 (-104901957960976141760693/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1658489778713531043391616430107713433844786731756698840330619641433980249563792771405175326874055843979878086941280088592529480962198847028616792344152836914206588377168965307335037016715128849907433203780134744732083403535752528825569536303776023 (-102388245879375312971787/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 547332687120235948056833184764161720512012666391278229057768026799009483822995331038688547278308067770602848606780986643226795591405197047752858069488385578358114390513922186936390010819748240147452562367080425691830295233818672869068370233082135 (-1631431827558177165613/423828125000000000000:ℚ) true))

private theorem packedTree38OK_packet1 : packedTree38_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree39_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 true packedTree37_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 true packedTree34_packet1 packedTree39_packet1

private theorem packedTree40OK_packet1 : packedTree40_packet1.checkList model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree39OK_packet1⟩

private def packedTree41_packet1 : ClippedChartTree 252 33 4 :=
  .split 0 false packedTree29_packet1 packedTree40_packet1

private theorem packedTree41OK_packet1 : packedTree41_packet1.checkList model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree40OK_packet1⟩

private def packedTree42_packet1 : ClippedChartTree 252 33 4 :=
  .split 1 false packedTree18_packet1 packedTree41_packet1

private theorem packedTree42OK_packet1 : packedTree42_packet1.checkList model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree41OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree42_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree42OK_packet1

private theorem numeric310Collision19S1Grouped4Support16Fast (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (63/20:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision19S1Grouped4Support16Fast (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision19S1Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_19Fast (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 19).1 (representativePattern 19).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 19 = (![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  by_cases here : p≤(63/20 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Collision19S0Grouped4Support16Fast p K below here X ?_ failure cut
    change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]]
    apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart
  have beyond : ¬p≤(63/20 : ℝ) := here
  have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (63/20 : ℝ)≤p := above.le
  apply physical310Collision19S1Grouped4Support16Fast p K below here X ?_ failure cut
  change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]]
  apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 19).1 (representativePattern 19).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_19Fast

#print axioms solution
