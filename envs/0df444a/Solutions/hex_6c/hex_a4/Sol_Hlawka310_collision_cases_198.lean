-- Prove2me | solution 1 for Hlawka310.collision_cases_198
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:03:11.774343+00:00
-- url     : https://prove2.me/submissions/4f90a3ee-57c9-402c-a298-6f8eba446b88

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[805846344392001232826728470360776461316982803690490418180842777416225820370807417208354140012297116752009552312358780694498264480023925059517504087525798094123571413073160162849607678613831264382039532144803184699011057436678730386612103274520709734966941758783141607592745365378964236043017118111414910834443891912117887753429060711156597370751979676172603017191161460642940135780759120320183167022197707395650148,
  698778284292628526288073110586602905511898009580024579599232050793806751578474385132163834142514173023424030543574246405074371017676208638413591259369182817260991393523843128539861213303762804027637571796357916956321921294898877170051863393449417521687327506608372206060877036648873900952166393033768358853937840938941674066605027433248051903330513318192132206934077071703150342672469615853170527486688599405165112,
  648219323239326187283074401888506720522582511552997629998776389765082761916719024848743298306149747462584531400365986176119464914974927289148075433020584852886849021040810363445008902181468059839069597840111938291956124667183999344282477100220647315467804201615387621800942390744841414719674337831696177822466673402497437633537782926316684688606116558213415757344500952604195570450700946271745652240042431759986876,
  554149357582278825183753921993408613054342774876022288169869720987775982949812467114482094288252697877070823040580493382185806316748458048990449152775934109202602928782790075792092391368752834944926654971484948587523251328803322345232329025469153377311367767866017275050077127635553339603869240676810728003665639200282487240517252866220717941985963742546885845336864816852203255114999425953472276987987764703971892,
  700354797507730888620619038840166950461436132418219153980920620003446198938660355985688722850039033190349404764622173325082799804735454733283670840984351219098767714965900414130302477971467228718455961098061920854959432378647090350223630257824798308142785733995668278062167736328093389386950845035072174585850360409649487866731742030996765581260480562359085313394613698033906891086688622681603628031473753776986965,
  519804339106268393570207808453610268796715598278418075064432952218577289249316856563564607805626248591730173459766803576573924435133073983630805279201881588068369307923035075275881422660213863820522585929161991304037688598870752690108830003618511908106068173460953887981069364694851604605646055711100117535951774930192305556213019567536882646326281970741544305906160970329891850114066176364303766234930237402659255,
  709653757964776270946240030543928022496587477986417923614323561161050441583752271512733976203714774073736271905521802460121006588418592939264095564586894441870395322321703599227024283934027080090412744803964470675033971767632489883494621832285165792900787241227172331710631121336101113874819222297436866872836995257524867518742578924762363218638905439566119325033928216469843456504812901943388987500811364311884810,
  616998049962990278811292949171823896138309640348822264538549009572009459515792297841419559824978583959546380430119279341938921393368961326754264306250961663260527650647053460314657070558434257641568626169696840037785154485011726472896402527393744297893433137686858568271294852727573202975328203192435851503418531348181784241175854525030538545203588278433852152627058540930335315772938687360147173593005899978375513,
  617958657363027832459539636005519938228647288322257136540977134860959486174223414125168125379237337632330368566897696414054555381808718273164824719724706201774798252589577568140644440328489337956354788579997675750473724826966924578490666352257930096993446855799745424450734398392986725131514948804045173048356281079451733953691093259445288036773125857965710371770392328677934844349325148054302512105794029268868354,
  727561345902690856425081417800639556152028469595554823195536453160597949732985218783607104514742851876473975046959639709386271340547908691908938501669536175360499579723388659137552404539459055178492544124573906079896107634973619028429863965346928909810082326785973704160340916005769966723106658725752026552088824435294822561582650216254816471184860869294100078634581219397344810322531212109010057446934963687258927,
  717769785804262549335979781150578635266395723501291485217147315444529800632250262296196256118153163791315059953409103566634336701124646601220959284923624695112700043861471688848804444328142423310067446945959513456031141102570808678365388442059480872365694728790465838741627397670724997060045082861388828661261855716508560233560777773067012859260450722189889151849860119107974233207539788181630101022335107603516421,
  508413300405643930598855306123417841592129907814283442304860323946769802197522184006928165356368160981530360633424982672300907770290219827876248776912812392375431497086051957004011762326515592760627332680683984469844310983277948104457027224142585709952491980875529537351365782702214714935408407599450672929484275201165300902767069081187565996881899445233049958646711775405642782931183465306912421364303658788441841,
  371596713358585304937403995794795493913434564743155988226771404641009486573232417985715067790795318418940439063111570742782191356614476054382107291223972448478658474953551585950459635507105278859186100177071979407801527563070358017536548789956333508510769586698614071920634629325894857524400872602489589762973617001876075831684190687437372969883113315300572702101861628915268510469339130075759641239538875303311774,
  746586047827567319606341958556533199878612769248220934222113804292249911716613691225589805460041467639300229096114710732755563898076323688938140310117271732225845812101783476739148374054671837711503671844136492606590230806361934961404607284178078292672915864398735460892371817733496601359763982479738514123179180426554413326459447969178896139015262897283661067356441005490567958503692641761804803173383765295193959,
  763599141834515398438856187731706737827532914611362414484870292048474234467937756601051059806222125952892132964885583757478623395343635028256489839171642214892211927281893265604696268245669538423171269125769360347547207534341385944483867597386374950472683537800582359101208653907789797302880969500507100847904745230012487415884730840584985591574815362466257722524197405324191764096005849613993603784856197460441685,
  822407288292085955611387896215843701126046648243537938742209485739921276718575660888886783634514824575789049115611940989003840700738367282608921685908628366535408595499729256207620891089216315105784125028905360986839385267966727841088525313299922066048758432151541638132223710488227009533604128540573503797063959603568959500647842785711498932270231550763307154930991895038654917535939393267705606033818521714850468,
  941236441657476543243475581948400831315667563345608817114680101311882608643822098158293962387878162084500158391577915545427971458119468658971402351265285159752316099981475516399941067613957484551102176989778454990161699658351880543206540941640777772728768421312899092640379054464928330363529152418566316539519015321994717808551549262945553735491011511931395777568889028962154607929753443169977560071539837352308150,
  967727825582286487271590895934964009234403421602328172755721804682088030199400150772397880359404715013755881758623267499633988382781137175596429922480052537519898307842253362522104508008814344454594199414005993911742650791553846826788987823492698765533719341341018305547043017156235758539760134620067835679288883697555111167098410255220715914065993940468126728533781789935927418708100001080049975547272540265248751,
  637866260498538869564954639415953407234429306718898290623567272582201557830141660117710275127260564837930753291915861077987834321104205130065757041185991552586955040033690897080461598826240027902914435669082280411569547724115950093805803206174942286720189763001265512023507329610345110835638621468224999908422749896486011973001138241798497974251456563285036545284898272868704118704124939263537449485496830867691208,
  609040487748629093669908631340147799204266910770892752953230470024688537140760715650495923673317668167069526625547715925715124535001716865031801945020817792996296494253891418028930898978227003951538418589604057977017193464018368423434022823825656084769021736127051696111770215757144649310639899958993702476917187043874142700021354259557137708799708149830703862197964145886326748703057265401712250237395985519238084,
  879970590924454507858608105975441533115941767482547936703934625585051740407165790656022860986752148215806338867949009931160189387001269635231761369832662577766684266612951218442328317059930309007666725709311687047688906414203176041509589256796755091820450033708406004271204691488177624329294179740614862845837090453617700645272837491701715857859929452925055018144194783888410095061265498075052540866920452201194194,
  893722220068186708785635733134240099298710617976001822669336359220935799694209835899139631716949382643692292091254718360851757081834778048257581244101723984536349545769677108464691197929866127373701389087246829937392893633124778335746438733902488019279809484554959600099545700464617395759807157589530240493329312742377097059530779197417673835424791338432431045183029016602370277817735013605845485019737112770467167,
  770542351607939765918175937535453537911910987164644101800309385465856961461349013000017215475864616431608130617507694448280199471095559067622312706342999120447536525602105915673308668059988505125852783755146022591047013076127698591699944342639549933627452111852074516646011086910335052827606092112364690009689735941277306336037274193313504650943456321598839503034114838865105631267198690076039091565042305980263364,
  782673006360290750205230029930636641944475798254353674727040543793199996543350070976064495368266263318062816012843751567500495776567035600419227133380102783321843848633173516065784134056175094369924111915048750170762717621356899755296105027749055928754033893783980347401732114978637192287876908753509476367295785316729923006634049440197735167477601639738482865653251381834088995527543901121311841726358849025757716,
  825330401813107935004034200037116238508004839478431963327782843278820577179484043502862760845679329709373145487984021339154369611353009222660832420293252826455654214449472437159092196528162931630441721579305352608843360737492446279872350014888087355325725053638081084501359798047886025701728569580049643372250094200428922348420253371450905159392651824623784715870548485730112299429732041235958495516448773550893617,
  866906931095159004032634624637730733248475286589944247998871602045706575676354681394272943003943183897310506143504398948812364567795305323760101205695014391185777056325240137554059067968591901785430781493271273493001883609997117908526325606393008172036997592535878178998791668559821612077680549356500487650053842850707235312544570913629922688401896532950748108617572231237000345582484291706006439756645769722013920,
  679282241450660026255577764308544424471419604037810047642694549724200481198671333859802495951743454442886251423994845377965835469991180959101498977959420741744393455652767682256445159073024429329406962260669366465308161230961314455756328343257687488121342844533764782887632445341022866757034453706042865433070551013987785628639092958944621483842189368166725718330772946437384556390961205937101833360128425082626265,
  552448758972443577854382450873581335250477138671544070124131528664721623889757276590066000710056558254486288699968210684897475860808655235784441378075714657447764909787011030921756455595485065287571317315791700695534825706711076980005807399565119773283408314780337766406029881285860352566340164294272088806788881675061811996807090442638278404232633120727656554517745742803081847771070021501609875268157897976617661,
  860469814164009112147904732161205144309822285533505177698358313883694434085232460921138362419752641756188833834330953420005540681121044187711765057645892078411467566254810982169732886844831106682193600639562565563841961802321146999148969389975011623372075630052630468268328653098578658630352055857110678049904343018865107149925359797386497659471031981858647318583117707788074212262601843751250415015945927425803204,
  836739465910052396070194790434499757008726341012568785117182454876580484141939435122304483616729215710542071816202867907213900067417274023697524051882201855093581549348879648956122907542388219808762834385071645031172093229616374871512189488948718148656941652359707620271868304420016490478652999888412786319444044468933494822602114213160439394378909051544958157995877697633159387609652655208756836521330485915380701,
  730861516727943808088786516536542477954113295162408343078675603796277380480205646281904570505195737124719549212829699226468560912244136138348930486584969801799018884240056162849898955182443823707929127438712845616707914256908147347318781529009825726078927629290590283176880062055985967879232407400000657148799625303796903397531666424310097246544126754984231039124279871253174287591520768214109609014666274974420260,
  840141824240674993841881260392968680381328127944108108455420354787135452034792877055835937875104856599902257450820919272860588239709461087442235601049766730483085001718834114622533915279782833445271570817276408054360577172545098564612663838341730992775840488290084850647237864158898679073790251101121689313860915919783249967207313485719887112938550701709228666504580594882083758096890465000916558167445539838408194,
  638029929899637868311957438208460534934239379747527611376012838933716227682144326416822496875535771613689012025885218289914761984597257177076463317808916853089549352684351819019509540131730252654784869846819596109322119391734705971675147420966664679708030902058327430028390280258886707577521096084758005705781743353617676474244048224279337963645942000727121312504189233602241244772660735441017033558385283746225948,
  82038964258453016277581109400990631207760325834373247477263939092499856282759688662639635851441882829242360875520865705059028644885777810879326181259462760]

private def model : ClippedChartReplay 64 534 51 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(3/8:ℚ)⟩,⟨(8666130053873/10000000000000:ℚ),(197339628089/625000000000:ℚ),(5385411981/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/8:ℚ),(1/2:ℚ)⟩,⟨(2083880286257/2500000000000:ℚ),(197339628089/625000000000:ℚ),(196369561311/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/8:ℚ),(1/2:ℚ)⟩,⟨(1062239548591/1250000000000:ℚ),(381146319203/1250000000000:ℚ),(169303687361/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(2019062377459/2500000000000:ℚ),(381146319203/1250000000000:ℚ),(68680101771/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(1445076218451/2000000000000:ℚ),(423711067179/1250000000000:ℚ),(393816393029/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(3269976891143/5000000000000:ℚ),(79649450891/156250000000:ℚ),(68680101771/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(696432950363/1000000000000:ℚ),(4770875973/9765625000:ℚ),(55418360479/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(6742899274587/10000000000000:ℚ),(115031263503/250000000000:ℚ),(322784778971/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(1220722949613/2000000000000:ℚ),(4770875973/9765625000:ℚ),(393816393029/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(12130545853503/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(666193749561/1000000000000:ℚ),(577166326259/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(742850912067/1250000000000:ℚ),(697224887997/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(822149302917/1250000000000:ℚ),(633786175317/1250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(2390379933/50000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1164657045079/5000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(1164657045079/5000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩],![⟨(1164657045079/5000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(1164657045079/5000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 534 51 4 :=
  .split 1 false
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2888559134504255574512408577232622731646805576458007586258931398917074088340582358626753035180526327948973676180039621195273454291700706360436285388975297657195244638128453350643037929049070846683141044342606994243245622442344012931670128243671296 (-926989746650719846077/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 444318948897577431519964471935934938746868046499179172060834812803107685637012792654598993786552334118378870495376596211628311047601874271151482090770246388352270216032846893626978331655152944202860549352499944880086806077498986354443791387664642 (-93751801939306136511/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2951614561815498619129955117628786316134487455182571462799050822824686415728586818433002162921094708520939511663728986578184018817769951544652795143429679804195826862992112902054095072834387491012452413651715922637335596231994343356842375907713153 (-29144343259300641/7812500000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2975868682907157794804388152987589428694896203216457380351245847037864522321814082046995337331817099761134876324668409239242105744167528676894311820042779326700347477437733102599577419097879508878022277908733871804631309288329360310862212098457731 (-467401334540375073/125000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1022525219343682821784882836511166412760095121337102232441658229585748791229585453274424527883595421132671282266368905740384171587830781125096681041813892376196487422960923865127050994575276695019582923457211618573026280046225960495944828073644294 (-935393655214886436483/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 103060988074759638336743171837724265697031472282179188505548802152772922783155420975352507642511824445056413415727267247973311113967547484034509525692944326441078078339544077653324846687330991225981049284671048648117589052850190539153667148595329 (-934687171098554121003/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 978989206125851667995229886100018069860954141362057236709988549130069987867657595390237386844513477490859090394861193891792491466018926188989528097371814246815120062859653195089626732524716363285763100684574189470250246967839793224525756148895873 (-14064635559685020399/4000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1768541423841574620109202102583109894003172187025666340222201417374078716829786309711258483329320302859984006410276929766546762425252772806071650873685411665708161668580394004971596537268186506973998209796976343405309810779362111101909235643875591 (-177725031325497637779/50000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1401567952795179655340138858391815748838671566307545869802254631576006833589580287099833411728443044805936178517545886602975131638734444181924571591892002490815844337415175561588988656615829943839506479924058980834009117909379866063515313487822978 (-11764278676145038683/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 355989715225071074692741856816643722177918191392117146841986105148000762872297368178000311201681837785364152818303004312262755434081448015377156450311304913674830596391847656273579470915604404818349719438379271827796610220047762850566329016045698 (-1777602685124849333037/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 464869847520508233184268450808795116531521157763100698684101831335806477829589241671717333701277873963517053948029828799975219711859852343629911116290774669476054867033217794961720570301357706423700094673715160109544369877224067578366831673741442 (-43873155075126850977/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1688082114203475662936026603010430802221956911661669058850681785500327652178291103494023159551459192779554043369506388403150596003399736552807740422357376397135261482093564442292514469094316066695997484133333839922509489755862438501941254232637700 (-188304894512922702189/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1482729930501074814770865132986797794510302656004823590829510867082310696104760924698034359777113189500937958305294278798406556387543158401204312032254728152393351210371873773115247085708106956233276367125063914921706034567056308595238818420945027 (-1863509392895305219479/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2727235433351258223650952206646014456934003706102351980749883493815872682135300312252953417203858771563507516548550707111325389215200366366862629810966736077719962195358314109032986509754607664358277443360080952363761655446842883348118271339417731 (-1878539126603564608413/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3149511358396380856478807359539876970976612451045292788736421517298092772390368931464170582336595287972209262598137127378945875832789161995280543910745634416361359265986920593764544942548054482575240094597302398534065472691441169854094763995922563 (-1813751945543687218197/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2179674549783795692217529902682223896908177971070019625993924973144273627148630071307726498236920929186180201562096189884783723712151655591114288463988906653913623622559405486779362350392148788696150795286788983277801178147543953224023210824155407 (-1852592758522282581231/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2293799335900005422060752357463261309243166938933567324625171839304152383617382861373238988841591287200867038790808111978368772264164588312301670001064441847522024927238084126625044991912391843911246581188250667651588646625304748877205892950917248 (-466462754187647735079/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 635654367182642441973268549171749205963928873431333135851691083177026244620876308951666465991579136497069814010724267832529130898646189411831873379444392808053464699856777383628126136451775576738263281879070669514601627720430667290906194753933584 (-1881517484572243982667/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1004559765176308315112170415211019811400583041291010366004248736290646460008806477545707985260906158621129737159520211394504359652394880551718245126841331215686448074704148252903227709348882947228142419829706787020798454384548781862252565741785361 (-117315746884968759723/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2663693866112767518819997388359146186352626258699517492405943843540668322703319021746071458203821412921909821498001559538507072216800144100790620465738905855607130716906648669771345373960975958121119614570663715403992578079545485942159808287514898 (-91301485737268124781/25000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3187808448118341201539355597266016350075352155233036017697202659671221175370478640378114396693854470484639825497924386310307405764142729405284430364529464970928661330231253905324421574753811835978920601642983933270292921211978610886048558694277249 (-1835806590347561409/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 395381114675034888391819530352472543991381548824401591905209192212285871540028692955715518353260708771514945987206267153868508711725763416628647264086527252476018365173456254029561700425471755131161516241085038178131074736223797998974766147338512 (-1864270441400875100829/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1427830422530773080369062453880892306304217497108600552577666283137319943929502023262120382203260832621624865285223620428511225888540762899667889475360295375640903175861569385766685787439690468432756221442585649167015469161098931272524472826990721 (-934958386784257285173/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2839462830751206725852073604792649852289674420658984715472866743655996889619121459438752093175824695545953908168759077915674510028329566843333240129502166141386738075789701031879582557834245868753426535638124189410892884246235995516763652528369938 (-911988015515425403949/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2832357931138316107833856702360934963293311538826111901167788383413242011132328862614761710938248297650263293206962124559485589191363403054659365615864774122810293620478897443370986958022974372206213058374197771086497210701937828527275895086485779 (-1844006447130937330401/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3185385744890038920791627487759722210542983384232605309176561973814221307164873239370515996845433369597886840219647213555807126328413042604407463719091658625885514766804480035679227617158352747419358192523372822033125222827994294551717253925187714 (-917205681264559209/250000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3074224344203685085569601387573041269612181150132003370062327447940956384236519230037376232195921298048901674885265548162410299821205264294754078574677622679134646041446524328609893730741371551971000139660617326512500060856934536639710279204122901 (-463938542593217852037/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2304374858884415753240359329458870586212573883363193148716724218941214506901313783421267193289598582385053163791702059983205241998824782539329129386333283002597251004664126464689261059316721452798525048347729682594717633796295753643271565280842005 (-1877635305549387215469/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246304594514172661682177897344164713426747730170449069334928295359084476147746140372997663259760851818693977432598265903934149926189347352399329791542019338996127084951908307171342502257834715706492166547675309647145835024700643879502992423661846 (-117141468112813928163/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3212323845978658017074928192539732556993095329706409186188927040178121621270016240145614600420960787431756391872153454212464056419316843892320945171986260227098199905614858254848011358478248881673117739824354671649913209366186821601668047533764737 (-462481145394618159/125000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1472271514520141967438466673260275613799773734215850247097194566989361660666596048008413227614493124923822401196071075333863987812719059250811451398219860179921065922363922280457332096151305197905952491539585184148101335307070815709840857953632533 (-233106802134531492783/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250839443407952167083910422107310570502569311406336081243812091276668274364266200491804224397794115599506845380998782730501434288912812152835954652829246807465082194043068289756182739874818309832207035271853044712853469492765196291979333911847190 (-936052544282550369/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3203946423533273936136322725359371293827325035650263766552250723493944211479962943381106689511758684630226617914349440505505282641202791769432002389095697120877623340515398689197830332064851482579533207288851419279112549695350993142795560059150465 (-230637523852710453/62500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3121016145703028347935198654953977737288266576419195287216139977860934528758119801995698931669298164841798407246604877522149222167020249122529446951940606392961171631510881794645589209180298669229317504578044253846701836338048057852084530733375769 (-464690638316326731807/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2751003831266572006970953426378905234331886776051395664159044636442863995934352365067474467204698881640019845092776547184666304882497248039948725877633153547007147103506203727003934528203527594464817134860582472025410071209980199318164351580778777 (-455962469313585730617/125000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3198482819207332580406614810153026579193157900428262344026387829892060479342707679649987944754878727687948946554735174738562384229084379283152949235195446239210321037005062628592751297428106969693371947098968027876090352680650925510534332517941377 (-1841953796035643527161/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2597628455411431476294430955185416297945699582163265923251655385933596336719147260340707559954325736072295661258509911655209751822117551556107558372635541023207880367081414576042484809335025069786649484118220758901204588528987810540101947414135043 (-372501993361632009897/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2858339224249678954594320890208946428873402646477292119002430068219359639191211551810493794238270995797645507103299089074989816136019053923344008242829275156516828812855499544770535131641523410711518735156135006878158371702469311671363650883821827 (-468493249342790291169/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1717065915235626021108740609675019201567422423969439240194307086719184060180359167083384275440852320837165298111204039551438463351743160458935857403498005138705280194761866702022130942375365557334864991758120528528759905687326295781560225848668289 (-882512710656758277/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3214660464098754755455697115807072396670747797064349785093559618074906557495353596826337076875643005471795958524755709617930801325091797682336348523367946132644121132062116178576732847230681450473909531777532727891393036610526262391298983968276743 (-2314087793063277207/625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1218765431088895923820679339680563155481833351602794201230207649989764109232503959668479588684303718669051344369155321762612806299874573587763121645040800497131963514748798895639741619947518812830252430519532904656640495428232117477645347275493506 (-375964957288967353509/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171629500880351257697244475224880159423508326552332137401078386681162863034773446209229319041089616791550823673955511584843664339296461443753902090122519254693087278427195409134973274382781172318064163562037475161934127569577642167120335966761090 (-1843712513550715029/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2102515334257481460692306451952552365984752316314376779439694133331983101883881313736048993068920599354623411279300222084768526806080497606575108616443303597205891969896296868838732917697348111360991213741535523608943841791085448699096084464435460 (-56073539467613433/15625000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2845263013524419149045873239477535388256914038992582868844132880218332300741503698233632702788292012689396748239718892230900659359153940647176670003357379577831456859057141326820722552626615792571293540869896846547720475655551872526321389141917959 (-1881313062939504609/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226665078020174155699510320352381991084659271513186227949832776944770365411198878924876810829062477058492292900313995572250066270086547356453065308954027330106587994780964275213643642108816810704498113745670578260384659068686544096141147654488327 (-1860118068509151093/500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2808396264992173191722045805865792183276079810032288005183168244301515682697827251947185722021378265383175450711651657104954983849786681927627659791141774765812114808097872588761951348068643233853532531006738581181234619653588997996170797950521474 (-1876514199094481631/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3201121295215174749718209248148130452262793419514281175596520408884213433848314205393967592590779096355627531929734306192861563977679934259327502446777389205645290426341987947415692485401687115548069101210762043217671080821933705017771285798629506 (-921736612904403465171/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2619355320892234997852138476568333745468091795665555095730011122272478129614994824455824609840472311616755907475015952746891448537080163202121128909384871044314694139523234204991370867612477743318940608828082312848666020672836435055337374014423169 (-91622279153813583/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2115325163015534118121832279812173776642196935536124968102917044511048654451900326252993568685575130520253574827798275387691456185346030433986297866990149205732529025178374799700704077036950893402185725904494826186775237727618297960973913182384257 (-1779221040099786783/500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3227292991394914120829398588565333823097005976346624310770685564503186870410976542036121893513416210014990981761328450380758995223466769491648697285404143736855264146991324476355565672678961751986464166519692820643403366846850494232329942682800257 (-232318133297781929817/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2822869685210435561592873236299054622715014805406599456256263872369790750287120137940555031421485288794999236083491377730638064965642804391579454869843721535217599238296395239001426675962347433597098669040434930832231070553166249354397918807351427 (-14689786731343145067/3906250000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1517324084270551782036885854960218627492661879985193785597509735084581733933858061494832914570101094453374619677415467264482780638820357821726658812479166525212142532567131205971456502753769355628911828281655063862888683841815458237991778559795472 (-1881298386315357570627/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052872670071838232212452088060309614968306515005808030215416036108064255603002934120456856614148068064922550505608925395473589714491357676561294553385063629051469676323003305528401936556544570529618122585922363435959653128812348333713661932142721 (-94107947466640657701/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3228701114552163727669138639310580728302279057352347040658204773833140114501470984486722100102651171045451828172708951867213652556664816216750066317879267946039942301141724956779089680808885738263757710698278077386942299443793109760718498560888963 (-929677989480954129/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2877991738162435854715313598519318959936547167006542130083403700543656136156661416386427054564710736383542770896573095768434842445086454060991132741451200909697658975833547104969849161014766155940084783224831661939074336856413081136583169162465554 (-920809760957154301161/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2931335801531610810446406643922176590555012441443580380285199477651643694210711465035397859111563080120729992646838542836633773462329782136847235510839545322386907818091267700000080922317733169948856464426669308158746357470351522654659826300387459 (-1847809047866376837573/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3215071432582043583772757158551369331123240330366801134920041166601998113259668558580956158990058728020048412248850930008764336785805564379595667716301938533900645541144930168995384700789326877668896412030041205100225065605837954058270273874325635 (-92575344652483971/25000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1821502362897105500703278585372723523172934139456184628640420723198220469322896801182067361306339697968149545398883467200115821708090261524152501408087792722634009862647344314159779554092247443850835458387498575278890241281764867308925506908225808 (-374675632983713309163/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1205910332764107695127222199436233232407228943045818298390340705033295810976827376576925444991727965520851927380518030429294995845243394195555544160918037978212752041305515381268085178752909240520196854655240147590306521402414620794314670412964113 (-235160930899007675793/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042950887668714308306992112180422088149601162892901830317244897829331397396789914255690103165310248951326865481364802486598095464740220566938012600896141528131184927727786749247451002971961948772509746458959052214632951036972412376897806196424835 (-46975641645686721333/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2946127697579836926673452928348875193105473808026784802161675269707852476197496137468243241821489018258407437973586423155260559334552908612000461738661983655045525984926947308433246084308055118347786727368810092196631388551541642224348525517992067 (-18562066513473346773/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2780388520619567773115992729825268673777123389603934414642678157076721133704861417190806135998384844359321864510833972666660904781617581122583252155619261961391166595712130197425567944106907141117210484691665207460483293732956590323852934229827715 (-1877319635753094897/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3119623077672114537579642150662484264373994075289458964477872243841303127404341412027338370967049900983983205285820803183031737684293230921405322614717406616206867621013721388095959169957284670600934395953889548449448287032490158243109925483376769 (-1796539755674220081/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2967977270154365280495011903952273172744482117253398611344185736116068859136580288646078000865256623998954775079973470959038511890871368532586205640557863676476348097798499301829721445268902217592085800624313799599586480001082289897134085930774659 (-2331470597469804723/625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195129589355536257661877971677170857541616854700072328002628737010540658961346382381147461568450527587690663323857742251937488236532901864794505686461092113574283017731359618769105648731099055986305825231482767548755614360556190170265527046635651 (-23000284264065351/6250000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2095804420528621172006209932278655990716386123430725318470171518963419941680694759592843074309600694612229111239243103789613751108372281379228494114611696849936187856497376868102620087810034193465543629294079666182023770588272116244489048801222943 (-235155683204395333401/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 952079131535395637581719155131901950930863744316644814601726015940496038248653260910889603491688841882020371507324190158158885194057484867987095261694950895322189753453793660495647079913687140783704366406474437147231163274326153111336023404626208 (-376111448147298338757/100000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2564691225087731070966023622959152673267184072278310660832483699643258591969880996728915788843743211672641034648972763693841530892517375890103499955561273501854165924490879858616778308775666957635319599777038175969679243216963890145217003752259861 (-469379813134133148909/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1855601677064254807927188264812401443753925149682262095223607892005843873506767916148452136534366291480569278418795768964384982997478415728652798712272314903389167407535762624045670519980894999704570524567353050993079948542049065152058695788118293 (-940460792950900141689/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2887024709776751300588718381040085321574295829602515494972104136417708300310476173333401300698587052099114053248203221525646777853409542162089618741635562156067350076023015744009792653437466207587165861197902434397201707157114494018359790418186517 (-188265748272004663599/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2918256881925487711955020502691695758444249225105249444495022727717465074448165137306586046213207782057393776264000440099240417018210933127167217155542601903290853140231345021462313275359095202903688378374285989471570629804221528331887395968143637 (-93745389899787325899/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1275762550536966606343171655377257826616971308456000163890867782037796072154924055434073761237927207829380699343705544035003121270066835541779636328214440277649679205192753772970959816689833559500859582599365919229355176751966808688587862688542998 (-1883026269841406431773/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2272755707476189648884002094422661485423673355209294356459785584698863766086510699380088034561851695963769272712969618297323067160313001573658678671809938151163888455020053806195437986850001536140093204529570800654865093781493158747326341401432341 (-938904509322497827647/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2254125457479242964207478243795919622907700005249110983434636614236359575358026634016379669895149871160897733815005808478687547861562003048086913240715001299557182673215741880793216537465901014178962072815263767262514499690114418294377476801356055 (-1874019869071328565429/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1815218801171371092308486215582401821375401279579645353569778175522016044879763602044833187514662817511268601051282840112752929945520403713731197241491618849241942709047422987168498684204822233788649514677214928808354567948290456244140956907729176 (-117432122254687034949/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1074938938417884142515146190556555888777599048533170535704083733814923534491788814297656160022669498310088195067140993038306695572383937477040188228006483917329290183083251819659456635491120397955718539705937300167606306489944377802788850702913816 (-1877656761985471751217/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2215736578371104698791899560680858160171736516420340111059181225200235068547666182638412138619345487493613967750528551378099520413987497203884162194721993798249425479730412012609365307354302530245866862755954780276840170682366661987061279478518041 (-1806625265245108874709/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1728782918940763815988630376977305127720911361329748993960322055078699318273408054829362072644187698464320810045516085629280594701473269105884908368900068915625051070182993142524019988651258418383413804289258359961691527690212657813690673060458783 (-92757204144646644567/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3134203420543685084000192309071028728135226688636760614413259293674384906443763826137657402003399902884788500828892294466420381929148925185998866420154192440553586862039520648432474117810323730790981886789909809201421442469496588680277038299750529 (-940570139294573622699/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2536333800661370528741548533303312535520788284908778514702850251392675092906883328701140015143855118631950991333551746024719830255746702119838874586940972088669192631657136215990748216046055975035220686201456559811041219633857633780925910806655257 (-73844027127576338061/20000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 264797533090104125147385702322005421563968495609965319181550391757937161854820660845112603891016722098279012299710272023215638204738313838994343021001186634570713492460739968136154340735360200220428557233175910810518207420186725240598164015845653 (-469713136487899462311/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2642938681407036612061856133980049158813865501118773315622928944214013870014155275781272009405359012824435154182668111685531714357468873377045800802485002389366799024168502038679836233681402889999525159199451574774581099468854710929293714255933718 (-235274890878723347031/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2637880575708794755692030852079385466585031384166565220317845414075805491159744642203267725016806070795105515965293594864640660336407901371315971238086623845123243761553972476524397754069780909473667639951161735308872285589587889131857276726952065 (-4677206681839073319/1250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2306722234387171803752861740427228732571447018455950248206208873006592465324641184306068983544901901216587507101467991777648809766363424334027693105918105484853034547731073597186030583813224570994053275200151057773871038822838454470994000302850346 (-1877799783988090433373/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1716380776752646682345011452844648361199712728820657656820012489058742267070290933387725933177027125301449305324623317215894714842067781427377262792109259073350600658432233718122284593075650421162439068512012312472228464147135984355738963087343747 (-1882083743629864951833/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2323378543736535182226010927934094050036665000696168895405466786009714465338067282670019451927882753056955787453892045101149571332171432989504525910475685022106794955879818487368002158276492384854770901121688166831484325442673818598957404624687402 (-939554842159386497451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1847304296838996660171050518493408086728549418930544718138279044466174652021081423420095108461326355319362570877380355730550721235081171389152110465052106377496076962436290046717073235953699234780397707847831871918389073924874709647480583258022189 (-470304448850531230389/125000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2142124694429219751588961619645431129494480553540650880894267075366150373276874823813244530218665543120886443820872652489341289786093634748779580883860245558149313870720751527505668137082610562691359237540231595155758704191850534669905559358963989 (-375623365716198158283/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2772185716802145082120115942404369702712672685143765597403408286238086438769283324225935303289022019962357317113510706989994347780676089829395942652946117249721008862556220485539387025305785542533425265256313929950902306354064141862873158534762775 (-117453013327212896211/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1936261365745448420818117184948471942222629509509248736043943306996054081109064391022995285490709829941491771228056057154015158176003554601772969450520830955018996282916983962695131256351014942134643477033049221879892077223155973180799964195483927 (-188291171828947172091/50000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2752522002708895699098774410052557989942342642422297699472898374512545784161777601222376158979012040205813162127132845071070785524200339370289404080631882264881734187563207544300328095499620871586055123015327443310543013654651884914599663204856084 (-93753150210093480003/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1271160943358063811196200088739850680940346333133191772583345984183249793616735790436535869110608719067934011211836832569131066322463010484709704600895455455543625675136813806039551061886651597148615833977197816783527294142292908086205499401101592 (-94152436237850670753/25000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2533366169581699155556843452468029518385477820240238850630007969160994009699420146055086596373266524949850806636155388977877228475884168890312328830650069955614553058411499266533050741190594599408788761788797616918331920299937258157646667196407938 (-469280615680334328837/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2712776104522872029902431145685796088528660366807637852011564802222707269945883720894285138575466194334869268377872479671056405236080096143224652870254718454635676258996918158889812490192905349977654584360775521367924867725379120766169526559830319 (-1879995190364547648117/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2616924647302930540866999476157669872585540271760415787063756956449084467928885460368676434253653626496850521094880481560350380228960021167646846292767724960989617250689350144983854808515426889971229551405643297614840059190443208182482145013538945 (-468481475138875120059/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 951699731932937443841825224769391782964038824627645230411672371869345685186593265876296904457594058616720340480056916120730797045689749244921317647129862713954817706494954325770709331988605839808313354566575498644383842202376931176437944965210415 (-1880481736382081634897/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2703501599713883257866329747508061420327927655812128488111965965630629319955025100640867239602696748210242630066616707783499450414084502464068446141942002821024374514014704479836171902511106669967429175768864267362768526514191890705246959678787887 (-375665775202855725057/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2913042234169661877168566631548951652031604231134137847212822203103443170607402365205095827720564903221181041755870328137971186302625868346294210594017078890853464938278411967928305408132011890198688851858698826715198891292432918875145859426881839 (-939145249211517031389/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1454611668998630474509006320827547160146841083247149119176317291045678995949957482452522027073015265988737304383061371144331285182945166897939659146446684909007039948760976869733807517787376944850219956507834367894589164297208797823289453579133057 (-469610697146795778177/125000000000000000000:ℚ) true)))))))
  (.leaf (decodeClippedLeaf 16 604210094871691185170241642359405975067840969460957452038668937159455695548736521710344256236955410638855439915634756830378937496891672128840499959677035321290466622140970440982175989463455066815653494061948612590871657318138174066859623379886209 (-930319384702341483051/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2608127061807480675944994872182497367336429631534807139243253541542351526603436752159782882400112025728350513680281675242328509479190652716896407942982467589170751276738967343521901454230439408190888949566947590289381884867425612137425811506364703 (-934470241683107559/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665011070781956055504763521694225363810572539234374793261466096754226066437323098692503007298137670906052216089627773316214532215248790952851254196141342959775332381166363778144800111631200263932351250239176165222777988928239239495187182876696705 (-94150985227078571409/25000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1893293957039608908426093325519887366015305422595329332540199874966013573261576769212437366126173290999570383140111827246528734654273562728518112739060750629931828741057272162666960666175615519697923851148228997852281249272656615815429647062900865 (-936378655428323431713/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1438160322952284491922010164289873173606892470696530989517095120904314312451165125724252778907205826988813576886216610802295691716510202270507577988788581284068762136838577508693072727004462909958210029508779445836740569754331980323980422260113687 (-941468641662420381063/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2136027211981253038411306715569420238516791767559007174494907697198420656860075540385445719882471204268997593284394290204191298775187787322920424296779255087565917807420112219857448863130877017052936852561375051772310262209783843599300662690062639 (-15036327297260294763/4000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2815426409912007539977931641740651083807972434654532684562890837849263381631030306321363647336069856077559152273169692769622638669232153382276871626506204712531894730256346674637450048982875601473638544179791927686664712386767371391590745551237399 (-47038052219757167673/12500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2718956338071828481955717687929939708057152901544469315261345159960497248570659542639621540853323733152942787340060311267417900620595995146708812783517644373189834463554916106287752121356181299216428605207129686986786299927303308905855027462381871 (-375114895026072686817/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1181731461257201277275811242494122900037387333244663298915451949438765719545555770838584952229057299145547786982389350208388813738458765670425595313762175328884028012757828165625505659134783930541948540578061274817591744431036006259700862033657985 (-1877749794535433397891/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1194230940827879306436205434526234556091705627930230569892708947102937925673117644920982616985400193067065621669042025658979027183441683524287281470578676045843381564884706563261006283160130702514311044721417963769435821810567798420327725514186881 (-744852399255344151/200000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1727018135152150288657318849530885137502565976193165417219540007321056405198642999136124242177182768059905452026862448256970548057743438863238203152530665280710776563252411765203713265158453245550026695541963140660321791885625654430013022377599105 (-37573611679856699373/10000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2325689818192400839299162780024326417587982427737974980324926406269252902463191738894178977953742715090604603371435332021297150086918205142447373429182529858601024328172229957198873469216933066384560251397242989895728392861768058888649091439792404 (-93792069066647271867/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 586539882671490946017571743423936694467038705490266187287506272765695323073182828500146956150991924555805989315100938920266685134885376958560711855442454811266732857641738133843913667859702490620743338041243206629985804281412393249724803407659137 (-1869384000368443069269/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2281417041473598372886563888326414269243725118843065792563406885233274828400338096670567411611608399571098945107128615370161883902837033209942119195303916383186184734657224078660729195769724325451087199852071089817356248752568516466152389106262145 (-187788342275690739/50000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤534) (j : Fin n) :
    Fin 534 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough534 : ∀ j : Fin 22,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h534 : j.val<534
  · let offset : Fin 22 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough534 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2888559134504255574512408577232622731646805576458007586258931398917074088340582358626753035180526327948973676180039621195273454291700706360436285388975297657195244638128453350643037929049070846683141044342606994243245622442344012931670128243671296 (-926989746650719846077/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 444318948897577431519964471935934938746868046499179172060834812803107685637012792654598993786552334118378870495376596211628311047601874271151482090770246388352270216032846893626978331655152944202860549352499944880086806077498986354443791387664642 (-93751801939306136511/25000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2951614561815498619129955117628786316134487455182571462799050822824686415728586818433002162921094708520939511663728986578184018817769951544652795143429679804195826862992112902054095072834387491012452413651715922637335596231994343356842375907713153 (-29144343259300641/7812500000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2975868682907157794804388152987589428694896203216457380351245847037864522321814082046995337331817099761134876324668409239242105744167528676894311820042779326700347477437733102599577419097879508878022277908733871804631309288329360310862212098457731 (-467401334540375073/125000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1022525219343682821784882836511166412760095121337102232441658229585748791229585453274424527883595421132671282266368905740384171587830781125096681041813892376196487422960923865127050994575276695019582923457211618573026280046225960495944828073644294 (-935393655214886436483/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 103060988074759638336743171837724265697031472282179188505548802152772922783155420975352507642511824445056413415727267247973311113967547484034509525692944326441078078339544077653324846687330991225981049284671048648117589052850190539153667148595329 (-934687171098554121003/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 978989206125851667995229886100018069860954141362057236709988549130069987867657595390237386844513477490859090394861193891792491466018926188989528097371814246815120062859653195089626732524716363285763100684574189470250246967839793224525756148895873 (-14064635559685020399/4000000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 1768541423841574620109202102583109894003172187025666340222201417374078716829786309711258483329320302859984006410276929766546762425252772806071650873685411665708161668580394004971596537268186506973998209796976343405309810779362111101909235643875591 (-177725031325497637779/50000000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree0 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1401567952795179655340138858391815748838671566307545869802254631576006833589580287099833411728443044805936178517545886602975131638734444181924571591892002490815844337415175561588988656615829943839506479924058980834009117909379866063515313487822978 (-11764278676145038683/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 355989715225071074692741856816643722177918191392117146841986105148000762872297368178000311201681837785364152818303004312262755434081448015377156450311304913674830596391847656273579470915604404818349719438379271827796610220047762850566329016045698 (-1777602685124849333037/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 464869847520508233184268450808795116531521157763100698684101831335806477829589241671717333701277873963517053948029828799975219711859852343629911116290774669476054867033217794961720570301357706423700094673715160109544369877224067578366831673741442 (-43873155075126850977/12500000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 1688082114203475662936026603010430802221956911661669058850681785500327652178291103494023159551459192779554043369506388403150596003399736552807740422357376397135261482093564442292514469094316066695997484133333839922509489755862438501941254232637700 (-188304894512922702189/50000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1482729930501074814770865132986797794510302656004823590829510867082310696104760924698034359777113189500937958305294278798406556387543158401204312032254728152393351210371873773115247085708106956233276367125063914921706034567056308595238818420945027 (-1863509392895305219479/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2727235433351258223650952206646014456934003706102351980749883493815872682135300312252953417203858771563507516548550707111325389215200366366862629810966736077719962195358314109032986509754607664358277443360080952363761655446842883348118271339417731 (-1878539126603564608413/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3149511358396380856478807359539876970976612451045292788736421517298092772390368931464170582336595287972209262598137127378945875832789161995280543910745634416361359265986920593764544942548054482575240094597302398534065472691441169854094763995922563 (-1813751945543687218197/500000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2179674549783795692217529902682223896908177971070019625993924973144273627148630071307726498236920929186180201562096189884783723712151655591114288463988906653913623622559405486779362350392148788696150795286788983277801178147543953224023210824155407 (-1852592758522282581231/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2293799335900005422060752357463261309243166938933567324625171839304152383617382861373238988841591287200867038790808111978368772264164588312301670001064441847522024927238084126625044991912391843911246581188250667651588646625304748877205892950917248 (-466462754187647735079/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 635654367182642441973268549171749205963928873431333135851691083177026244620876308951666465991579136497069814010724267832529130898646189411831873379444392808053464699856777383628126136451775576738263281879070669514601627720430667290906194753933584 (-1881517484572243982667/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1004559765176308315112170415211019811400583041291010366004248736290646460008806477545707985260906158621129737159520211394504359652394880551718245126841331215686448074704148252903227709348882947228142419829706787020798454384548781862252565741785361 (-117315746884968759723/31250000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2663693866112767518819997388359146186352626258699517492405943843540668322703319021746071458203821412921909821498001559538507072216800144100790620465738905855607130716906648669771345373960975958121119614570663715403992578079545485942159808287514898 (-91301485737268124781/25000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3187808448118341201539355597266016350075352155233036017697202659671221175370478640378114396693854470484639825497924386310307405764142729405284430364529464970928661330231253905324421574753811835978920601642983933270292921211978610886048558694277249 (-1835806590347561409/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 395381114675034888391819530352472543991381548824401591905209192212285871540028692955715518353260708771514945987206267153868508711725763416628647264086527252476018365173456254029561700425471755131161516241085038178131074736223797998974766147338512 (-1864270441400875100829/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1427830422530773080369062453880892306304217497108600552577666283137319943929502023262120382203260832621624865285223620428511225888540762899667889475360295375640903175861569385766685787439690468432756221442585649167015469161098931272524472826990721 (-934958386784257285173/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2839462830751206725852073604792649852289674420658984715472866743655996889619121459438752093175824695545953908168759077915674510028329566843333240129502166141386738075789701031879582557834245868753426535638124189410892884246235995516763652528369938 (-911988015515425403949/250000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2832357931138316107833856702360934963293311538826111901167788383413242011132328862614761710938248297650263293206962124559485589191363403054659365615864774122810293620478897443370986958022974372206213058374197771086497210701937828527275895086485779 (-1844006447130937330401/500000000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 534 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3185385744890038920791627487759722210542983384232605309176561973814221307164873239370515996845433369597886840219647213555807126328413042604407463719091658625885514766804480035679227617158352747419358192523372822033125222827994294551717253925187714 (-917205681264559209/250000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3074224344203685085569601387573041269612181150132003370062327447940956384236519230037376232195921298048901674885265548162410299821205264294754078574677622679134646041446524328609893730741371551971000139660617326512500060856934536639710279204122901 (-463938542593217852037/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2304374858884415753240359329458870586212573883363193148716724218941214506901313783421267193289598582385053163791702059983205241998824782539329129386333283002597251004664126464689261059316721452798525048347729682594717633796295753643271565280842005 (-1877635305549387215469/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246304594514172661682177897344164713426747730170449069334928295359084476147746140372997663259760851818693977432598265903934149926189347352399329791542019338996127084951908307171342502257834715706492166547675309647145835024700643879502992423661846 (-117141468112813928163/31250000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 3212323845978658017074928192539732556993095329706409186188927040178121621270016240145614600420960787431756391872153454212464056419316843892320945171986260227098199905614858254848011358478248881673117739824354671649913209366186821601668047533764737 (-462481145394618159/125000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1472271514520141967438466673260275613799773734215850247097194566989361660666596048008413227614493124923822401196071075333863987812719059250811451398219860179921065922363922280457332096151305197905952491539585184148101335307070815709840857953632533 (-233106802134531492783/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250839443407952167083910422107310570502569311406336081243812091276668274364266200491804224397794115599506845380998782730501434288912812152835954652829246807465082194043068289756182739874818309832207035271853044712853469492765196291979333911847190 (-936052544282550369/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3203946423533273936136322725359371293827325035650263766552250723493944211479962943381106689511758684630226617914349440505505282641202791769432002389095697120877623340515398689197830332064851482579533207288851419279112549695350993142795560059150465 (-230637523852710453/62500000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 3121016145703028347935198654953977737288266576419195287216139977860934528758119801995698931669298164841798407246604877522149222167020249122529446951940606392961171631510881794645589209180298669229317504578044253846701836338048057852084530733375769 (-464690638316326731807/125000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2751003831266572006970953426378905234331886776051395664159044636442863995934352365067474467204698881640019845092776547184666304882497248039948725877633153547007147103506203727003934528203527594464817134860582472025410071209980199318164351580778777 (-455962469313585730617/125000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree19 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree10 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3198482819207332580406614810153026579193157900428262344026387829892060479342707679649987944754878727687948946554735174738562384229084379283152949235195446239210321037005062628592751297428106969693371947098968027876090352680650925510534332517941377 (-1841953796035643527161/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2597628455411431476294430955185416297945699582163265923251655385933596336719147260340707559954325736072295661258509911655209751822117551556107558372635541023207880367081414576042484809335025069786649484118220758901204588528987810540101947414135043 (-372501993361632009897/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2858339224249678954594320890208946428873402646477292119002430068219359639191211551810493794238270995797645507103299089074989816136019053923344008242829275156516828812855499544770535131641523410711518735156135006878158371702469311671363650883821827 (-468493249342790291169/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1717065915235626021108740609675019201567422423969439240194307086719184060180359167083384275440852320837165298111204039551438463351743160458935857403498005138705280194761866702022130942375365557334864991758120528528759905687326295781560225848668289 (-882512710656758277/250000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 3214660464098754755455697115807072396670747797064349785093559618074906557495353596826337076875643005471795958524755709617930801325091797682336348523367946132644121132062116178576732847230681450473909531777532727891393036610526262391298983968276743 (-2314087793063277207/625000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 534 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1218765431088895923820679339680563155481833351602794201230207649989764109232503959668479588684303718669051344369155321762612806299874573587763121645040800497131963514748798895639741619947518812830252430519532904656640495428232117477645347275493506 (-375964957288967353509/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171629500880351257697244475224880159423508326552332137401078386681162863034773446209229319041089616791550823673955511584843664339296461443753902090122519254693087278427195409134973274382781172318064163562037475161934127569577642167120335966761090 (-1843712513550715029/500000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2102515334257481460692306451952552365984752316314376779439694133331983101883881313736048993068920599354623411279300222084768526806080497606575108616443303597205891969896296868838732917697348111360991213741535523608943841791085448699096084464435460 (-56073539467613433/15625000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2845263013524419149045873239477535388256914038992582868844132880218332300741503698233632702788292012689396748239718892230900659359153940647176670003357379577831456859057141326820722552626615792571293540869896846547720475655551872526321389141917959 (-1881313062939504609/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226665078020174155699510320352381991084659271513186227949832776944770365411198878924876810829062477058492292900313995572250066270086547356453065308954027330106587994780964275213643642108816810704498113745670578260384659068686544096141147654488327 (-1860118068509151093/500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2808396264992173191722045805865792183276079810032288005183168244301515682697827251947185722021378265383175450711651657104954983849786681927627659791141774765812114808097872588761951348068643233853532531006738581181234619653588997996170797950521474 (-1876514199094481631/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3201121295215174749718209248148130452262793419514281175596520408884213433848314205393967592590779096355627531929734306192861563977679934259327502446777389205645290426341987947415692485401687115548069101210762043217671080821933705017771285798629506 (-921736612904403465171/250000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2619355320892234997852138476568333745468091795665555095730011122272478129614994824455824609840472311616755907475015952746891448537080163202121128909384871044314694139523234204991370867612477743318940608828082312848666020672836435055337374014423169 (-91622279153813583/25000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2115325163015534118121832279812173776642196935536124968102917044511048654451900326252993568685575130520253574827798275387691456185346030433986297866990149205732529025178374799700704077036950893402185725904494826186775237727618297960973913182384257 (-1779221040099786783/500000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree37 packedTree42

private theorem packedTree43OK : packedTree43.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 3227292991394914120829398588565333823097005976346624310770685564503186870410976542036121893513416210014990981761328450380758995223466769491648697285404143736855264146991324476355565672678961751986464166519692820643403366846850494232329942682800257 (-232318133297781929817/62500000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2822869685210435561592873236299054622715014805406599456256263872369790750287120137940555031421485288794999236083491377730638064965642804391579454869843721535217599238296395239001426675962347433597098669040434930832231070553166249354397918807351427 (-14689786731343145067/3906250000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1517324084270551782036885854960218627492661879985193785597509735084581733933858061494832914570101094453374619677415467264482780638820357821726658812479166525212142532567131205971456502753769355628911828281655063862888683841815458237991778559795472 (-1881298386315357570627/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052872670071838232212452088060309614968306515005808030215416036108064255603002934120456856614148068064922550505608925395473589714491357676561294553385063629051469676323003305528401936556544570529618122585922363435959653128812348333713661932142721 (-94107947466640657701/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3228701114552163727669138639310580728302279057352347040658204773833140114501470984486722100102651171045451828172708951867213652556664816216750066317879267946039942301141724956779089680808885738263757710698278077386942299443793109760718498560888963 (-929677989480954129/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2877991738162435854715313598519318959936547167006542130083403700543656136156661416386427054564710736383542770896573095768434842445086454060991132741451200909697658975833547104969849161014766155940084783224831661939074336856413081136583169162465554 (-920809760957154301161/250000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2931335801531610810446406643922176590555012441443580380285199477651643694210711465035397859111563080120729992646838542836633773462329782136847235510839545322386907818091267700000080922317733169948856464426669308158746357470351522654659826300387459 (-1847809047866376837573/500000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 3215071432582043583772757158551369331123240330366801134920041166601998113259668558580956158990058728020048412248850930008764336785805564379595667716301938533900645541144930168995384700789326877668896412030041205100225065605837954058270273874325635 (-92575344652483971/25000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1821502362897105500703278585372723523172934139456184628640420723198220469322896801182067361306339697968149545398883467200115821708090261524152501408087792722634009862647344314159779554092247443850835458387498575278890241281764867308925506908225808 (-374675632983713309163/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1205910332764107695127222199436233232407228943045818298390340705033295810976827376576925444991727965520851927380518030429294995845243394195555544160918037978212752041305515381268085178752909240520196854655240147590306521402414620794314670412964113 (-235160930899007675793/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042950887668714308306992112180422088149601162892901830317244897829331397396789914255690103165310248951326865481364802486598095464740220566938012600896141528131184927727786749247451002971961948772509746458959052214632951036972412376897806196424835 (-46975641645686721333/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2946127697579836926673452928348875193105473808026784802161675269707852476197496137468243241821489018258407437973586423155260559334552908612000461738661983655045525984926947308433246084308055118347786727368810092196631388551541642224348525517992067 (-18562066513473346773/5000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2780388520619567773115992729825268673777123389603934414642678157076721133704861417190806135998384844359321864510833972666660904781617581122583252155619261961391166595712130197425567944106907141117210484691665207460483293732956590323852934229827715 (-1877319635753094897/500000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3119623077672114537579642150662484264373994075289458964477872243841303127404341412027338370967049900983983205285820803183031737684293230921405322614717406616206867621013721388095959169957284670600934395953889548449448287032490158243109925483376769 (-1796539755674220081/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2967977270154365280495011903952273172744482117253398611344185736116068859136580288646078000865256623998954775079973470959038511890871368532586205640557863676476348097798499301829721445268902217592085800624313799599586480001082289897134085930774659 (-2331470597469804723/625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195129589355536257661877971677170857541616854700072328002628737010540658961346382381147461568450527587690663323857742251937488236532901864794505686461092113574283017731359618769105648731099055986305825231482767548755614360556190170265527046635651 (-23000284264065351/6250000000000000:ℚ) true)))

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree50 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2095804420528621172006209932278655990716386123430725318470171518963419941680694759592843074309600694612229111239243103789613751108372281379228494114611696849936187856497376868102620087810034193465543629294079666182023770588272116244489048801222943 (-235155683204395333401/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 952079131535395637581719155131901950930863744316644814601726015940496038248653260910889603491688841882020371507324190158158885194057484867987095261694950895322189753453793660495647079913687140783704366406474437147231163274326153111336023404626208 (-376111448147298338757/100000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2564691225087731070966023622959152673267184072278310660832483699643258591969880996728915788843743211672641034648972763693841530892517375890103499955561273501854165924490879858616778308775666957635319599777038175969679243216963890145217003752259861 (-469379813134133148909/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1855601677064254807927188264812401443753925149682262095223607892005843873506767916148452136534366291480569278418795768964384982997478415728652798712272314903389167407535762624045670519980894999704570524567353050993079948542049065152058695788118293 (-940460792950900141689/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2887024709776751300588718381040085321574295829602515494972104136417708300310476173333401300698587052099114053248203221525646777853409542162089618741635562156067350076023015744009792653437466207587165861197902434397201707157114494018359790418186517 (-188265748272004663599/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2918256881925487711955020502691695758444249225105249444495022727717465074448165137306586046213207782057393776264000440099240417018210933127167217155542601903290853140231345021462313275359095202903688378374285989471570629804221528331887395968143637 (-93745389899787325899/25000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 1275762550536966606343171655377257826616971308456000163890867782037796072154924055434073761237927207829380699343705544035003121270066835541779636328214440277649679205192753772970959816689833559500859582599365919229355176751966808688587862688542998 (-1883026269841406431773/500000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2272755707476189648884002094422661485423673355209294356459785584698863766086510699380088034561851695963769272712969618297323067160313001573658678671809938151163888455020053806195437986850001536140093204529570800654865093781493158747326341401432341 (-938904509322497827647/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2254125457479242964207478243795919622907700005249110983434636614236359575358026634016379669895149871160897733815005808478687547861562003048086913240715001299557182673215741880793216537465901014178962072815263767262514499690114418294377476801356055 (-1874019869071328565429/500000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 534 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1815218801171371092308486215582401821375401279579645353569778175522016044879763602044833187514662817511268601051282840112752929945520403713731197241491618849241942709047422987168498684204822233788649514677214928808354567948290456244140956907729176 (-117432122254687034949/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1074938938417884142515146190556555888777599048533170535704083733814923534491788814297656160022669498310088195067140993038306695572383937477040188228006483917329290183083251819659456635491120397955718539705937300167606306489944377802788850702913816 (-1877656761985471751217/500000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 534 51 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2215736578371104698791899560680858160171736516420340111059181225200235068547666182638412138619345487493613967750528551378099520413987497203884162194721993798249425479730412012609365307354302530245866862755954780276840170682366661987061279478518041 (-1806625265245108874709/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1728782918940763815988630376977305127720911361329748993960322055078699318273408054829362072644187698464320810045516085629280594701473269105884908368900068915625051070182993142524019988651258418383413804289258359961691527690212657813690673060458783 (-92757204144646644567/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3134203420543685084000192309071028728135226688636760614413259293674384906443763826137657402003399902884788500828892294466420381929148925185998866420154192440553586862039520648432474117810323730790981886789909809201421442469496588680277038299750529 (-940570139294573622699/250000000000000000000:ℚ) true)))

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2536333800661370528741548533303312535520788284908778514702850251392675092906883328701140015143855118631950991333551746024719830255746702119838874586940972088669192631657136215990748216046055975035220686201456559811041219633857633780925910806655257 (-73844027127576338061/20000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 264797533090104125147385702322005421563968495609965319181550391757937161854820660845112603891016722098279012299710272023215638204738313838994343021001186634570713492460739968136154340735360200220428557233175910810518207420186725240598164015845653 (-469713136487899462311/125000000000000000000:ℚ) true)

private theorem packedTree72OK : packedTree72.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 534 51 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2642938681407036612061856133980049158813865501118773315622928944214013870014155275781272009405359012824435154182668111685531714357468873377045800802485002389366799024168502038679836233681402889999525159199451574774581099468854710929293714255933718 (-235274890878723347031/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2637880575708794755692030852079385466585031384166565220317845414075805491159744642203267725016806070795105515965293594864640660336407901371315971238086623845123243761553972476524397754069780909473667639951161735308872285589587889131857276726952065 (-4677206681839073319/1250000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2306722234387171803752861740427228732571447018455950248206208873006592465324641184306068983544901901216587507101467991777648809766363424334027693105918105484853034547731073597186030583813224570994053275200151057773871038822838454470994000302850346 (-1877799783988090433373/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1716380776752646682345011452844648361199712728820657656820012489058742267070290933387725933177027125301449305324623317215894714842067781427377262792109259073350600658432233718122284593075650421162439068512012312472228464147135984355738963087343747 (-1882083743629864951833/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2323378543736535182226010927934094050036665000696168895405466786009714465338067282670019451927882753056955787453892045101149571332171432989504525910475685022106794955879818487368002158276492384854770901121688166831484325442673818598957404624687402 (-939554842159386497451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1847304296838996660171050518493408086728549418930544718138279044466174652021081423420095108461326355319362570877380355730550721235081171389152110465052106377496076962436290046717073235953699234780397707847831871918389073924874709647480583258022189 (-470304448850531230389/125000000000000000000:ℚ) true)))

private theorem packedTree74OK : packedTree74.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2142124694429219751588961619645431129494480553540650880894267075366150373276874823813244530218665543120886443820872652489341289786093634748779580883860245558149313870720751527505668137082610562691359237540231595155758704191850534669905559358963989 (-375623365716198158283/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2772185716802145082120115942404369702712672685143765597403408286238086438769283324225935303289022019962357317113510706989994347780676089829395942652946117249721008862556220485539387025305785542533425265256313929950902306354064141862873158534762775 (-117453013327212896211/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1936261365745448420818117184948471942222629509509248736043943306996054081109064391022995285490709829941491771228056057154015158176003554601772969450520830955018996282916983962695131256351014942134643477033049221879892077223155973180799964195483927 (-188291171828947172091/50000000000000000000:ℚ) true)))

private theorem packedTree77OK : packedTree77.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2752522002708895699098774410052557989942342642422297699472898374512545784161777601222376158979012040205813162127132845071070785524200339370289404080631882264881734187563207544300328095499620871586055123015327443310543013654651884914599663204856084 (-93753150210093480003/25000000000000000000:ℚ) true)

private theorem packedTree79OK : packedTree79.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree78 packedTree79

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 1271160943358063811196200088739850680940346333133191772583345984183249793616735790436535869110608719067934011211836832569131066322463010484709704600895455455543625675136813806039551061886651597148615833977197816783527294142292908086205499401101592 (-94152436237850670753/25000000000000000000:ℚ) true)

private theorem packedTree81OK : packedTree81.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 2533366169581699155556843452468029518385477820240238850630007969160994009699420146055086596373266524949850806636155388977877228475884168890312328830650069955614553058411499266533050741190594599408788761788797616918331920299937258157646667196407938 (-469280615680334328837/125000000000000000000:ℚ) true)

private theorem packedTree82OK : packedTree82.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 534 51 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2712776104522872029902431145685796088528660366807637852011564802222707269945883720894285138575466194334869268377872479671056405236080096143224652870254718454635676258996918158889812490192905349977654584360775521367924867725379120766169526559830319 (-1879995190364547648117/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2616924647302930540866999476157669872585540271760415787063756956449084467928885460368676434253653626496850521094880481560350380228960021167646846292767724960989617250689350144983854808515426889971229551405643297614840059190443208182482145013538945 (-468481475138875120059/125000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 951699731932937443841825224769391782964038824627645230411672371869345685186593265876296904457594058616720340480056916120730797045689749244921317647129862713954817706494954325770709331988605839808313354566575498644383842202376931176437944965210415 (-1880481736382081634897/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2703501599713883257866329747508061420327927655812128488111965965630629319955025100640867239602696748210242630066616707783499450414084502464068446141942002821024374514014704479836171902511106669967429175768864267362768526514191890705246959678787887 (-375665775202855725057/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2913042234169661877168566631548951652031604231134137847212822203103443170607402365205095827720564903221181041755870328137971186302625868346294210594017078890853464938278411967928305408132011890198688851858698826715198891292432918875145859426881839 (-939145249211517031389/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1454611668998630474509006320827547160146841083247149119176317291045678995949957482452522027073015265988737304383061371144331285182945166897939659146446684909007039948760976869733807517787376944850219956507834367894589164297208797823289453579133057 (-469610697146795778177/125000000000000000000:ℚ) true)))

private theorem packedTree84OK : packedTree84.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree82 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree81 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 604210094871691185170241642359405975067840969460957452038668937159455695548736521710344256236955410638855439915634756830378937496891672128840499959677035321290466622140970440982175989463455066815653494061948612590871657318138174066859623379886209 (-930319384702341483051/250000000000000000000:ℚ) true)

private theorem packedTree88OK : packedTree88.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree87 packedTree88

private theorem packedTree89OK : packedTree89.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree80 packedTree89

private theorem packedTree90OK : packedTree90.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 534 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2608127061807480675944994872182497367336429631534807139243253541542351526603436752159782882400112025728350513680281675242328509479190652716896407942982467589170751276738967343521901454230439408190888949566947590289381884867425612137425811506364703 (-934470241683107559/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665011070781956055504763521694225363810572539234374793261466096754226066437323098692503007298137670906052216089627773316214532215248790952851254196141342959775332381166363778144800111631200263932351250239176165222777988928239239495187182876696705 (-94150985227078571409/25000000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 1893293957039608908426093325519887366015305422595329332540199874966013573261576769212437366126173290999570383140111827246528734654273562728518112739060750629931828741057272162666960666175615519697923851148228997852281249272656615815429647062900865 (-936378655428323431713/250000000000000000000:ℚ) true)

private theorem packedTree93OK : packedTree93.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1438160322952284491922010164289873173606892470696530989517095120904314312451165125724252778907205826988813576886216610802295691716510202270507577988788581284068762136838577508693072727004462909958210029508779445836740569754331980323980422260113687 (-941468641662420381063/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2136027211981253038411306715569420238516791767559007174494907697198420656860075540385445719882471204268997593284394290204191298775187787322920424296779255087565917807420112219857448863130877017052936852561375051772310262209783843599300662690062639 (-15036327297260294763/4000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 534 51 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2815426409912007539977931641740651083807972434654532684562890837849263381631030306321363647336069856077559152273169692769622638669232153382276871626506204712531894730256346674637450048982875601473638544179791927686664712386767371391590745551237399 (-47038052219757167673/12500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2718956338071828481955717687929939708057152901544469315261345159960497248570659542639621540853323733152942787340060311267417900620595995146708812783517644373189834463554916106287752121356181299216428605207129686986786299927303308905855027462381871 (-375114895026072686817/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1181731461257201277275811242494122900037387333244663298915451949438765719545555770838584952229057299145547786982389350208388813738458765670425595313762175328884028012757828165625505659134783930541948540578061274817591744431036006259700862033657985 (-1877749794535433397891/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1194230940827879306436205434526234556091705627930230569892708947102937925673117644920982616985400193067065621669042025658979027183441683524287281470578676045843381564884706563261006283160130702514311044721417963769435821810567798420327725514186881 (-744852399255344151/200000000000000000:ℚ) true)))

private theorem packedTree95OK : packedTree95.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 534 51 4 :=
  .leaf (decodeClippedLeaf 16 1727018135152150288657318849530885137502565976193165417219540007321056405198642999136124242177182768059905452026862448256970548057743438863238203152530665280710776563252411765203713265158453245550026695541963140660321791885625654430013022377599105 (-37573611679856699373/10000000000000000000:ℚ) true)

private theorem packedTree97OK : packedTree97.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree98 : ClippedChartTree 534 51 4 :=
  .split 2 true packedTree96 packedTree97

private theorem packedTree98OK : packedTree98.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree96OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree93 packedTree98

private theorem packedTree99OK : packedTree99.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 534 51 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2325689818192400839299162780024326417587982427737974980324926406269252902463191738894178977953742715090604603371435332021297150086918205142447373429182529858601024328172229957198873469216933066384560251397242989895728392861768058888649091439792404 (-93792069066647271867/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 586539882671490946017571743423936694467038705490266187287506272765695323073182828500146956150991924555805989315100938920266685134885376958560711855442454811266732857641738133843913667859702490620743338041243206629985804281412393249724803407659137 (-1869384000368443069269/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2281417041473598372886563888326414269243725118843065792563406885233274828400338096670567411611608399571098945107128615370161883902837033209942119195303916383186184734657224078660729195769724325451087199852071089817356248752568516466152389106262145 (-187788342275690739/50000000000000000:ℚ) true))

private theorem packedTree100OK : packedTree100.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree99 packedTree100

private theorem packedTree101OK : packedTree101.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 534 51 4 :=
  .split 2 false packedTree92 packedTree101

private theorem packedTree102OK : packedTree102.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 534 51 4 :=
  .split 1 true packedTree71 packedTree102

private theorem packedTree103OK : packedTree103.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree102OK⟩

private def packedTree104 : ClippedChartTree 534 51 4 :=
  .split 0 true packedTree58 packedTree103

private theorem packedTree104OK : packedTree104.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree103OK⟩

private def packedTree105 : ClippedChartTree 534 51 4 :=
  .split 0 false packedTree43 packedTree104

private theorem packedTree105OK : packedTree105.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree104OK⟩

private def packedTree106 : ClippedChartTree 534 51 4 :=
  .split 1 false packedTree30 packedTree105

private theorem packedTree106OK : packedTree106.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree105OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree106 from rfl]
  exact packedTree106OK

private theorem numeric310Collision198S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision198S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision198S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_198 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 198).1 (representativePattern 198).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 198 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision198S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 198).1 (representativePattern 198).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_198

#print axioms solution
