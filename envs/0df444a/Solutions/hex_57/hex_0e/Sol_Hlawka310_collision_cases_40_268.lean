-- Prove2me | solution 1 for Hlawka310.collision_cases_40_268
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:15:59.35216+00:00
-- url     : https://prove2.me/submissions/ab3f95e8-cc69-4ef2-9c51-e597c81c86eb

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

private def supportWords_packet1 : Array ℕ := #[666226149958590092161260458665798490649750726012318595766450912518295020383990835583451392582711351934465810670699956014382692241400086338670748016505366840901237789997895499916664001755076811234306245993076186966308695153545416258877773137730649878805735968064482337951506930603714910953108561666160392801173982623088592645558984064848285000265782401561284555557016476580548097386134306607979406889611917225065887,
  652497853650692602118372775910667219809012225694276579562652322149588422691208079365088112441585949670858011546019728121774642904515520152648925473317083382914479725964621257136474045922066853989660200966199990216927136994556725052455425895464287339299133544816505621928055632732277942868449857274878228879847418205093137979973157906107085175760758630145950936852976610348894131178617758567454439773668548171305090,
  75568775329044103714175300256623780862048523331968380248476244770364417446955049668996320825171401144109903269056148042986685910558460738169543402175393895924218146965638084088448558331501825425379259456902063172966559972229887163630463829799943000705756902332175496628161822800324842839527156811190460807134987422892204104681418420075605481160227059974508082978659561675007788763048019934974703656532988845400522,
  655103175991344461556148042868889108926777441518924532007455426088803815057377559602620350720836683063265346537853114314356549504775845388910862457034844377420671020034639510577721369966138000326233505675684150392583991856358328255440817765999646531052813062558366566137577254800677161441632949022088400566062170242469673218878330357598253087353096685199632921260390332345482844592189643394042743475070720214499814,
  18386023500013880461562233882347158856584470353003288866935820364429370367922298655910126904422985153091960128271019110340523834435140030114983280751209568705688319249315985361932813422659918938034992569823381864421997658534457557543749729042353473837638437429062163628400962878834763429834488458336742134949078767776942654729019172095815542617394004754624204972764286187688248324592163653296470992589347737889429,
  648764531280523639833625644480125453965563400529175897883889164047093501385061677239517059168219160223293696921388389167708602990015292681771712603708585789341339076135041749737219756429071595426387073098520145114516417264467196542734184578593449768512013843494506247894316118027922571327369385303340444487344725141441799408356103351869562746335446753729351789478372726180955787185841617430592708591509166627683320,
  2003543454172794112282780739182631346565375500982505044314825514258200421361742682317073793862781234670379997187483906008319172302563104697491633734778574354842285818788270623694350434811960716261763725218655626618381842177619994527339932743061678359250727304342548734928787428094044999951825330273004320433850853390191146753635602101170913580529091295106971790853100189309188585662191569197391264630031217870046,
  14018750986392754081672026665958487088151109306633674511498897139051407067159686082701631199368158843411853066327429846797603076565846231791853109041438887564641439975823788497147052799510503953503791444541106686344555748911354468675848053846306709505535852676849813177989257660198836644597348865218230028836173358525283660382552352553506809692624896644858449246185887644776327188363846215625959394717415577792014,
  9605271316601013230907271292236752154901495153240886430109865805356416258785666368838924332418944462941905317525014657024739089187325604169368072126755912437093311093893048198277705524339612058497682113945064520371143844104370915642070050359213758339152272716260208303232667686417266928177847527702018179411586484330289207698272273675626756906827112970701650791751734379452656069785938942960440029656658458454566,
  733615553606118624252243081238984612315652338766750759581299422216986453147458225308079401445477353782256315355189302223551025189699345170635086368172255521868531928543979948758023365899307945991652868526499318194017918567457396578279281010420570561240854781170106163985383207289917866371334670729830217364422279595822890826975970985249478030881868877617242977998643256699522430783428900730931485438144711492482270,
  159555592577754259456442509171788866245668321211471209683637783283811777538920020261918812330427991791107787289955578311021639422083344421909727329362647901107247444925584264953550977461576481198224261050910703636730638747978291534561025832631085009508510097734631757440571266268301428191935198944998531676018952505927032877183218849229160543699838418622414904834899139909654047321388926304888511550875965453700192,
  751486906346156152057259540750208859113278012974701299204898821682532900681888618729936809217873679657716605963404116433315178285161989383875516816265229066056103808499699361768343155765755628054121563429419459707943343103562928215310796267479312561893877353278566377659976350601105663880044663810883451419021892055199846341493673809203319298581206298167356967104569015201194792136522359853604279273577342879429921,
  50883182643683761421528379240149559269281262918829920486095551689078443835990004218490233901506208237172501134664238931610761645699947373100963150771335133481993405278034903871344221941269341392720258045539163476604762153775961289588]

private def model_packet1 : ClippedChartReplay 64 201 32 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 810846157868665885814910289048416715871923183041701920526853990855043526237936368598700012172952189494993104342034404754599268980192938646305596289320426665644751016270699483798168098559764987061824027378156845750931905609014479131612383618027776 (-9365086511488568643/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1322384109292819072358699759847725133975799838965865326676690005564776996522513622340210646929893859686138560763681577366423183771387779142114160434872818478337892763886108667803893226704147521099288140643704792484074340393477900037140311746904194 (-938894598444682843107/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 788634480854115509363747706559998467210793958048372231492231326346403259916427204733069620028462414950108718006705191397150808980452117129793841325949199332399730025703838164528603134854036631899916850260632403405369492417301432225289730393014533 (-373818914404895329557/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 706286690550285239353705455032783406526324413203940616105054528190372953673857688720795108890292047322395106413048838126652241541002091257570625520648297580603267437235292840580323883963147892305545777926311459932967162598198591230307627848368390 (-58712125754639577861/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 11 270416285344722876865485867222165435809806080294713174016798983712891540724565758248189206884832242935834918828174452790562601682787569170034515465763321513091622928646 (-877771993437395751159/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3141693189614623174294247716302796538606287158403890887405128158795612580938601946074363606839757752792632895686466425180221835946479040876826609247277380993529712007459283999056557845619937099733877408957069508952227732230165403522922124187287681 (-91781983498554741/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2840814640442815483785789154404636052797903007067022856131737844584263278281788101128908634237359800702147711993698891986647774982851106795435228157313751184303845930849883234007762633442789121520396752683418134722139193414185688816444153547096330 (-1882525337994881097/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330277006720702044808198440418476365840365232161308063541487805005281027212972613019815461613552923511219550565731567876822291710787699442305662705481612398883581384302209333765566385023356713351491370769951319929159047310890517096370593065087238 (-1869148031186463304287/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 831299667015172697585985713531780221130022135779746669948506063732006885511910683164629013375873453244920908472159136269908853810033669336784516430173321801817369074560133119096661645733447869152562630017485824138502496678937991471230519798071558 (-433482297411259744539/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3224720804827430897370183025610270217785285669725775214818896905356061020604680979749610279680961895142825458344179139361509887007588523908916952546320095185636284306657837979723061924556766731624041351552609457095740916574621618588237307231879297 (-92853190243392472401/25000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3097329248635996177641208910418464646718696559595063161037733796113143516761639111349874815237547968420429437283681704037617135844801243442466328157889432264833421879654244133081806419610778076582456340949601246618084332268806504911102277423300736 (-460682261405774487/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2846115477494572299545582385561457484623349070714476193945718485344210631903306268193701386898632150276640486188368659790042575182804170533002237490947423842742763304727238583789318715447454482094171867718886340432000233374863115448789797171667209 (-18821843866566202269/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1605698691697519432289992601080102494575314946384546413090319346099328803714045931008615564939686745715974049621647753177731718427692693512627656775974375474640933553709652404306661596444451396690431392445427440134888342098126269572466370485846281 (-1862199120764303776437/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1413703218124393455654287170487731983352940183508729245931744160638419908497264970981272565983218627836066952455311206471414881735992061917645419626459040219507519506545030532026874140188178193071304411114282081129926556496032619874955904045072512 (-215503404502630602579/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3212530007440518059170364022183219883008096009821846545531244622698808351693915165114593584438486242882435981806882983857197869797117185429295436339222479282577063085415592795830034442919838753938995059470336596418709288404942533060413115271643404 (-1862367648355658259/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 11 2365475508554104481539658290561790273246718355678244681139852719373736495835788728873543830260530433631563151202449298644985768725024709448635600613173889755108173840655 (-469106834562137309691/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3023168738178487149749460805362004394477562347649011929178535077198285304837507622901698549207371606463261069722483901332996565008289588115747693912842019004430260069773527063721866383899872775328871733036715802979821848793937351326688989593633039 (-469155242503815453/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3028247707468762985434017399751398243786238486890935145509503254466701075803288124548244012534395501410951483366919313757037414558611668063745661499286061965534478745621618865816849597121543340712334249737353580145074688380463664836825143354229008 (-938226107873321019/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 41333324419678941011763692734038434721561260051791077759810614809880399080761897889479276783021955327054679182697276621457115094659992768260820639121544217468187083024 (-234690231410838228651/62500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2897293087346346886299826527907493638712960802416607354696921375982389639147499965585624762238112190775763630987872382417681604563303865999793561936502723851550343037613803121130045119435507939669548157567724762430531928118458972861731979192647953 (-1872550468778955400413/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2928272135415947887718206588273771251100887073719014796244304815729051784736348378037086504055941763276143526839636131269688477803492397222676796210723488453457739289172261178772999695575403700761564698940721616516684309145089214342560870620365073 (-932567360334066920097/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2903304510733038997922984217014895857228069177408958764263907030676433402630216728770615982545662534302301801205537661727530788353692219617947417586844620503188410739729655370365966689441690865909614640737689958266920336981744855629134179791175952 (-93117109948622883201/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896759958754893194658423475261334156082007237964283064692898872247669833046603641463852658946106016492609754735031439610551066036218380506934880430020551987578110533751871900663293858897803180559999611686675895513785836073726690686952444563218704 (-58726671717909099813/15625000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2889855724701342636753121419398625776694274041844006129804946491170576774238042636460924056299507350741379016554018319170112735824435110778673916961280299977378594331161312196465125732734384018588531960138077763618269903447692255027681709799670034 (-93713726974179751893/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2915397423751831554574110692912837135564916003184174454642040715578633403662681371464539809086177308506118899520278240730816646124286243675216554513033946671987857599247373421443289527447784801267546381887222122626454912574268572062220888330633490 (-372715357584368259/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2942088886447228171268346097636346766978903760896511613047129617007252444563357719023102571599341603234503390811908680887103474992818247091465160152471034549361210265951952180036244363146166266098856596405072144111064287953283431813660607718842498 (-466542577553540739/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905237114900525164647119220663420789274844316696697963377669802086760255223568180363618695426027710099867121708965547742230539815254487909006715231717935289616527446943553721167591932358765798189670278031382064056541988672367353172038245183009044 (-937408341627229294299/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2632412699686108677820353111770503747597422082084863172641117756560767347126074883190863843753953084913368591867396294186852876839838845181477826438695493770673774144007154094598352513012110130600036656631862076358673851442383708319020254062608658 (-1882221871098079617081/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2748939455673242662957651827366431091733979042975880833314747173463788028690057275897925414331790705941316784218596725268170101883918764264574993864618812462221502380687901957171471244027939206745091242716021001621793813412975847561584478900879636 (-464375117308209531/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 14 130987124738576335533554633625415064996149833605866193461914786986885744268978113366877394793639325020504662724569508765308757367179244888031831025051887037554237293814232734016650444848184173854498373306670020669716 (-466105731649557288633/125000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1804200298025007973802212181198600836381853378363006176553986056662586104419685769009910490088554327518849716467526830138104280712909711299128205011020098286149128296756438429657523428551329542648857673310210645437671630753322856904579433529393282 (-465721586130765591543/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2748978864680419495184543710018537203695718773049964262813591654208474758412676347807246849974987335775325026440397439435537130927380547854893848262010820845013761284194122639686152425081257924949088816333732338611241730357180574833031402121707650 (-1840666210896739727337/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3264539816749834049721476249986720281072951472861745886248600131277870808539312964662955164663225555838671934940488311829503980075176307789532602039170442465517652616783777051086108559807372218382933605547232222595768068593210146934083332187570306 (-117499683950413630671/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2570325723330446360258389308302870935865030022139759242355410647323393598860321474647094146509822723434196961569819134357940200247417818641758271359188120072187591887823946537231286017141927974739034709110004161241157372603626513351228134807318809 (-470182730553620851473/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2638345930184802294947022370671639543847557076930527994119438324104665603783322307758445459409301312138597218688087249752969358776666040829881633522348958428572112651847469387943406552069237969476793069745116183123347560810023153788552152459436162 (-93272188873844358507/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2972060751774288353356339288276183088902058298602156436940098481438616279639473634175283487519164040317730625541025349957058234341859615159073499333526977745625866143169618513773377765430003130774958693276376473221480656770795749513762959532363905 (-11679495655267623699/3125000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2930465052615630575393890053197367718628235671241114603142927040902334090635586521073346215493922157211419659076182427524056683100815669420834839526112755810458440661042348172746850073693530815794218647192837797581110988231326213315145769220075649 (-466072839833127507237/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2751087025165396046481143539043826523414709740547859565193865111877704845128801024855412480567302103143025646974994517161261864405185119752024028943051949724139307986444146373864241039901152192176078464836447339193519392913126434451291820707909899 (-184388743824087925677/50000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3261976954983784355515128176810596255406752108657295344433760047719498669211911072581179716551109548152462516133608206270585380229095255047906110770426915207030722343198182796310708017226206248275046001796436459427482467108697264202436890817179779 (-1878519026720670719793/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2589619857514366228289826033522536846237171741402252943600083608156987931780698050733374533247863656264951278676704347132560002050454933259890671545610378488239342881737658874372887659243761320280802644483408195916846306978774211530347661510701330 (-1877254542285194839791/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2700507348670344144836966892305651833324635395484021911983000745687057297863244986428645912584195295646815494986244477370943149311457275629943363377929818706964874326443962763735900964027208032809435938642181903058820658754600380751081470041825409 (-235115924865936579327/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2805623699381595924665371797472113492001516610450718551968088221102290286643097993083019545095309146944496727918276620782359857560539386541540733079663685456411070837208128633259142886105731312452191246518231319178246723135965361979478367635996957 (-1831667770939170760683/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 13 22401897678489282348999089943709056041597080713157341820934577629191657807656556124984891383049745502248916673349494031537707524569841113458453663496463484316872039230005450064052847925579179794268447 (-186388922598016949469/50000000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤201) (j : Fin n) :
    Fin 201 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough201 : ∀ j : Fin 9,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h201 : j.val<201
  · let offset : Fin 9 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough201 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 810846157868665885814910289048416715871923183041701920526853990855043526237936368598700012172952189494993104342034404754599268980192938646305596289320426665644751016270699483798168098559764987061824027378156845750931905609014479131612383618027776 (-9365086511488568643/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1322384109292819072358699759847725133975799838965865326676690005564776996522513622340210646929893859686138560763681577366423183771387779142114160434872818478337892763886108667803893226704147521099288140643704792484074340393477900037140311746904194 (-938894598444682843107/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 788634480854115509363747706559998467210793958048372231492231326346403259916427204733069620028462414950108718006705191397150808980452117129793841325949199332399730025703838164528603134854036631899916850260632403405369492417301432225289730393014533 (-373818914404895329557/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 706286690550285239353705455032783406526324413203940616105054528190372953673857688720795108890292047322395106413048838126652241541002091257570625520648297580603267437235292840580323883963147892305545777926311459932967162598198591230307627848368390 (-58712125754639577861/15625000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 11 270416285344722876865485867222165435809806080294713174016798983712891540724565758248189206884832242935834918828174452790562601682787569170034515465763321513091622928646 (-877771993437395751159/250000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 201 32 4 :=
  .split 2 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 201 32 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3141693189614623174294247716302796538606287158403890887405128158795612580938601946074363606839757752792632895686466425180221835946479040876826609247277380993529712007459283999056557845619937099733877408957069508952227732230165403522922124187287681 (-91781983498554741/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2840814640442815483785789154404636052797903007067022856131737844584263278281788101128908634237359800702147711993698891986647774982851106795435228157313751184303845930849883234007762633442789121520396752683418134722139193414185688816444153547096330 (-1882525337994881097/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330277006720702044808198440418476365840365232161308063541487805005281027212972613019815461613552923511219550565731567876822291710787699442305662705481612398883581384302209333765566385023356713351491370769951319929159047310890517096370593065087238 (-1869148031186463304287/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 831299667015172697585985713531780221130022135779746669948506063732006885511910683164629013375873453244920908472159136269908853810033669336784516430173321801817369074560133119096661645733447869152562630017485824138502496678937991471230519798071558 (-433482297411259744539/125000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 16 3224720804827430897370183025610270217785285669725775214818896905356061020604680979749610279680961895142825458344179139361509887007588523908916952546320095185636284306657837979723061924556766731624041351552609457095740916574621618588237307231879297 (-92853190243392472401/25000000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 false packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 false packedTree2_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 201 32 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3097329248635996177641208910418464646718696559595063161037733796113143516761639111349874815237547968420429437283681704037617135844801243442466328157889432264833421879654244133081806419610778076582456340949601246618084332268806504911102277423300736 (-460682261405774487/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2846115477494572299545582385561457484623349070714476193945718485344210631903306268193701386898632150276640486188368659790042575182804170533002237490947423842742763304727238583789318715447454482094171867718886340432000233374863115448789797171667209 (-18821843866566202269/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1605698691697519432289992601080102494575314946384546413090319346099328803714045931008615564939686745715974049621647753177731718427692693512627656775974375474640933553709652404306661596444451396690431392445427440134888342098126269572466370485846281 (-1862199120764303776437/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1413703218124393455654287170487731983352940183508729245931744160638419908497264970981272565983218627836066952455311206471414881735992061917645419626459040219507519506545030532026874140188178193071304411114282081129926556496032619874955904045072512 (-215503404502630602579/62500000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 16 3212530007440518059170364022183219883008096009821846545531244622698808351693915165114593584438486242882435981806882983857197869797117185429295436339222479282577063085415592795830034442919838753938995059470336596418709288404942533060413115271643404 (-1862367648355658259/500000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 11 2365475508554104481539658290561790273246718355678244681139852719373736495835788728873543830260530433631563151202449298644985768725024709448635600613173889755108173840655 (-469106834562137309691/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3023168738178487149749460805362004394477562347649011929178535077198285304837507622901698549207371606463261069722483901332996565008289588115747693912842019004430260069773527063721866383899872775328871733036715802979821848793937351326688989593633039 (-469155242503815453/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3028247707468762985434017399751398243786238486890935145509503254466701075803288124548244012534395501410951483366919313757037414558611668063745661499286061965534478745621618865816849597121543340712334249737353580145074688380463664836825143354229008 (-938226107873321019/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 41333324419678941011763692734038434721561260051791077759810614809880399080761897889479276783021955327054679182697276621457115094659992768260820639121544217468187083024 (-234690231410838228651/62500000000000000000:ℚ) true)))

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2897293087346346886299826527907493638712960802416607354696921375982389639147499965585624762238112190775763630987872382417681604563303865999793561936502723851550343037613803121130045119435507939669548157567724762430531928118458972861731979192647953 (-1872550468778955400413/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2928272135415947887718206588273771251100887073719014796244304815729051784736348378037086504055941763276143526839636131269688477803492397222676796210723488453457739289172261178772999695575403700761564698940721616516684309145089214342560870620365073 (-932567360334066920097/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2903304510733038997922984217014895857228069177408958764263907030676433402630216728770615982545662534302301801205537661727530788353692219617947417586844620503188410739729655370365966689441690865909614640737689958266920336981744855629134179791175952 (-93117109948622883201/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896759958754893194658423475261334156082007237964283064692898872247669833046603641463852658946106016492609754735031439610551066036218380506934880430020551987578110533751871900663293858897803180559999611686675895513785836073726690686952444563218704 (-58726671717909099813/15625000000000000000:ℚ) true)))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2889855724701342636753121419398625776694274041844006129804946491170576774238042636460924056299507350741379016554018319170112735824435110778673916961280299977378594331161312196465125732734384018588531960138077763618269903447692255027681709799670034 (-93713726974179751893/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2915397423751831554574110692912837135564916003184174454642040715578633403662681371464539809086177308506118899520278240730816646124286243675216554513033946671987857599247373421443289527447784801267546381887222122626454912574268572062220888330633490 (-372715357584368259/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2942088886447228171268346097636346766978903760896511613047129617007252444563357719023102571599341603234503390811908680887103474992818247091465160152471034549361210265951952180036244363146166266098856596405072144111064287953283431813660607718842498 (-466542577553540739/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905237114900525164647119220663420789274844316696697963377669802086760255223568180363618695426027710099867121708965547742230539815254487909006715231717935289616527446943553721167591932358765798189670278031382064056541988672367353172038245183009044 (-937408341627229294299/250000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2632412699686108677820353111770503747597422082084863172641117756560767347126074883190863843753953084913368591867396294186852876839838845181477826438695493770673774144007154094598352513012110130600036656631862076358673851442383708319020254062608658 (-1882221871098079617081/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2748939455673242662957651827366431091733979042975880833314747173463788028690057275897925414331790705941316784218596725268170101883918764264574993864618812462221502380687901957171471244027939206745091242716021001621793813412975847561584478900879636 (-464375117308209531/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 14 130987124738576335533554633625415064996149833605866193461914786986885744268978113366877394793639325020504662724569508765308757367179244888031831025051887037554237293814232734016650444848184173854498373306670020669716 (-466105731649557288633/125000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 true packedTree12_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 false packedTree9_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false packedTree6_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 16 1804200298025007973802212181198600836381853378363006176553986056662586104419685769009910490088554327518849716467526830138104280712909711299128205011020098286149128296756438429657523428551329542648857673310210645437671630753322856904579433529393282 (-465721586130765591543/125000000000000000000:ℚ) true)

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 16 2748978864680419495184543710018537203695718773049964262813591654208474758412676347807246849974987335775325026440397439435537130927380547854893848262010820845013761284194122639686152425081257924949088816333732338611241730357180574833031402121707650 (-1840666210896739727337/500000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3264539816749834049721476249986720281072951472861745886248600131277870808539312964662955164663225555838671934940488311829503980075176307789532602039170442465517652616783777051086108559807372218382933605547232222595768068593210146934083332187570306 (-117499683950413630671/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2570325723330446360258389308302870935865030022139759242355410647323393598860321474647094146509822723434196961569819134357940200247417818641758271359188120072187591887823946537231286017141927974739034709110004161241157372603626513351228134807318809 (-470182730553620851473/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2638345930184802294947022370671639543847557076930527994119438324104665603783322307758445459409301312138597218688087249752969358776666040829881633522348958428572112651847469387943406552069237969476793069745116183123347560810023153788552152459436162 (-93272188873844358507/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2972060751774288353356339288276183088902058298602156436940098481438616279639473634175283487519164040317730625541025349957058234341859615159073499333526977745625866143169618513773377765430003130774958693276376473221480656770795749513762959532363905 (-11679495655267623699/3125000000000000000:ℚ) true))

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 false packedTree19_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 true packedTree18_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 16 2930465052615630575393890053197367718628235671241114603142927040902334090635586521073346215493922157211419659076182427524056683100815669420834839526112755810458440661042348172746850073693530815794218647192837797581110988231326213315145769220075649 (-466072839833127507237/125000000000000000000:ℚ) true)

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 16 2751087025165396046481143539043826523414709740547859565193865111877704845128801024855412480567302103143025646974994517161261864405185119752024028943051949724139307986444146373864241039901152192176078464836447339193519392913126434451291820707909899 (-184388743824087925677/50000000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3261976954983784355515128176810596255406752108657295344433760047719498669211911072581179716551109548152462516133608206270585380229095255047906110770426915207030722343198182796310708017226206248275046001796436459427482467108697264202436890817179779 (-1878519026720670719793/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2589619857514366228289826033522536846237171741402252943600083608156987931780698050733374533247863656264951278676704347132560002050454933259890671545610378488239342881737658874372887659243761320280802644483408195916846306978774211530347661510701330 (-1877254542285194839791/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2700507348670344144836966892305651833324635395484021911983000745687057297863244986428645912584195295646815494986244477370943149311457275629943363377929818706964874326443962763735900964027208032809435938642181903058820658754600380751081470041825409 (-235115924865936579327/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2805623699381595924665371797472113492001516610450718551968088221102290286643097993083019545095309146944496727918276620782359857560539386541540733079663685456411070837208128633259142886105731312452191246518231319178246723135965361979478367635996957 (-1831667770939170760683/500000000000000000000:ℚ) true))

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 false packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 201 32 4 :=
  .leaf (decodeClippedLeaf 13 22401897678489282348999089943709056041597080713157341820934577629191657807656556124984891383049745502248916673349494031537707524569841113458453663496463484316872039230005450064052847925579179794268447 (-186388922598016949469/50000000000000000000:ℚ) true)

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 true packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31_packet1 : ClippedChartTree 201 32 4 :=
  .split 0 false packedTree25_packet1 packedTree30_packet1

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree30OK_packet1⟩

private def packedTree32_packet1 : ClippedChartTree 201 32 4 :=
  .split 1 true packedTree24_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree31OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree32_packet1 from rfl]
  exact packedTree32OK_packet1

private theorem numeric310Collision40S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision40S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision40S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_40 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 40).1 (representativePattern 40).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 40 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision40S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet0 : Array ℕ := #[840086856181657567881212734115182269597017524906297269723360171558855850776321223045494888886935201296868121150903864748568798931725998572982271203160778697842466657081329710841962509705929682500418057503190360926683836788269608836713671705701239843725190003458947764307209091118863817605458708002755078889756550073271097488600722211570270364699072974551582823411482350448068072330990947209369556045155515412541570,
  884004607575558504073625600555340114884884280071319430998795818652200964875926394058108761597988264381929249709020298785478885418274799825116757253375606897869984536451129864789101349060045072177782405940699948040948437382355413256535579749087714805919719511622050647213661082281703376719310023530428577701063473114663974886096882693765336516117803542349820846267669250423594343878411559931312018128619648104113402,
  733288441943439653151904797728003557394593633461966783214533196290227850143727179854472353959002374824640204528555684046856070397268580051045176048748753193724875536007352234526549079300671789326458267503486255481351945277338730287544309864699644974161473003085888282442025084275005467398186592571214509495400452078999741260409210040268321319109499330463105380797270333890191250587454225207592863239093299031366813,
  804509306258237876582557325217718728038271646341972397166097806602635966642299430857854662008598338657157236157626136764933185280256226256692010449034559715662369223107839046203663363215995878772910435093924628333289013036517109122536680897217901783149450953715845575284724826700835984783713104904084079712351476536707738925454124648086813625236812666714898195168290862851304554809604747394019418460723098143764711,
  832661546463060516313535112975618452155555496619536950614082747728568477399913640658859206520186300488730054282973945013531696166885033380127923292388167543583139420226493510101844109305120526998955619847560898029450141981236914302261847551812379233028717577552575552425542533686576330240017248381168292453362110392261216265136387368957065269881909552580441844771366935326523028952151458850860062667113833370680952,
  954560571292812176718784699910619796286370109811939529147654768839124314777840080464023890323759925292849384117321541710685323560340749988335811836449097242885796792220096505983367878510748329239689977564942826916733349283463283733462051203046934149171572780804419600348203598223684718879647760614081556279170297493883226320720653772199578174997429662908056188422109703560937900568816071356953750501229154316531152,
  1033778004717909351997076311130628459027881253813865782950858688251531800963900104981013246102200275608778831052595175883416421664684371069102760210834760022197390687513871471100784970021772922503209520948349487149108640482012667553622310053062539907925428681020041345057712389483570461954660839698339744278809627785720971071953147917840006573615504529651237983929209894058467369188617594964052061533305669743844624,
  881371735739775495807269281949929712808612380311905958322888897122729472380811568899724709085988797799193032070280163775923415563722387047581141948919618755868616520654114219491291230328354130613598510647868225115239472886815770916993052233509082437492345712910529930443526391930622860479658339293058433582365770283888275382223095610372969222579072081133730592343045733328408391552568640057570306742184307571882397,
  810094488219818147074595510766369747943248546444291496945166068589497295196189440596066079875310452937935009906167864577111003453288946390989323103840760985387492299583799954463762714390770769494447846939860006107718960669960665666564624674981522757780251768140530466682966919793108919488352768483858448467116296028403658115253108765472425049971809545479518261445479455206845148773872306999834640365236717415229763,
  943406595536869924960055283071863100540245743632572531592557009443788766256146749630012583877113707013527081156348198565319769189251040679509216842943781861583448838561180149497954377441006837872271162523201011766931695959305321197988311311723535624216322957754129481511133457017844747914631858151234073496953873662998993163090915098462251844471508446432406486654486365693346892841645775532712003644612289537143767,
  949245912545054464632459960098410407051478282487667379319966524272267594544275955265418413291460699053647934105698901467265795787553989870758032287511075391938312557595907261153751216163145379470487561079914499322771459410785255799690199673316922289818024072401784812521675930834961770374894893789216624667612886458015153717658645741232388374406353735249818843208005481484595419604187207582898297492889375508442752,
  808360977487747700326798171865655862061494840597320895946515102429532032305647639996260273218753315594328276699735660657998092955552039949378686547780944720290264267487659664487931275786254098175325148443649652938976747459259019226394802707571934291808895860245763225069723834748525959589961896292231522867706170220884715255360144670285783268138655015629771014424318518530237117965534188278459658092079820198374117,
  630238930296980994739841094711617035453938053985821247623380367968990504908266642815759059002277100645132362418893820178525424625597800528551326735391866481830632705320657725548069971767325366131068690106668323646234985063591840634774521559001794559480924081533037075367046777904248140860875173200955838328537685813257299053165153685648770068080823019180218257023929812783759419134799555938535174719273166909401607,
  634288435279704571781930632217964385849865473665967908022684338122614787720645563325997055760147902985587427061292589766781294760964732466980400250907003853334147653355876797289724207699174446841070917604516368357261888936966052791463821296476773829381718700296321318289815242443579240299198712245307586316942660779432679256906289572893541999072794143907199270354519567842806404949538530300736301906499800136204924,
  945102641478391046881224408156161051826907146313085494906318514056173585624470980410164663670059195796324513279331636270654049870261094948717384004179420208813966089994402562138620531675882097579870553697000641024973892478682218543141311892375427476344149258815282436962851685308718268239571531550213709645206151706679908280756934264840563008063973435660088152340139937390657788478546599099468841306381158411255899,
  927207849232371987780311506519699720087585185010979090204769840387254084096682872453004957161388170710563398926925412023372893516985810840695258753318677064978866358928811395027063944738028531894226777899445420667510899162732043931976889160256484120383917208518184167847770750016980498451199493712107537721551305458673195628335588733427161629935923907848924364473570633167264491782516276774928592542785461237731639]

private def model_packet0 : ClippedChartReplay 64 256 26 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2198207123788073215378767424105540321384560139486982224698795567267125916086252471150596507993309239377075001063062339005396917256369201247542988226256599409659258072508882256341934175918153117236119051483800531131376444367962862785116393957744896 (-374297732457949828689/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2655935240616140890039513497515149269096504595518916025785938157719427160300455442100156049150964211662810818230688872786140637415011813785979998796219861780540080227325454413857325337908097586272794233818095183623895661985970108630107757629239425 (-90765189467225467641/25000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230206210434935077323656994327704603511331380286766097973500148757062760386912149550188659406990486197965029194247466972174612495434754413215874936225612274024620933550397066648557906435499296359087272843259726081980302265285337958321870757036162 (-74408909524742727/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2422286634400667639614986623668072517444708146764462381955226223468270220719328682685458541650836261127947394587281680207666149330604608730382448021678785423419453928081933420634280709368748991772566613678292345649893135505261352449806194110845058 (-94074513695445370629/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3129845742877140994725740564784830262480434913363579441888685973300859986522254823973115646287790416386396926517556812751463038897678188957161700558597809266395722396910956774995310016083455102136311437115355520359457257242597095856393077840031873 (-225303349422476397/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3170808996494998511470571094181040944729879421334292180619168265840870055191334340643289384168964579771610522218953410407766243765982086611960214537683264467844853208293537662838313950670237140032184142442183660302423044638335692047608380496183553 (-456504214553647017393/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2776997887374310919952193874277175284253811338057690787426049898935069034359625151920047936571047190890063392135762196830827394431727538840414185423283009066982474867500244689791537149421429202121289256301761352817653804547372122670040527895691527 (-186412728537994050693/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2611363549312840360667326204025950543792499364328291271187549428624067524947828607655435915794989202488221621638313863109648884797933723573690580055229609738167220501687947150118551493072790700300069598531479324444218900919219081576659919420731521 (-467096894457254700831/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3137748095341113950780157734841429247929728055083067609547704544508749381988029018697733541206759882556550044052875573877190747147436282189863823400227767377332533950176561779959562112742190223627217553414716945627833675075675323418992680590696577 (-234530912534288803899/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2923994499969530151517880808270728401285119235845432498876358215100355633247374311983432961583657221088425795676037662298257136107029926186817249020049968153562404378678969758794503882082475418514305380487548672197799700177381816726241273445789953 (-374754069277353949227/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3176157707806629222618653525414721311607409915758621244329435610254774281708740541070658482040963759127503433450291258915476871400625756293290241123003918110660175380036731402511189843845057917856979608559773036297664070667807161843068083663438086 (-939412563883031434851/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2685636165763001572905299448084201051693992415811353072315540227971554636314827309317885918865532729027246588118639819586132561738881847520825829016017544201862660559939309199894178232108944900656179156350949859911021486037948862014958630399279368 (-234972120853944885339/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3245946735723963711705140476679416055861801780685567859231601231483437434583792991406994663703505480570334710176961781595914870508282446577260516696427134532427950490071911438287273206230788181935334519140185697726841615910515087792179792171663623 (-467321860525857786507/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3245718746933608265761955957847191841155744231197235247713354443673963464630170862348885855448242624139599903140492502107919809461454007205527085443924786306427569537318766217539115513177505559469609154622995693540087990073061201132544371040616712 (-233644521496815985731/62500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2958476469605560138305798731502887974475546556816929466945360958330632596226029647357159896148232322864936119625945611771922063996351345506394760722980223861248424823090763339852461409640381725879729231149197946317637411138353996294999849910690051 (-937365452205797526177/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3059241133444484545061175911862030431249134354462693315714697182078490196576327363137172505081158847042865432541067788779638238780772622630853334373513447609349943143555791401230510891420687041286371858501806671892283037031383822995885065795125507 (-465389258411022404967/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263106245740627039457893543267177459570704861992840283429184573169529083617846709034589902733331806890754208596379563220623211112420371237331916703625723041834809118577710196287533389299683202493154764250939325928354323119583632305900615697858819 (-939584678285082236973/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264292605324120792208710234850658965255793566313235934401700444101952407920216175234799065132616765181157277941375880466796853366145694333522494212243576266073860112753347591603846250216843223264378229460040282722224226918024251698628266219405442 (-187985255163328591797/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3141170063044818166037705663032908030388589058908190625065206862237051977176991422304169977730323231945592958974939907382977062051019103242158318303909069147340400678794807019359348069436329813595050246867253498171781307752663089804231701683106055 (-933026082676862534103/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2926438431446905698102859221029522476741459734554772165078614780133174418913106026327948718081626100356842485211092943795642192206262950425727811844876963100154788522280355608448652228428732686109143773611285858048545634117492905435619335444639875 (-1876940329544129360703/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2890023466939419062263147774927437092797646153830966694956074858729323970924019886529445928820372798529824243444399987283187212280697336036369067173982941999607293582604094602868255937374839564139594052981903354617207852568087480958657797574267147 (-941338877899736089617/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2830354635599068548344323593839385352261540099476013431337191165881725519955283516758931350959314711491094416101947940879574867260135926870768704962266478868502783925065190481808266419956902189505936290280894379745853392980764657709821092863738119 (-469606561976862487101/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2929785774692211245200263850062632708350605176067513270972858482726865145351104473469669365743407207166432987980725248398241351376318434681966064563990453570231014944777457934039253687109340145748626193130836143177466833550066996924664042146111618 (-1864292823814803500427/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2404645099871915360464265466300253359222913202923890007969782239552812831475612169041977737232737965785185088862410746634455695584245615256311198326822029256475316379494004892767686355644019027965974668355895860529349649730757658338382558476148999 (-939220173182895825531/250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250152116982738002584107304926902443505979923419469003689413358612945746754876121311598112991869400585659415287749407410542643729566641571631198547806107520499849649209339242184119644166178308238154165652009535898720129434631818788439185715790088 (-233963663863673140497/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2716243966919665879657120761945187089373696186803899067726142888965660796720892289039180200503934522236050863960111666562166484480877444614881164625582307790688841151569999112356792019750973707582570291641440837348616324920180602204824903072870664 (-373234332466394208957/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2598215423010044106677036663432087913427850290976826991580965234729142757607103462550970747051109135345910148538479372739737152768945397347625133861875827044299966500180298007663105922859344164644363612372214127934120635652845728250269537871212808 (-470709386136510367017/125000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3258802615456693420068400600219557437177002789780132714990393330200172921283164638603049364774405813721360903382398031774464712523208729969686097126846374044725402932763599230910897265973254475165138228188580148201724528439087586827708980721549441 (-469172745479101803633/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3241265893779807792812458973179036924177710197674703997459226361468567189336044910253485177554611978321577312922620597531858982170699216399146473940116485007635505147576397443373457452825205176148074538178938615470126949106929011669128758424359041 (-933295911118461375183/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3249456325304825813076584819843192869302805756398670532643466161632616129166497867693664434648769463882675015295421072759839770027734744622653570749189712040299385661478723575516803161137566161820640035829603108819923667396099476090596854488670337 (-935654282252407712529/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3174647194162130976543738963558662631034432273875403972619073504331023859640932161837224754474306330010380283275913061329556250299918817320087101649774087620399528077636721469983812004387052333025749417749997739468871458235338379728707610290356353 (-470184383149024558239/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159035951142914581058154428752408543556729189638260604173201743789061147839385191252439940274808609125687777377445292278068990936008673258683499238838035066112200273651088059841986902223025747753180887990546432855833209868428010260814548948951299 (-935854948725749057403/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3249523838950958685374339989093798759245881058029885948224497126342804704890921193822911986272761050870119946393233921799482838243421649732003731405168208064509178787801838238985670605248862914287656072768321430306478539356700405804492140071522434 (-233918436619086135279/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3057291416443082918344874408934761689245819765087987430508371166725733694115551780454134143160406468710265554877406540147495240654376960714034556585439480454763344417722668092382032475960345334913959573692377139956741606225109848328290227769970818 (-234244951369015713447/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2401376053702333467152485545505299409614054432595512545973055137704214846284077927032423287124442083417851783199740469239705045797564994451553878315745021241508229614331829297287957710714250944106384572423461767279334396974163374394400763975381122 (-467400979028654587407/125000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3152448462472475990017912994280390355816403752269230715593844309786034423893939358310898353303609088957323894702222278095855575177548364963717939138480758973674670534742272916225155005017541716435935601411294159576860182568890946726764780559966471 (-925145183545462651287/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226561046576248275825224610909591264145948672681390564620755457243203290931141548939279088367842312349697313516283055441152591859595404030869817743692931470745914380654973713569138565097650989504196258927312708765764696883780963168746318156812418 (-467223826744719434091/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2261757494889369992421942594059268713395358231956075279211948926038962539784808954496788521787474868266053682200905159876804637713600091823010460455985983004816321891123973911477535784874806652653846268562297766277218806452271525569523257867677959 (-1879523719533027066051/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2597032241152178826555843769504595577052760489763057124319296166583429580675962119490567712754065654979074098923646199516725826981648349395578743428542475779022915494500280895673857094694083763480920462866455363775945531665033438224481418665799943 (-93311329443194327787/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1827019754136343060021773310031572417096392669874247400646953163430412696801896818752316204342236110428745261872120492650314326770502358239658214429570412896033470265651816482765090363624641384685508980095729243248290521046607571448819520642212102 (-94052795479237253529/25000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1605638340957515723246521747561340167945680136166356556063267948879833494610249387182288668781476681833452838895313348198169106505113395642699088084410111944460768489038756207907084613425584806277728017230842684115132883106364579126940858681102599 (-234792620945446494537/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1114669859618365321036473381287368390682372340838480401383564290173263325775797835032852504123104824395431066169828606906527981563518732804980380143608809098602853030531188895096220954027147082708654888393438680601399244705820286788307102798688518 (-1878379658619760207251/500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256376604268105791594949766937332496854023304099561639552932410356620852663413456095989146644645823097325605926901994503508542363531159237330460732319109914221093609798869396559899329424418751358769685758055131908995941453706479180454257482764417 (-187529384480449176501/50000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2331240158799831498757531616812377750913749297502204372568572033980587144945420885130365727553824272191089845765249654519161690753386804741567631003512114530207943420150828795104649656518506125690934981916601462077381838308602962856791484091867265 (-939912741730455268701/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2339568248357184686459473533766478756384303663159913551194417425167487593739461943462435493836249655546540349916637355730538640611368414873226554266002442933178613003402684941105801187761060999668014408643934613398508922710254610500529379208225032 (-117671510337913608369/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1972760201371973653818698844730819089710535382693696009351407392154641707852166554949058471867874806993162253188611923396340581199533045179226050221661964903827330697801317681967038273326365576041277784291138108025457030473961620886369143217684610 (-941326995042105542157/250000000000000000000:ℚ) true))))))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤256) (j : Fin n) :
    Fin 256 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2198207123788073215378767424105540321384560139486982224698795567267125916086252471150596507993309239377075001063062339005396917256369201247542988226256599409659258072508882256341934175918153117236119051483800531131376444367962862785116393957744896 (-374297732457949828689/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2655935240616140890039513497515149269096504595518916025785938157719427160300455442100156049150964211662810818230688872786140637415011813785979998796219861780540080227325454413857325337908097586272794233818095183623895661985970108630107757629239425 (-90765189467225467641/25000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230206210434935077323656994327704603511331380286766097973500148757062760386912149550188659406990486197965029194247466972174612495434754413215874936225612274024620933550397066648557906435499296359087272843259726081980302265285337958321870757036162 (-74408909524742727/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2422286634400667639614986623668072517444708146764462381955226223468270220719328682685458541650836261127947394587281680207666149330604608730382448021678785423419453928081933420634280709368748991772566613678292345649893135505261352449806194110845058 (-94074513695445370629/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3129845742877140994725740564784830262480434913363579441888685973300859986522254823973115646287790416386396926517556812751463038897678188957161700558597809266395722396910956774995310016083455102136311437115355520359457257242597095856393077840031873 (-225303349422476397/62500000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3170808996494998511470571094181040944729879421334292180619168265840870055191334340643289384168964579771610522218953410407766243765982086611960214537683264467844853208293537662838313950670237140032184142442183660302423044638335692047608380496183553 (-456504214553647017393/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2776997887374310919952193874277175284253811338057690787426049898935069034359625151920047936571047190890063392135762196830827394431727538840414185423283009066982474867500244689791537149421429202121289256301761352817653804547372122670040527895691527 (-186412728537994050693/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2611363549312840360667326204025950543792499364328291271187549428624067524947828607655435915794989202488221621638313863109648884797933723573690580055229609738167220501687947150118551493072790700300069598531479324444218900919219081576659919420731521 (-467096894457254700831/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3137748095341113950780157734841429247929728055083067609547704544508749381988029018697733541206759882556550044052875573877190747147436282189863823400227767377332533950176561779959562112742190223627217553414716945627833675075675323418992680590696577 (-234530912534288803899/62500000000000000000:ℚ) true)))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 256 26 4 :=
  .leaf (decodeClippedLeaf 16 2923994499969530151517880808270728401285119235845432498876358215100355633247374311983432961583657221088425795676037662298257136107029926186817249020049968153562404378678969758794503882082475418514305380487548672197799700177381816726241273445789953 (-374754069277353949227/100000000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3176157707806629222618653525414721311607409915758621244329435610254774281708740541070658482040963759127503433450291258915476871400625756293290241123003918110660175380036731402511189843845057917856979608559773036297664070667807161843068083663438086 (-939412563883031434851/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2685636165763001572905299448084201051693992415811353072315540227971554636314827309317885918865532729027246588118639819586132561738881847520825829016017544201862660559939309199894178232108944900656179156350949859911021486037948862014958630399279368 (-234972120853944885339/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3245946735723963711705140476679416055861801780685567859231601231483437434583792991406994663703505480570334710176961781595914870508282446577260516696427134532427950490071911438287273206230788181935334519140185697726841615910515087792179792171663623 (-467321860525857786507/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3245718746933608265761955957847191841155744231197235247713354443673963464630170862348885855448242624139599903140492502107919809461454007205527085443924786306427569537318766217539115513177505559469609154622995693540087990073061201132544371040616712 (-233644521496815985731/62500000000000000000:ℚ) true)))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2958476469605560138305798731502887974475546556816929466945360958330632596226029647357159896148232322864936119625945611771922063996351345506394760722980223861248424823090763339852461409640381725879729231149197946317637411138353996294999849910690051 (-937365452205797526177/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3059241133444484545061175911862030431249134354462693315714697182078490196576327363137172505081158847042865432541067788779638238780772622630853334373513447609349943143555791401230510891420687041286371858501806671892283037031383822995885065795125507 (-465389258411022404967/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263106245740627039457893543267177459570704861992840283429184573169529083617846709034589902733331806890754208596379563220623211112420371237331916703625723041834809118577710196287533389299683202493154764250939325928354323119583632305900615697858819 (-939584678285082236973/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264292605324120792208710234850658965255793566313235934401700444101952407920216175234799065132616765181157277941375880466796853366145694333522494212243576266073860112753347591603846250216843223264378229460040282722224226918024251698628266219405442 (-187985255163328591797/50000000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3141170063044818166037705663032908030388589058908190625065206862237051977176991422304169977730323231945592958974939907382977062051019103242158318303909069147340400678794807019359348069436329813595050246867253498171781307752663089804231701683106055 (-933026082676862534103/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2926438431446905698102859221029522476741459734554772165078614780133174418913106026327948718081626100356842485211092943795642192206262950425727811844876963100154788522280355608448652228428732686109143773611285858048545634117492905435619335444639875 (-1876940329544129360703/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2890023466939419062263147774927437092797646153830966694956074858729323970924019886529445928820372798529824243444399987283187212280697336036369067173982941999607293582604094602868255937374839564139594052981903354617207852568087480958657797574267147 (-941338877899736089617/250000000000000000000:ℚ) true)))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2830354635599068548344323593839385352261540099476013431337191165881725519955283516758931350959314711491094416101947940879574867260135926870768704962266478868502783925065190481808266419956902189505936290280894379745853392980764657709821092863738119 (-469606561976862487101/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2929785774692211245200263850062632708350605176067513270972858482726865145351104473469669365743407207166432987980725248398241351376318434681966064563990453570231014944777457934039253687109340145748626193130836143177466833550066996924664042146111618 (-1864292823814803500427/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2404645099871915360464265466300253359222913202923890007969782239552812831475612169041977737232737965785185088862410746634455695584245615256311198326822029256475316379494004892767686355644019027965974668355895860529349649730757658338382558476148999 (-939220173182895825531/250000000000000000000:ℚ) true)))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3250152116982738002584107304926902443505979923419469003689413358612945746754876121311598112991869400585659415287749407410542643729566641571631198547806107520499849649209339242184119644166178308238154165652009535898720129434631818788439185715790088 (-233963663863673140497/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2716243966919665879657120761945187089373696186803899067726142888965660796720892289039180200503934522236050863960111666562166484480877444614881164625582307790688841151569999112356792019750973707582570291641440837348616324920180602204824903072870664 (-373234332466394208957/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2598215423010044106677036663432087913427850290976826991580965234729142757607103462550970747051109135345910148538479372739737152768945397347625133861875827044299966500180298007663105922859344164644363612372214127934120635652845728250269537871212808 (-470709386136510367017/125000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 false packedTree7_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 256 26 4 :=
  .leaf (decodeClippedLeaf 16 3258802615456693420068400600219557437177002789780132714990393330200172921283164638603049364774405813721360903382398031774464712523208729969686097126846374044725402932763599230910897265973254475165138228188580148201724528439087586827708980721549441 (-469172745479101803633/125000000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 256 26 4 :=
  .leaf (decodeClippedLeaf 16 3241265893779807792812458973179036924177710197674703997459226361468567189336044910253485177554611978321577312922620597531858982170699216399146473940116485007635505147576397443373457452825205176148074538178938615470126949106929011669128758424359041 (-933295911118461375183/250000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3249456325304825813076584819843192869302805756398670532643466161632616129166497867693664434648769463882675015295421072759839770027734744622653570749189712040299385661478723575516803161137566161820640035829603108819923667396099476090596854488670337 (-935654282252407712529/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3174647194162130976543738963558662631034432273875403972619073504331023859640932161837224754474306330010380283275913061329556250299918817320087101649774087620399528077636721469983812004387052333025749417749997739468871458235338379728707610290356353 (-470184383149024558239/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159035951142914581058154428752408543556729189638260604173201743789061147839385191252439940274808609125687777377445292278068990936008673258683499238838035066112200273651088059841986902223025747753180887990546432855833209868428010260814548948951299 (-935854948725749057403/250000000000000000000:ℚ) true)))

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3249523838950958685374339989093798759245881058029885948224497126342804704890921193822911986272761050870119946393233921799482838243421649732003731405168208064509178787801838238985670605248862914287656072768321430306478539356700405804492140071522434 (-233918436619086135279/62500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3057291416443082918344874408934761689245819765087987430508371166725733694115551780454134143160406468710265554877406540147495240654376960714034556585439480454763344417722668092382032475960345334913959573692377139956741606225109848328290227769970818 (-234244951369015713447/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2401376053702333467152485545505299409614054432595512545973055137704214846284077927032423287124442083417851783199740469239705045797564994451553878315745021241508229614331829297287957710714250944106384572423461767279334396974163374394400763975381122 (-467400979028654587407/125000000000000000000:ℚ) true)))

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false packedTree15_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 false packedTree14_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3152448462472475990017912994280390355816403752269230715593844309786034423893939358310898353303609088957323894702222278095855575177548364963717939138480758973674670534742272916225155005017541716435935601411294159576860182568890946726764780559966471 (-925145183545462651287/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226561046576248275825224610909591264145948672681390564620755457243203290931141548939279088367842312349697313516283055441152591859595404030869817743692931470745914380654973713569138565097650989504196258927312708765764696883780963168746318156812418 (-467223826744719434091/125000000000000000000:ℚ) true))

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 256 26 4 :=
  .leaf (decodeClippedLeaf 16 2261757494889369992421942594059268713395358231956075279211948926038962539784808954496788521787474868266053682200905159876804637713600091823010460455985983004816321891123973911477535784874806652653846268562297766277218806452271525569523257867677959 (-1879523719533027066051/500000000000000000000:ℚ) true)

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2597032241152178826555843769504595577052760489763057124319296166583429580675962119490567712754065654979074098923646199516725826981648349395578743428542475779022915494500280895673857094694083763480920462866455363775945531665033438224481418665799943 (-93311329443194327787/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1827019754136343060021773310031572417096392669874247400646953163430412696801896818752316204342236110428745261872120492650314326770502358239658214429570412896033470265651816482765090363624641384685508980095729243248290521046607571448819520642212102 (-94052795479237253529/25000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1605638340957515723246521747561340167945680136166356556063267948879833494610249387182288668781476681833452838895313348198169106505113395642699088084410111944460768489038756207907084613425584806277728017230842684115132883106364579126940858681102599 (-234792620945446494537/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1114669859618365321036473381287368390682372340838480401383564290173263325775797835032852504123104824395431066169828606906527981563518732804980380143608809098602853030531188895096220954027147082708654888393438680601399244705820286788307102798688518 (-1878379658619760207251/500000000000000000000:ℚ) true)))

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 false packedTree21_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3256376604268105791594949766937332496854023304099561639552932410356620852663413456095989146644645823097325605926901994503508542363531159237330460732319109914221093609798869396559899329424418751358769685758055131908995941453706479180454257482764417 (-187529384480449176501/50000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2331240158799831498757531616812377750913749297502204372568572033980587144945420885130365727553824272191089845765249654519161690753386804741567631003512114530207943420150828795104649656518506125690934981916601462077381838308602962856791484091867265 (-939912741730455268701/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2339568248357184686459473533766478756384303663159913551194417425167487593739461943462435493836249655546540349916637355730538640611368414873226554266002442933178613003402684941105801187761060999668014408643934613398508922710254610500529379208225032 (-117671510337913608369/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1972760201371973653818698844730819089710535382693696009351407392154641707852166554949058471867874806993162253188611923396340581199533045179226050221661964903827330697801317681967038273326365576041277784291138108025457030473961620886369143217684610 (-941326995042105542157/250000000000000000000:ℚ) true))))

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 true packedTree25_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 256 26 4 :=
  .split 0 false packedTree20_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 true packedTree13_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 true packedTree6_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 256 26 4 :=
  .split 1 false packedTree3_packet0 packedTree30_packet0

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree30OK_packet0⟩

private def packedTree32_packet0 : ClippedChartTree 256 26 4 :=
  .split 2 false packedTree2_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree31OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree32_packet0 from rfl]
  exact packedTree32OK_packet0

private theorem numeric310Collision268S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision268S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision268S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_268 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 268).1 (representativePattern 268).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 268 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision268S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,true]]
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
      (representativePattern 40).1 (representativePattern 40).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 268).1 (representativePattern 268).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_40, @HlawkaSchatten.MiddlePrimal.exclude_collision310_268⟩

#print axioms solution
