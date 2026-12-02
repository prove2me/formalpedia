-- Prove2me | solution 1 for Hlawka310.collision_cases_57_122_286
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:22:46.829102+00:00
-- url     : https://prove2.me/submissions/45598d3e-7f65-40a1-a5d7-ce4e0df0ad7d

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

private def supportWords_packet2 : Array ℕ := #[32759372176401314397902019325876729879615311167941622928360759440640362127663186453289372659093917585041691888943241392480569789282703506051771034693033354698849228370068004038786003591940241793136908914899506572430328026841325112904553056981012623285008685645276920884589048350481021794899773610727657502536626607481619045317919747006415396947991250689946243266952555972829668721698003589895515961400101273247485,
  33922323620526853552552304418161366979366096342018236630724143417759593635443102827199163103669719548344558155414800647423838198700612244405479436910242313919948416847776901059443423436076692825316325681882973018499771114532702564549300561458145858359018894632634319930129656588504958899624629224386142474183803105298088590380863088576081780633809910132576267563110508322318338744304115225854234922718519442834690,
  50158681442994415530381564363941182947074288167505514876619503241154394678435894680937414942889550662266500782758390383603966809529424550056452544313642037128624056186601595279154799825560497079202017391591802671956979460056145415354060206683478386363337082801442729304273394664826715924751859316896807341175698559020067982159786356252843371478868180884487684818269066972958359166765281044798453990778613729592276,
  24203714489630819192609553610584403138350651047052154096658028935983027404500876931544068250781309442016327551489191787583121932350168815266138598202164732845634973019130250067979432577117855807732725835262181938990023868270676613710338050105184924871935249618504280194189596148294251180421175451526893174430204833881711381454908169683168673971426410350599972051198699303619215762880124228319503642568421214673419,
  608103207189902489267661385568392658044905386375694582394668406835872771220357613487669659262284740810798581259502324537873536509380785947197194160597315425600134624573612506999319715524958306642056200837143693733629913816538434131562638222354704196533347502007174525484654681584109832038717328190765114765169484547453730218836107433894060408574151121028694243549565157493349517873451150919595171208816604896781199,
  9237936162490766817009868993748902929678566055024786377010709699724638797001122259399430494410049964470372180858568088329881127237749258592312034738860066222389638878353414574618426769615593999024486340744895294441238928389304146604421799312655324312501103662501536459037515208438280025739600394040234718050788306899671601263233429163939839257121254286428822745516800831113470985246434946241053302337150767390418,
  643883991193173427487646299525140216032903771552742673234459209792533808585652321568214321751802636184768984585808551598271817282928469009990124194475716005609592771012811351280219316887145331118220844443213751169315207624046493872618305131065487299560620572293851197220143292426980790739501598291445820760401615654780116266770206806651566229961771685521557821384735860887444786245404189482500134567278481833996215,
  615134345402233393925439159052214254112561097786944281411765258990587659230726535039629162785675165667816055201364492693607052325957595640861390981623741206343543053671194927663537787217470126246200240364983257017283331946439642336274785265016676510238270598678677489020573813188739968107386173808593442839362297857400341864248265802586667415589387657956565997361789082026254189432806554906990790234355211564018964,
  481967464842788712661188130680632679027413759844799985709384808075906243966667226780719633510734761791051315362442418563850237139540128457276375905584994902716280075112658240354496388953603588131632992869581961744999514923947692997562401564698722091677628728585259193902296682978139884726625118032616591326700276170417472633889815803171796807172087335674340074035353267610986149667722056551202134792593260771680237]

private def model_packet2 : ClippedChartReplay 64 144 18 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2645060672812574608679386045161874820228375849818960364910504757087980025977491853312216347173466162512809096297686421550150620674893967312332500263381558263939955004079314078102345652892710893185901676826642058598576412991603141862801554766987520 (-234110952449744606007/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2955912956666226027331644736896600174543105743590327809473436586464791485143755251637556509644241438398728242074792949088606417666414392592751641613277781398614672508602338510627339246550481160592657790143607146521922295239565472828791856593535232 (-1880344413117312609/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1709126133331262253778262348094321787781202963477008719500686023721469056428634751516011409218415938201703393586219133263616994100308221091444084912953458004323494279047273064930075522004746208011173324388795809928227123527758509516619231236735106 (-1865332053740649595359/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1243712556836809593416170272430015876356403748344385423552674179213295114437732324587868227167987078964490778147597249466096995196841935093563546890678010753990532214312904874780428264605056883829793256889194107817811973793170950205577505572884610 (-93433556097130861293/25000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3103034750813649330065697950512265859643436087128340597800629512258589193355070537676640096503943753200502162070129628092087536810945452935680843966775341712567935930068842759347779162601630313937830356394285454987102355886980430315599578010644610 (-187786667240803967433/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242945556196677833915416786940860796259746785692413153982507606937047642976456004919848952734073021302210826250579248238225165778457016677089432150419653170338756264955076747132026996499056997087254383639773081686044153391590457525195279530102913 (-233444894218955073/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3226493142226144931062874411580656123973934679434972928462728508495354708950405693166585650267773642337932082273985716895446297596777574384013253635209108043013264538788132028246998979365372614019883157259825457313077727761163488008822976569344130 (-929042234387324361/250000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3092719358532914885905053847025538248181405301346543726519602689684442434073359287453621254580947459646969128807451983272106362597575093641433239303047361071095196051321333971884453328979927848153035405579973975914756085838926072759320712088289541 (-234215080509978608109/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226501451197254643008510744152446749004409208619303764693245260854783190490792276088412304945214904299330925223427370358051449424711108333671256543125359598983937581913551220904112207349652766734697778862173097834866236734799022669361098214244613 (-1858089213277419475947/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236148817828925508877009188365682652843685875061187448751428010998432259152813156254713069009129316151471423266197420399885641661446919638320530119767332638837858718443316277574370715625241640153638751869555016439217898769155762113422070422233217 (-46591126309863240537/12500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 477423061910619536655133816986924808030807025956696912773105101078041908728464742329478599694542721161064800299745299441298941376897110006075859304744188179215691145280606555609061561813361327209425826303466758666402816989976385814387874737324294 (-939703418229026681679/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3100086733073306628095583382686179456823584167474861621849124125385061606896817254280241786131084853114311761166242593076366090935869330384025783548383153155135737389193341052548284050757823108304511269976226774316673514686703443820650351901462658 (-1882166092684343703/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3046830916707640498955782723711655407440119379413321827341844553506028015977110889120339147589368328496030160159480621389786193256223326489698954667598706094540287250607048831233098246390711250968418599219238509603717121250717866368064582244528258 (-4691851657426647/1250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 273686595408555066688714429226274219843214982103143720767367685069486992601258881663169550697627387693516102996557950704650314459054947868183989407560218468211977648779989342237555653258405657055474625333725046921933645318261997265787475046859015 (-1881620181979935286617/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1045807607566406980029789009441283092626006281453644673866688472321165912224149849069877252754900617460541287000522515288984720276190875995826891452089496370519878554217020077452820402227933783061870059842816998179258308086001020812869689291452546 (-1868346540975802530243/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3239322011291035425938372064483695385131596039879850996717161492787032375784168786392501703228732466901344884729492215541405104921000787518671870561234724852787007369444168935143642829272835033288154701141872846357580603380101853010539498816286850 (-1865472433239177048843/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231313882238735087516828402291721576658332731627434301251002240995885442667427765873725542203132375232739827817510735153753485702216711645134693841890337453077806948221551160813240964847906426760847501933423501927258713546317199045269984045547650 (-930430339342204672557/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986166504858593009342883697058391864292316106475088465233345672718613247362227823754438642562610453580268898174499439342175441437236646607174035667668317879606061283054398757878259769741460082881719181307744727319855778350479949626839920462438530 (-1873201305191466967311/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269876780895412893805822554128864015416669162729257471914848418745001449488999305537951358659266020600553812341742066585638809363127351306019009914202769858614214375325185151853469438681263841029167748806958576405956686154450503309403095630307458 (-470767090149781565001/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3221485307105464315445244912450657190978465886870241267822201948807606356250911250158824586424143195995685273845549390717564352864430108404231435305069191692033197505124713217481264211178449457336970149998983659676105853173666803415878222712807554 (-74208020465734734189/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1275575663804325924166370608492143478155476853516726210373164158124362789088505690778789661725897128238878725730600221300977172552779023747115486208379417299201881774739717524607058496141919145431513787788468598855446713945487565561157080482869377 (-937219400885769329451/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264457925197580624423172517923969647893878406932707526589011656006707083973768686602651525508454506787806058077980205614907938971034056783163562680965498090793364452217042707982054247366257991341055312078810841837957947294583328706696892123103362 (-469986935059103354877/125000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3145733172859145021880682246870587782900569479722835950323331088227863405931065819450237349703385598021154539403231403544944164838470131808836510355084371743854768659432275826088516077766659622564853604635661225131921702259891717178956949941051522 (-181157611534088293287/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3216137194873255812963987764309756582118073020353419058687586997014713011644940197070425978287681160305056446394463650581903351595857931708120251260385504031233442712635034729473863043387010301481783325386994615607223347648989960508058674730041474 (-370424130346286599803/100000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1823511571089775447320034711336184992702382426735041149725022909834873085643887453822339382896621663890134033051445683776300817314544718373429121595700062876367623941490197496921966665052238641743810595696229753511442254639834791204382439580098690 (-116192337208585088721/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1055214639162248756765867785401312597581156632299437060027073942315851764261195498833278631493779314325823402451450301905467957640127414616139997548515238875897252034742333285899338960835744191150395517217204057602238670090188473912018465432948866 (-1854784591069865308881/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2338631183953914523188055247588147364578794242551524243718006081448570670669011463984236249971857304943994662091773741787927082863890674964145083276050334477025819940909440445296761633414298091793984289658092393905803303434132344029176587071668354 (-188245583667219333009/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937818986939429690898200503607798993820827158968410673539540930720511205914730177752279222120504869553233017290924616330602959643665042037836757735681483390679284712333437032119796286517929820768004853802264794228287208308221809514849727188050050 (-10574011040266335621/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2771736615611318570007311886008588319013508141863687399855921827060520784948965750476288571892918780789096884945229260926575629504439032448608953512650395816692020955021605564555314542963564235972311947566816304958125512973804983992173085998456962 (-24940588780377341703/7812500000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 866208780278877047374203588611981494007243541955365869162083316069781945360647066907435543960678519254792855958511315858157123754247288904501331012148508990110102246019654195943635131831921624312305544409694040838214700399803365384177326943776897 (-935536851408941056899/250000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤144) (j : Fin n) :
    Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough144 : ∀ j : Fin 16,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet2 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet2 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet2 offset
    rwa [atIndex] at valid
  by_cases h144 : j.val<144
  · let offset : Fin 16 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough144 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2645060672812574608679386045161874820228375849818960364910504757087980025977491853312216347173466162512809096297686421550150620674893967312332500263381558263939955004079314078102345652892710893185901676826642058598576412991603141862801554766987520 (-234110952449744606007/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2955912956666226027331644736896600174543105743590327809473436586464791485143755251637556509644241438398728242074792949088606417666414392592751641613277781398614672508602338510627339246550481160592657790143607146521922295239565472828791856593535232 (-1880344413117312609/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1709126133331262253778262348094321787781202963477008719500686023721469056428634751516011409218415938201703393586219133263616994100308221091444084912953458004323494279047273064930075522004746208011173324388795809928227123527758509516619231236735106 (-1865332053740649595359/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1243712556836809593416170272430015876356403748344385423552674179213295114437732324587868227167987078964490778147597249466096995196841935093563546890678010753990532214312904874780428264605056883829793256889194107817811973793170950205577505572884610 (-93433556097130861293/25000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3103034750813649330065697950512265859643436087128340597800629512258589193355070537676640096503943753200502162070129628092087536810945452935680843966775341712567935930068842759347779162601630313937830356394285454987102355886980430315599578010644610 (-187786667240803967433/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3242945556196677833915416786940860796259746785692413153982507606937047642976456004919848952734073021302210826250579248238225165778457016677089432150419653170338756264955076747132026996499056997087254383639773081686044153391590457525195279530102913 (-233444894218955073/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3226493142226144931062874411580656123973934679434972928462728508495354708950405693166585650267773642337932082273985716895446297596777574384013253635209108043013264538788132028246998979365372614019883157259825457313077727761163488008822976569344130 (-929042234387324361/250000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3092719358532914885905053847025538248181405301346543726519602689684442434073359287453621254580947459646969128807451983272106362597575093641433239303047361071095196051321333971884453328979927848153035405579973975914756085838926072759320712088289541 (-234215080509978608109/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226501451197254643008510744152446749004409208619303764693245260854783190490792276088412304945214904299330925223427370358051449424711108333671256543125359598983937581913551220904112207349652766734697778862173097834866236734799022669361098214244613 (-1858089213277419475947/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236148817828925508877009188365682652843685875061187448751428010998432259152813156254713069009129316151471423266197420399885641661446919638320530119767332638837858718443316277574370715625241640153638751869555016439217898769155762113422070422233217 (-46591126309863240537/12500000000000000000:ℚ) true))

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 477423061910619536655133816986924808030807025956696912773105101078041908728464742329478599694542721161064800299745299441298941376897110006075859304744188179215691145280606555609061561813361327209425826303466758666402816989976385814387874737324294 (-939703418229026681679/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3100086733073306628095583382686179456823584167474861621849124125385061606896817254280241786131084853114311761166242593076366090935869330384025783548383153155135737389193341052548284050757823108304511269976226774316673514686703443820650351901462658 (-1882166092684343703/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3046830916707640498955782723711655407440119379413321827341844553506028015977110889120339147589368328496030160159480621389786193256223326489698954667598706094540287250607048831233098246390711250968418599219238509603717121250717866368064582244528258 (-4691851657426647/1250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 273686595408555066688714429226274219843214982103143720767367685069486992601258881663169550697627387693516102996557950704650314459054947868183989407560218468211977648779989342237555653258405657055474625333725046921933645318261997265787475046859015 (-1881620181979935286617/500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1045807607566406980029789009441283092626006281453644673866688472321165912224149849069877252754900617460541287000522515288984720276190875995826891452089496370519878554217020077452820402227933783061870059842816998179258308086001020812869689291452546 (-1868346540975802530243/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3239322011291035425938372064483695385131596039879850996717161492787032375784168786392501703228732466901344884729492215541405104921000787518671870561234724852787007369444168935143642829272835033288154701141872846357580603380101853010539498816286850 (-1865472433239177048843/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231313882238735087516828402291721576658332731627434301251002240995885442667427765873725542203132375232739827817510735153753485702216711645134693841890337453077806948221551160813240964847906426760847501933423501927258713546317199045269984045547650 (-930430339342204672557/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986166504858593009342883697058391864292316106475088465233345672718613247362227823754438642562610453580268898174499439342175441437236646607174035667668317879606061283054398757878259769741460082881719181307744727319855778350479949626839920462438530 (-1873201305191466967311/500000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 true packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269876780895412893805822554128864015416669162729257471914848418745001449488999305537951358659266020600553812341742066585638809363127351306019009914202769858614214375325185151853469438681263841029167748806958576405956686154450503309403095630307458 (-470767090149781565001/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3221485307105464315445244912450657190978465886870241267822201948807606356250911250158824586424143195995685273845549390717564352864430108404231435305069191692033197505124713217481264211178449457336970149998983659676105853173666803415878222712807554 (-74208020465734734189/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1275575663804325924166370608492143478155476853516726210373164158124362789088505690778789661725897128238878725730600221300977172552779023747115486208379417299201881774739717524607058496141919145431513787788468598855446713945487565561157080482869377 (-937219400885769329451/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264457925197580624423172517923969647893878406932707526589011656006707083973768686602651525508454506787806058077980205614907938971034056783163562680965498090793364452217042707982054247366257991341055312078810841837957947294583328706696892123103362 (-469986935059103354877/125000000000000000000:ℚ) true))

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 false packedTree3_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 false packedTree2_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3145733172859145021880682246870587782900569479722835950323331088227863405931065819450237349703385598021154539403231403544944164838470131808836510355084371743854768659432275826088516077766659622564853604635661225131921702259891717178956949941051522 (-181157611534088293287/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3216137194873255812963987764309756582118073020353419058687586997014713011644940197070425978287681160305056446394463650581903351595857931708120251260385504031233442712635034729473863043387010301481783325386994615607223347648989960508058674730041474 (-370424130346286599803/100000000000000000000:ℚ) true))

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 true packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 144 18 4 :=
  .leaf (decodeClippedLeaf 16 1823511571089775447320034711336184992702382426735041149725022909834873085643887453822339382896621663890134033051445683776300817314544718373429121595700062876367623941490197496921966665052238641743810595696229753511442254639834791204382439580098690 (-116192337208585088721/31250000000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1055214639162248756765867785401312597581156632299437060027073942315851764261195498833278631493779314325823402451450301905467957640127414616139997548515238875897252034742333285899338960835744191150395517217204057602238670090188473912018465432948866 (-1854784591069865308881/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2338631183953914523188055247588147364578794242551524243718006081448570670669011463984236249971857304943994662091773741787927082863890674964145083276050334477025819940909440445296761633414298091793984289658092393905803303434132344029176587071668354 (-188245583667219333009/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937818986939429690898200503607798993820827158968410673539540930720511205914730177752279222120504869553233017290924616330602959643665042037836757735681483390679284712333437032119796286517929820768004853802264794228287208308221809514849727188050050 (-10574011040266335621/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2771736615611318570007311886008588319013508141863687399855921827060520784948965750476288571892918780789096884945229260926575629504439032448608953512650395816692020955021605564555314542963564235972311947566816304958125512973804983992173085998456962 (-24940588780377341703/7812500000000000000:ℚ) true)))

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 false packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 144 18 4 :=
  .leaf (decodeClippedLeaf 16 866208780278877047374203588611981494007243541955365869162083316069781945360647066907435543960678519254792855958511315858157123754247288904501331012148508990110102246019654195943635131831921624312305544409694040838214700399803365384177326943776897 (-935536851408941056899/250000000000000000000:ℚ) true)

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree17_packet2 : ClippedChartTree 144 18 4 :=
  .split 0 true packedTree15_packet2 packedTree16_packet2

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree16OK_packet2⟩

private def packedTree18_packet2 : ClippedChartTree 144 18 4 :=
  .split 1 true packedTree12_packet2 packedTree17_packet2

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree17OK_packet2⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet2=packedTree18_packet2 from rfl]
  exact packedTree18OK_packet2

private theorem numeric310Collision57S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Collision57S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision57S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_57 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 57).1 (representativePattern 57).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 57 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision57S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]]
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

private def supportWords_packet0 : Array ℕ := #[732127510208484001061395019627079991089283022409615760517846857351090027368498542480680556956284858873612684693413109672160879723396724840723457948703836175684105016532205879367087000590582969189533898052733070385588633361154221126890612149218466334479401526538687253849747387908106061081005262680180026844789531399914524263995503112472619332449297896127707830405345279397193586285406996413137490989638745525813332,
  224601177382686761264295832643967302150771545873951924616011545679826237488099758785133370483547073817079856431456586623215200727243574835921785750758062021155681234249399931772318466516582026704052513027263438434870430185903503626973765895518694816020206208990195210883020085404138758675491449616792979938592040067344901981946233333919578269393908404231953739604079994374580494710163657429373568615391445879825969,
  876621037309339438077707617002105450483404744301276732337492908941222644873360612869880797999830286070439161554726218789597078802642898614680970144963034829061199266904968497193366418003285514696373827441850234998857668474402156936060030179380095761386590487236375447671092041458779636200493102366917754782329876655693023161121024164826624874230978503671876275504443202832932925615993898833038428655343957027419037,
  997481803802658021731671261418841504952603825287888111742302059303413134274657103009790719693136235593213204479243909168717035744997094379380348670341430469774063302256050138142379186214588979284722882127958173059428281362805676869032511278714541205222971471828256563510193709174761095068813183428629840920178455133042500528516430781187671014633447807796181388805034775381627895073166044098054239927774089466891098,
  857109669854174537485851515021177587740019594885133256460465537178281173471784215976144922399409462738799541520417926240059410688649325232983818291833777039216837323092671151659009327325916239131454337127788798932510084446472110634405930635730250197777670964850964893267104378875123112165527583524849405228889572752845828007504344109038521231708803156145741874912330101748683129790622248547621943920517765700897880,
  762892812329256571855673337569885055899464820124951284346886889508610975321722572682961217666029227765666338457475659028407008598577797462922269935174052554679792902900085350932338496765422856934591105390377025233299672015183888316679890944031016760303391227009152675205798064540221268639184106829958408577770281429089725333050001915115821448273665010784873933208379820300052069470838575417835481981379365864972609,
  319218091128088310978917601880438023138252538534011021938784218064017113823417404810989909433395298941309502416807868957051168989493641023989750025382396363268206610361083509208826164437016549421481782329823350303451054819354706332211054805007835017763061183333388481833940978483077492443923646149269164534056219953063900424122616233122180700307509652785384355207930371492184665084535776072599968274907326536391082,
  856019693287534551567400096017486264838251203441441971696238914660288142046203909927927144947435430020317097937469071433423770411565416889932323319487494871625540517792260022767027202812008636697095535319358106241975702792039134858498211154895099176439004295148882618700494888263966549262815045519945680171351421406264839625843901204693430040892254691759265560827673320681826472693583368472147095970383622778285380,
  823015728272332319784803299571088281210789356969894283234244494434786490980224187910984086145180262715735007009532866338075509726141621728016368842605809155861084450614926135652577435628017751810116923918719264980504931629163135492649037037626546958656026595776367364159155326523397978483541117901504699767972752045686961572409504328649730209617820681591395288027182528375066237492494097532116806724853405404356275,
  836054424800153985615034517480900729509833482791021354057541230718253429252305944038423743975665636312523810877503888590881833815643960084262897031899750584125442925568215702070077256725514614377384437052538912760741353703959734412360801965579112500076690355347055702988818572560024220108119226624348172072918112896704962365492905257742618574511561780796677695346117783256209909961894911783900619858958727793276685,
  17540264494917841011695495597810593673277962636791621533728815337661820293857167915585412987907224563277]

private def model_packet0 : ClippedChartReplay 64 164 17 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 164 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3193132623220614039240765063458607844490663146846526666023098612370577983808255033691963915758189709663553882163006126355441573469844971474552459656703066559890284338015162165739311965723999599950631196339517055081111403442452087835741174731014400 (-1838872678559430609/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3212316448650146504274273908049608671196346017016146672019999153905527498753072964029878539759147959430972033959180149299329146796656815095246343388651978633224409595497691052981164893716089080781556966660057465173223655617221051472612848136257792 (-2890500521252494011/781250000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3189445185192299507772046966270653139705154193583139591069626448176938880161508281283784499036000440145680727775849961928811818367359084614543392598646698334970395834466368334091067252390334499359101006221235365174207456705710264044427915267309825 (-918374586957957945279/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3132472054968028771838581324008169007849651182336675128502759196756678565316228205674998251892015048403798239249804149244039361421256324842933232184106228917234283666871209985438874268121694822341897412307366034843307633299414527517523996825280770 (-93738399917228598567/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252441095265344107757693817521224080340597712582267582599922416536753909326379065842296877505540372922306660497325692796550471061351877834217729591812838671820078208077449609365631057602135774348792736157655540778695191208075777249987874472214786 (-468256866521296735329/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3221279510300643363461075077617181751048867465315908188287043774409150802608801916245718299247070780575463416551759293298109369437934983371573148237839413833326003870332852629434937217196460557663845303790070056526361756657655282907904949202862209 (-1855082019778800063333/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3259051415745220816718684038842877348374670919608567112401154422928822512993219200662759720792140292676924186652814698834149058876683308001331611580681307834372828355104641982272352082303814970147909550105857454218129647764938460944622179757457666 (-375366853642623693009/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3119033297004912505134970730800056166356571112362954505934858824829981680860543600175527124116504900582854506264245930206113110270873599141971408291437228865273737094409075607952637407610113088525518762926157828214301383255533032785049124630495490 (-938864370994473968037/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269647307429968562362170923569466789956959537019615258720313388042243543661438904793844142760120502225006568531336090912721134657309435744684010867155824217043525751935538868779696229956888313510774347131647995986041078742684556980015078773260545 (-1882936209780874036743/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268152317756571547376951970769101207422189819688058173008289835257352352797195933867800929698795448165019735626222028848159022626851601392140705996419869497684047856310333208869278014231544428051135110407874275148100626528643041278952535229317382 (-47051882985911106021/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3203380163245106528981188772720772128784675652821102289499448429459326280885298593910947547354665666417791077267927793623962098946771723270994953124422952119901386259639071809706791814026115151299350240143467243246158387964807338688764540377530629 (-1844774100476321469/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3121066754890695586226937521208390108666317164265802424741221985210456146610705564367828297221952579081461921684034351619764657089801869599897355327958677953895857322798763003591595677992904422025430614151979799654521718139635082057774385478926597 (-936041817511256266959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2803817214455843890164139914480333108025427723610076156834914178138190183959330784950711591711282307267938410752887305596619887483323593778707626174286475952304387746664789521952486701443325826211206976049826767675580908862602636785093684124942597 (-470504429850087356391/125000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3221641432412146349169409745056632619122365353377856685573459653169610340502470023221438959005704752188873151106224023837508029993626163395135839556260904640977460892450749646215561903637614115302534039968870163778512595848702540102449287044956417 (-927645212180215527/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3246148677582940964930194139568742778470172780202689033517942986508093060833174110661267341658855443755787001801187358626033926240158727459421339368119438319289383858692688277487694381625809857202431556337514741574421936644649818519648957625118849 (-467350943478039918177/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3248451955630873328246618754468259864461217932867944832166934378999315927331788164527110873204157539996459176607306516116646011454838729595312479625493729181987526047774244433642978755338509240451486446029979424894007448788776199460708781740765313 (-116920636063862695659/31250000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3052858150581678773563233412143041461965567126167137069359672100525502364760966241238191064169234454343416492468553593797195577465751325731530810424616648243815604087044777248353089544756556901243722173513939219396224822807347339710269123470086411 (-940640206964167708419/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1877773710649247303185858912331657388494720471544423785798843686492569646987891038530768923209451971980762834597720524061288260958653029333433020334758409721826212931145976377333017601270236021676816846742243665544614000123937244151825535236423947 (-935837405482489507809/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3248234125143755275780999531291423084364882380110568651779283521586701203520099582078560659261545804881312020700898867418324596347964440987326796202549059008138950082448116279009941383475409680795797942841208819198271857062739241895161208529256578 (-935302368098584278741/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3094900033674849075278371623625942656503043620235431376102209040699283027096488794856759200303566702420696327535370202835901078129556710463668328796100509661470784230712078507261422245762600162513963640524516262507828807583796271390600147481084034 (-93637781265593744409/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2438002909996583027422663099136589336400715032744932591153213147838417179608477942538186332707812837665477545936052222270703372827667635397464998253956303611675404328523727774008912801431238994939242864645770002131784854513410825760371957933097090 (-934811615197198292913/250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3198094485507411415826382780311589678508116279150085692635427737312873602378542073381043184563020380003887777790398723746654844906649282888471187549844023754478569749411441624802125875620541450967261813592876998697303199033615170463641540789989507 (-1841730150366875049/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3026187942182287364330269649989701758092960788109710408775343203771547618870668444225686778597719445366398752206785724144742526664363424884652677797457338801018577632120260629021377062259563397434880228248692869928592673559365432878199545946460420 (-939428329216746981771/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2320312377115459557312709481809222751065241193536230187370069988302849081171830886197200012615109860892282547713775098067116354519749814048724303412483981209547624219212731731858599692282041183849923659607888568905665303930421395959482245101723908 (-188058035718894120381/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2439831899471045626329114254722052983369033777326188812805554288818353018268369175958113840025310112448078836496046338260699129488066976073994099990070291668605023250243567246702394783051119242404550789068100614532071091141738166345642273885831428 (-3674727074296797429/976562500000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3210372982912275273000437792079140467879308419041290969420269904061698419004281518868616450640145379779641281236899996364018744174586336497813312618441662232631472244835850267455993205736979155881230822483616039141615237835620187545937005707690245 (-14443759005003189/3906250000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2570569757030530063760935096307750894299498720083491747789580193777144028096427374996699044883684181162930483628017592296475197770556001543806257560440420547114362546250951872821469126437077063221490625990865101866717908200661431786464782849478917 (-234970620492063370527/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2655782892114508774459507710363839382344588264974401258758651573719255986800121206959448037121928227394578118756678135696284865424791428649390630696497627073621940874579353008886939574127805685838362321450931739822064010449954621884351128262381829 (-941124052248746412921/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2029011310658434805652277785236282536496652061244946225333005213325234986981619321162277814093776740886209643601950340210574697275674300776187334268023258175948139430387581850584428082307670167006951330013275754381922578507388493305624780188201221 (-469292400460509923229/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1610665424760484769666205027616126256185727525457578019837030136571348219723258394084461750552864039239698736232087051121314776586710954513759649423227238298851736152265574632421428587375929743541987596548485106701615027741653633527242825020883074 (-29240621918849165337/7812500000000000000:ℚ) true)))))))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤164) (j : Fin n) :
    Fin 164 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough164 : ∀ j : Fin 36,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h164 : j.val<164
  · let offset : Fin 36 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough164 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3193132623220614039240765063458607844490663146846526666023098612370577983808255033691963915758189709663553882163006126355441573469844971474552459656703066559890284338015162165739311965723999599950631196339517055081111403442452087835741174731014400 (-1838872678559430609/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3212316448650146504274273908049608671196346017016146672019999153905527498753072964029878539759147959430972033959180149299329146796656815095246343388651978633224409595497691052981164893716089080781556966660057465173223655617221051472612848136257792 (-2890500521252494011/781250000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3189445185192299507772046966270653139705154193583139591069626448176938880161508281283784499036000440145680727775849961928811818367359084614543392598646698334970395834466368334091067252390334499359101006221235365174207456705710264044427915267309825 (-918374586957957945279/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3132472054968028771838581324008169007849651182336675128502759196756678565316228205674998251892015048403798239249804149244039361421256324842933232184106228917234283666871209985438874268121694822341897412307366034843307633299414527517523996825280770 (-93738399917228598567/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252441095265344107757693817521224080340597712582267582599922416536753909326379065842296877505540372922306660497325692796550471061351877834217729591812838671820078208077449609365631057602135774348792736157655540778695191208075777249987874472214786 (-468256866521296735329/125000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3221279510300643363461075077617181751048867465315908188287043774409150802608801916245718299247070780575463416551759293298109369437934983371573148237839413833326003870332852629434937217196460557663845303790070056526361756657655282907904949202862209 (-1855082019778800063333/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3259051415745220816718684038842877348374670919608567112401154422928822512993219200662759720792140292676924186652814698834149058876683308001331611580681307834372828355104641982272352082303814970147909550105857454218129647764938460944622179757457666 (-375366853642623693009/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3119033297004912505134970730800056166356571112362954505934858824829981680860543600175527124116504900582854506264245930206113110270873599141971408291437228865273737094409075607952637407610113088525518762926157828214301383255533032785049124630495490 (-938864370994473968037/250000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 164 17 4 :=
  .leaf (decodeClippedLeaf 16 3269647307429968562362170923569466789956959537019615258720313388042243543661438904793844142760120502225006568531336090912721134657309435744684010867155824217043525751935538868779696229956888313510774347131647995986041078742684556980015078773260545 (-1882936209780874036743/500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3268152317756571547376951970769101207422189819688058173008289835257352352797195933867800929698795448165019735626222028848159022626851601392140705996419869497684047856310333208869278014231544428051135110407874275148100626528643041278952535229317382 (-47051882985911106021/12500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3203380163245106528981188772720772128784675652821102289499448429459326280885298593910947547354665666417791077267927793623962098946771723270994953124422952119901386259639071809706791814026115151299350240143467243246158387964807338688764540377530629 (-1844774100476321469/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3121066754890695586226937521208390108666317164265802424741221985210456146610705564367828297221952579081461921684034351619764657089801869599897355327958677953895857322798763003591595677992904422025430614151979799654521718139635082057774385478926597 (-936041817511256266959/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2803817214455843890164139914480333108025427723610076156834914178138190183959330784950711591711282307267938410752887305596619887483323593778707626174286475952304387746664789521952486701443325826211206976049826767675580908862602636785093684124942597 (-470504429850087356391/125000000000000000000:ℚ) true))))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 164 17 4 :=
  .leaf (decodeClippedLeaf 16 3221641432412146349169409745056632619122365353377856685573459653169610340502470023221438959005704752188873151106224023837508029993626163395135839556260904640977460892450749646215561903637614115302534039968870163778512595848702540102449287044956417 (-927645212180215527/250000000000000000:ℚ) true)

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 164 17 4 :=
  .leaf (decodeClippedLeaf 16 3246148677582940964930194139568742778470172780202689033517942986508093060833174110661267341658855443755787001801187358626033926240158727459421339368119438319289383858692688277487694381625809857202431556337514741574421936644649818519648957625118849 (-467350943478039918177/125000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3248451955630873328246618754468259864461217932867944832166934378999315927331788164527110873204157539996459176607306516116646011454838729595312479625493729181987526047774244433642978755338509240451486446029979424894007448788776199460708781740765313 (-116920636063862695659/31250000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3052858150581678773563233412143041461965567126167137069359672100525502364760966241238191064169234454343416492468553593797195577465751325731530810424616648243815604087044777248353089544756556901243722173513939219396224822807347339710269123470086411 (-940640206964167708419/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1877773710649247303185858912331657388494720471544423785798843686492569646987891038530768923209451971980762834597720524061288260958653029333433020334758409721826212931145976377333017601270236021676816846742243665544614000123937244151825535236423947 (-935837405482489507809/250000000000000000000:ℚ) true)))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3248234125143755275780999531291423084364882380110568651779283521586701203520099582078560659261545804881312020700898867418324596347964440987326796202549059008138950082448116279009941383475409680795797942841208819198271857062739241895161208529256578 (-935302368098584278741/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3094900033674849075278371623625942656503043620235431376102209040699283027096488794856759200303566702420696327535370202835901078129556710463668328796100509661470784230712078507261422245762600162513963640524516262507828807583796271390600147481084034 (-93637781265593744409/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2438002909996583027422663099136589336400715032744932591153213147838417179608477942538186332707812837665477545936052222270703372827667635397464998253956303611675404328523727774008912801431238994939242864645770002131784854513410825760371957933097090 (-934811615197198292913/250000000000000000000:ℚ) true)))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 false packedTree7_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 164 17 4 :=
  .split 2 false packedTree6_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 164 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3198094485507411415826382780311589678508116279150085692635427737312873602378542073381043184563020380003887777790398723746654844906649282888471187549844023754478569749411441624802125875620541450967261813592876998697303199033615170463641540789989507 (-1841730150366875049/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3026187942182287364330269649989701758092960788109710408775343203771547618870668444225686778597719445366398752206785724144742526664363424884652677797457338801018577632120260629021377062259563397434880228248692869928592673559365432878199545946460420 (-939428329216746981771/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2320312377115459557312709481809222751065241193536230187370069988302849081171830886197200012615109860892282547713775098067116354519749814048724303412483981209547624219212731731858599692282041183849923659607888568905665303930421395959482245101723908 (-188058035718894120381/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2439831899471045626329114254722052983369033777326188812805554288818353018268369175958113840025310112448078836496046338260699129488066976073994099990070291668605023250243567246702394783051119242404550789068100614532071091141738166345642273885831428 (-3674727074296797429/976562500000000000:ℚ) true))))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 164 17 4 :=
  .leaf (decodeClippedLeaf 16 3210372982912275273000437792079140467879308419041290969420269904061698419004281518868616450640145379779641281236899996364018744174586336497813312618441662232631472244835850267455993205736979155881230822483616039141615237835620187545937005707690245 (-14443759005003189/3906250000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2570569757030530063760935096307750894299498720083491747789580193777144028096427374996699044883684181162930483628017592296475197770556001543806257560440420547114362546250951872821469126437077063221490625990865101866717908200661431786464782849478917 (-234970620492063370527/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2655782892114508774459507710363839382344588264974401258758651573719255986800121206959448037121928227394578118756678135696284865424791428649390630696497627073621940874579353008886939574127805685838362321450931739822064010449954621884351128262381829 (-941124052248746412921/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2029011310658434805652277785236282536496652061244946225333005213325234986981619321162277814093776740886209643601950340210574697275674300776187334268023258175948139430387581850584428082307670167006951330013275754381922578507388493305624780188201221 (-469292400460509923229/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1610665424760484769666205027616126256185727525457578019837030136571348219723258394084461750552864039239698736232087051121314776586710954513759649423227238298851736152265574632421428587375929743541987596548485106701615027741653633527242825020883074 (-29240621918849165337/7812500000000000000:ℚ) true))))

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 164 17 4 :=
  .split 2 false packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 true packedTree13_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 164 17 4 :=
  .split 0 false packedTree12_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 164 17 4 :=
  .split 2 true packedTree5_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 true packedTree2_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 164 17 4 :=
  .split 1 false packedTree1_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 164 17 4 :=
  .split 2 false packedTree0_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree21OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Collision122S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision122S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision122S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_122 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 122).1 (representativePattern 122).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 122 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision122S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,true]]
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

private def supportWords_packet1 : Array ℕ := #[511660915869254879512324233186772339691896652639930676872282960345735306077168677412544069499053077314682604594853436817774206836442182542165828825115050535729646792671074419287283452924731886897466112014901455100506578398899401296702875592866643375628965753494519089181996372183951366864265496519855916350075380360087833836549371094938625166756398554926325556193809621230239169718061299949524385866376960576339182,
  154940314544663168857305438235904967608093812850701510307587568046110269765527633652286525862137151332860706966838395214734107295223699568739480753708989151527365847646336465064491968121847702139870674243079881958246027826572919839977285152630486808756475390778679262803133426432727176005586857760861188087948081482656762824714085704830151732962747611615759958364851064907315536029372996094615151787033551166010898,
  410217693814546863212842561948131783997456077259942380861249083868323166140882238391504158983740596359135618838208873402578171831610748672489896835853007286803391208015172988169528923051769514830427394980960242645164054895422074647811999115531707496466295857177842546817299946416009533954959929000834200645424788779648271669973441924985144575077403377002138411480866349460069685902605996678179619273855031876619704,
  432197347242963370236359258680631636162586624120547299608173579906693877870592439041366142680478163828527671509575296835879902865943339523004826960760994241811043322319551387904566260266052264409553040135557501553761427169171644634204798123482690420750720636857227038302531284628565651729129469320416406846379132574087859237142052913668116308116048961508812439749319385936983939768246820301867680668027882387080018,
  627009678493627100767537550607637183206634906743164250614059031292865213530861140330267246961285947976526660177918109972838415773697831912552810069116205054368927005894802179261958258779757880316924762722583763243231842262206615181216938834246690045808106572665375188540113670238773576336487369864436229464172672394683838667084996455555657751505314782177840094143109601026553900348804914793632456917479346246944532,
  368578407549682176174152978418574134144421330117528534109738534779848229467224457100544368529281397510704004269480568764393982051634633233838629323058267502250249262852738107633860768144566964345432291106835305511236185868453442084211059013113589558100851639365735364234074576044245940554307921509708085348130516403474156050400694237074023981086086952674417022236579519185641578270200392044402149787863430356978624,
  330542918366315309460327148902666687518868219227588831884824219321177896658467230125187965794951316691564237969598789711856429575131227738270703159208212044187316777006859376902562481407645777137702686199892920086982040722470491138159265920376575176886156307429099107435231093912443146149102199490574341258651300642152294346502984851983011122317390109431480773124601056919558961764537003001976134982919824571767562,
  321537765882927123068344637878946494228451327252356828555735561363010878375519119285940173354539408167373280563554101719084057878561448325491619709604980785977919398024172089454572431820927351268708608443015871348926266207437912705534159255679461340664037023941937594289950023570119340889787598559657582340345238221437650068022218984550639287658477263589817376448153280886732700495970522031679163656111571732548906,
  114836789594442065376819503437304376439078374870532575609940329287866463816045009530831010434782286684349693190771258097974874079560010266455612198626176967104101019700624288202361375936569567754540942006877237426269877209059403340373277780912005792876636343410959266275738861787351664119022880185311328271019179323496226787765621181927731509428801566567480552898]

private def model_packet1 : ClippedChartReplay 64 142 23 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 142 23 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3066447850512133921732943448019438988391811736271083230338213543465811444595977502417580659415232444895745251555973953516846239100609243009372058852149426147706636797803978618293547539901987181421469013928145435776088602530369128356544447771070593 (-899789591700618648567/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2752020651373723863525526297397681401677194169372958065380545027493584541590633255584639018991421868756124953482467285098975714251878568797298313263538168096942298202940284760203496977348596096334186022816319754987472567867028752229632208322203905 (-466825541753922037893/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3026515273968920690619904759920894173724665119592034516646357764409549523879521030173245682059774097164257943546496068277111966070978370489222997609063132509544063892064187274605972278575836369952197891912350327411895130089024517323942166829965441 (-227192187992475733059/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3009387541208539039255941630285862860918892188152770935381165839300259205845586323978884981634748420622925464377765555788247862582968271531654672703216227147455582263165992143895911083814720800200266176616080885156943787884491498404767525544530180 (-371837634437843884293/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2386062099008488728484009499262533808403145515275174298065128576599241263545737194822082292680751809738845999357014628194575428860737637564234998953544083482894880147200578078678189923199583922447011939490005555222495333307717735138877451036238082 (-74786598115578224889/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269772358747516281591788570874189209560522355966450976635185314273430687373532090443988422233782573616479105179569688442118380930616394571373318114720983140921047490407577913114043863586943256845669907603640360027314241970033463574964742867812611 (-376601655247113638169/100000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2785870279656679772231863249050138043480760024818734618741162584073897020900903284654346726987450251064189897271987986490855654899942717394811006421349517714449178551772160407854555648988239513941875063015953748305682520345106307116108919338000514 (-369951414691588872183/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266761229292443862696850155223711823021006261827397529818011132976140126264794932708476638637639848834479515874890453969001128095839913586769799944325955439125530014573433476439088495542391797114851828118062832271852636200682547007685863883571462 (-117579639386148414927/31250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2120090501205081639597338577545468407439153445087011122410089728004547105891816788409359527132914593511385019053753930791790666647927361017928265482678335828398398392131820190539770151679415964752525596482245590954679833330359156939869798850613378 (-934798574758952976939/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3177027492986150041740561231860330375179673434179993598193680563607932158742304274198142916083396000339646383060274158052998957027972027992285534017898289301595853306057202246298654194435145392622746472882107859927215953296976231508740675681128577 (-457399504685406113559/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3234253070069340179087592619510676171991255281866116868731574451616134012995092172654781727979969131927105287181082448082327949528271385251133135466537466681853367782747550179037558020363295361313009103045011339269643878565187912794899579888632068 (-93127664243688121539/25000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255209154756792835555571502697503039249887609122859326471332976742432214484240423264494828602349536845955602045462580640200658721879833633804900728847323513856836799302339615230895157435773658547687149772233270901989289184565039406410110280003714 (-1874621538869629654401/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2662185227847328135186036376072087657327107007435504100964865095874735614157921241937640373276863098443191869596833026995854658095841017549807812619955423233386304432629576216289875744342379484049460934551192761842535744108523091541856541299708034 (-1877370979153449457197/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2754512378970179049722090750745584396526769478665544226755097032573961479787738482917846241923442017178168214139412767663933738463098845897603694945214975668390915348296690050793963627919738644054837885332530081201266820541466435982765453687824514 (-185664123779342827917/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3150741294496070087005724199502687605961471988580114164307482825312078318083236744251585733375650150091153496658801210496083898641189611741269477223460068781990531801827875710825224404009525576397267586639616234988417253266563703594943341775393028 (-58458596059989689469/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2466705925108473847584860484972425775720579657931398087080506957851746541944934488758206866880800475158597317501915886400074202714408923736806837103909937542187626671368401190549243786304517712895875213579164464063686140264778813117306464068145282 (-467683195038962974347/125000000000000000000:ℚ) true)))))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3166382659117341666951110546911133728792636552416711282420102327693311314702930684316330801170855837444411161420369920990472290584478396460779578536634936482159762871132176428710203216231720587645807226904019455995243234433519239273346054475383046 (-1823467849485250985331/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2965101610789390814386653392147175400593380835931162392321586640322413273082044847613873129412965101605511392797349962333753602581985722637568557623490060555256214661638116110473708972820277419801927852201292557095186538661706962103207775093874818 (-1867936911282691177941/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3217898071622163441229520405328236930522787503912159405638554124502882182506230267425970511350966333862626325865212684522219948325537032662328973398142975519892300258649998352240050027426429410129562587453960458799338575938189841219567163013222530 (-463283676622893903969/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3151737745902884076825227328908147691968277748876051776035975666459097582045595577616878901369761209337136413090541075354595868549268336994581998344540880954070957259180907768521137119345513110843181387541459766094439557793242400965259091607441537 (-187369668487664347761/50000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2518341622342400295559915109600000361288652509855848343190830065573728136363309770442067007934115862208785278723491196199272755240127048061245113576717121724802743221347390655357509894062247076250848409270491687532869517151316683769705302206308482 (-233561002824313768779/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3144877973961195651862084001016593650190052961177925289132984460155827827394184100379667588609088502067446135657615284225102489591539755917137663475878913966666795354666792915428882704621838546446030689366356065408551053504247974742186110788157699 (-938900474083071565989/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2163133419964988212155988333198160396777659456180837744880514057491703259222298469653780821404182250817933523501135511014667880275385004518135691828348167024271857991597993363867304288571535456261324120924643611904944757231509309970867307299275012 (-235317738401844440667/62500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2560379598395863789378808854645317140929637055206705084962000696549745821085216179367239983928064647475958912675129680938528699915424921983948675553022076192725360998795469986681939431976138184274333388127181839765406064901583805510313746623991937 (-1846832028469010397387/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1907772951301185091906579785351774593354824866937257055310228477967736295342238928033322258737005109822961682106649918287714663752034808382538649204386291174635607299044372931818506484204969558088433924600862239504813827989826351657640995700560001 (-7245981846581364339/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 905378911046780346614835197393531973307898975384322226622647265431433540489409669644935830587434605808248581995117987499257780199304453063470155113404118185157980370677308874964263891375702032585157139308780238596947368505150839096021909959184644 (-375038243701379183949/100000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2761021819684827645131827548766753667085911780570745751597243426250728506429981380399906201110315182833854120152102663349027760429431155743171292060182325442721385554070113362689629263069307232134926694367285803762054939790117610543656738868883585 (-469502464202266037121/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1586549144029680391119701690442844612762691143211519534305908508992512514847632812037087222747228643200871498535514742697376534851770136777526050823289322888132216348450044227284603538779742929417815441459940562666305497404495585191290369159536769 (-231109043619514413189/62500000000000000000:ℚ) true)))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤142) (j : Fin n) :
    Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough142 : ∀ j : Fin 14,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h142 : j.val<142
  · let offset : Fin 14 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough142 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3066447850512133921732943448019438988391811736271083230338213543465811444595977502417580659415232444895745251555973953516846239100609243009372058852149426147706636797803978618293547539901987181421469013928145435776088602530369128356544447771070593 (-899789591700618648567/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2752020651373723863525526297397681401677194169372958065380545027493584541590633255584639018991421868756124953482467285098975714251878568797298313263538168096942298202940284760203496977348596096334186022816319754987472567867028752229632208322203905 (-466825541753922037893/125000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3026515273968920690619904759920894173724665119592034516646357764409549523879521030173245682059774097164257943546496068277111966070978370489222997609063132509544063892064187274605972278575836369952197891912350327411895130089024517323942166829965441 (-227192187992475733059/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3009387541208539039255941630285862860918892188152770935381165839300259205845586323978884981634748420622925464377765555788247862582968271531654672703216227147455582263165992143895911083814720800200266176616080885156943787884491498404767525544530180 (-371837634437843884293/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2386062099008488728484009499262533808403145515275174298065128576599241263545737194822082292680751809738845999357014628194575428860737637564234998953544083482894880147200578078678189923199583922447011939490005555222495333307717735138877451036238082 (-74786598115578224889/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269772358747516281591788570874189209560522355966450976635185314273430687373532090443988422233782573616479105179569688442118380930616394571373318114720983140921047490407577913114043863586943256845669907603640360027314241970033463574964742867812611 (-376601655247113638169/100000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2785870279656679772231863249050138043480760024818734618741162584073897020900903284654346726987450251064189897271987986490855654899942717394811006421349517714449178551772160407854555648988239513941875063015953748305682520345106307116108919338000514 (-369951414691588872183/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266761229292443862696850155223711823021006261827397529818011132976140126264794932708476638637639848834479515874890453969001128095839913586769799944325955439125530014573433476439088495542391797114851828118062832271852636200682547007685863883571462 (-117579639386148414927/31250000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 false packedTree0_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 142 23 4 :=
  .leaf (decodeClippedLeaf 16 2120090501205081639597338577545468407439153445087011122410089728004547105891816788409359527132914593511385019053753930791790666647927361017928265482678335828398398392131820190539770151679415964752525596482245590954679833330359156939869798850613378 (-934798574758952976939/250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3177027492986150041740561231860330375179673434179993598193680563607932158742304274198142916083396000339646383060274158052998957027972027992285534017898289301595853306057202246298654194435145392622746472882107859927215953296976231508740675681128577 (-457399504685406113559/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3234253070069340179087592619510676171991255281866116868731574451616134012995092172654781727979969131927105287181082448082327949528271385251133135466537466681853367782747550179037558020363295361313009103045011339269643878565187912794899579888632068 (-93127664243688121539/25000000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 142 23 4 :=
  .leaf (decodeClippedLeaf 16 3255209154756792835555571502697503039249887609122859326471332976742432214484240423264494828602349536845955602045462580640200658721879833633804900728847323513856836799302339615230895157435773658547687149772233270901989289184565039406410110280003714 (-1874621538869629654401/500000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 142 23 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2662185227847328135186036376072087657327107007435504100964865095874735614157921241937640373276863098443191869596833026995854658095841017549807812619955423233386304432629576216289875744342379484049460934551192761842535744108523091541856541299708034 (-1877370979153449457197/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2754512378970179049722090750745584396526769478665544226755097032573961479787738482917846241923442017178168214139412767663933738463098845897603694945214975668390915348296690050793963627919738644054837885332530081201266820541466435982765453687824514 (-185664123779342827917/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3150741294496070087005724199502687605961471988580114164307482825312078318083236744251585733375650150091153496658801210496083898641189611741269477223460068781990531801827875710825224404009525576397267586639616234988417253266563703594943341775393028 (-58458596059989689469/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2466705925108473847584860484972425775720579657931398087080506957851746541944934488758206866880800475158597317501915886400074202714408923736806837103909937542187626671368401190549243786304517712895875213579164464063686140264778813117306464068145282 (-467683195038962974347/125000000000000000000:ℚ) true))))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 true packedTree6_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3166382659117341666951110546911133728792636552416711282420102327693311314702930684316330801170855837444411161420369920990472290584478396460779578536634936482159762871132176428710203216231720587645807226904019455995243234433519239273346054475383046 (-1823467849485250985331/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2965101610789390814386653392147175400593380835931162392321586640322413273082044847613873129412965101605511392797349962333753602581985722637568557623490060555256214661638116110473708972820277419801927852201292557095186538661706962103207775093874818 (-1867936911282691177941/500000000000000000000:ℚ) true))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 142 23 4 :=
  .leaf (decodeClippedLeaf 16 3217898071622163441229520405328236930522787503912159405638554124502882182506230267425970511350966333862626325865212684522219948325537032662328973398142975519892300258649998352240050027426429410129562587453960458799338575938189841219567163013222530 (-463283676622893903969/125000000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 142 23 4 :=
  .leaf (decodeClippedLeaf 16 3151737745902884076825227328908147691968277748876051776035975666459097582045595577616878901369761209337136413090541075354595868549268336994581998344540880954070957259180907768521137119345513110843181387541459766094439557793242400965259091607441537 (-187369668487664347761/50000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2518341622342400295559915109600000361288652509855848343190830065573728136363309770442067007934115862208785278723491196199272755240127048061245113576717121724802743221347390655357509894062247076250848409270491687532869517151316683769705302206308482 (-233561002824313768779/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3144877973961195651862084001016593650190052961177925289132984460155827827394184100379667588609088502067446135657615284225102489591539755917137663475878913966666795354666792915428882704621838546446030689366356065408551053504247974742186110788157699 (-938900474083071565989/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2163133419964988212155988333198160396777659456180837744880514057491703259222298469653780821404182250817933523501135511014667880275385004518135691828348167024271857991597993363867304288571535456261324120924643611904944757231509309970867307299275012 (-235317738401844440667/62500000000000000000:ℚ) true)))

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2560379598395863789378808854645317140929637055206705084962000696549745821085216179367239983928064647475958912675129680938528699915424921983948675553022076192725360998795469986681939431976138184274333388127181839765406064901583805510313746623991937 (-1846832028469010397387/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1907772951301185091906579785351774593354824866937257055310228477967736295342238928033322258737005109822961682106649918287714663752034808382538649204386291174635607299044372931818506484204969558088433924600862239504813827989826351657640995700560001 (-7245981846581364339/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 905378911046780346614835197393531973307898975384322226622647265431433540489409669644935830587434605808248581995117987499257780199304453063470155113404118185157980370677308874964263891375702032585157139308780238596947368505150839096021909959184644 (-375038243701379183949/100000000000000000000:ℚ) true)))

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 142 23 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 false packedTree14_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 142 23 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2761021819684827645131827548766753667085911780570745751597243426250728506429981380399906201110315182833854120152102663349027760429431155743171292060182325442721385554070113362689629263069307232134926694367285803762054939790117610543656738868883585 (-469502464202266037121/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1586549144029680391119701690442844612762691143211519534305908508992512514847632812037087222747228643200871498535514742697376534851770136777526050823289322888132216348450044227284603538779742929417815441459940562666305497404495585191290369159536769 (-231109043619514413189/62500000000000000000:ℚ) true))

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 142 23 4 :=
  .split 0 true packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 142 23 4 :=
  .split 1 true packedTree13_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 142 23 4 :=
  .split 2 true packedTree12_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree21OK_packet1⟩

private def packedTree23 : ClippedChartTree 142 23 4 :=
  .split 1 false packedTree5_packet1 packedTree22_packet1

private theorem packedTree23OK : packedTree23.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree22OK_packet1⟩

private def packedTree24 : ClippedChartTree 142 23 4 :=
  .split 2 false packedTree4_packet1 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree23OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree24 from rfl]
  exact packedTree24OK

private theorem numeric310Collision286S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision286S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision286S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_286 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 286).1 (representativePattern 286).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 286 = (![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision286S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]]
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
      (representativePattern 57).1 (representativePattern 57).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 122).1 (representativePattern 122).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 286).1 (representativePattern 286).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_57, @HlawkaSchatten.MiddlePrimal.exclude_collision310_122, @HlawkaSchatten.MiddlePrimal.exclude_collision310_286⟩

#print axioms solution
