-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag2MinS0_Box330Diag2MinS4_Box330Diag2MinS16_Box330Diag2MinS17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:37:27.607415+00:00
-- url     : https://prove2.me/submissions/dbcbc72e-d5c9-4256-9014-bb4c72f4508b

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

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩

private theorem supportGridValid310SharedP497D160N64 : supportGrid310SharedP497D160N64.Valid (497/337:ℚ) (497/337:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[877441284677360939472973551743173849144357620410049044651481815479495130260191121143954338344355598013690296593690121595978566755725435191925581798663818571830182324750594911004539214860584520890739865349488308630334197667271857710850224158053520082097147695848324580032154330221415957916850538445673291880676530910519858669806988348904145328347640016296359370958060151507938939409340836546539214990240639525748497,
  914790036044985755105490392045645808051794598997051958694614110104653458236024549170396985096536389425571748672089906640625126656390920303786277297792075922757212973485884347719329961311470857939620442273697976573581231207948101903330625121180634906152144018646413881886002751502783624944500046805357175783228436425488375278160165550017355367951934095611802151907063669622085744440461429288077319621059207817541032,
  960650717291817146531588423738274167755251333352012522407279456105725795924384755502527732958705086833607669267914064960482233811006728979249371923176863504912351540417143819258236992349934196512107662489731813520393898276372585389085505881372852267210455651215124576629515443870791126686123902434408847849886673177833897377721725360293807465559959363315692272136640848475585750416916989299915544583921416078755893,
  964929151062286493661610593530388180541650665475862998844415862601721652044592884226125229448735288411346476771302330539670707984970251526555221261731900723877219065811407365444270448753728756653776136270535533045597966651571992475970250968060416001291886062970923385000742691864674775471917404926453990689920125096550858255579872976428020820909565528039283139973188734790883741507820373984242486606222094832542887,
  931230433428821093011634950941695543172956714019923051329466898882614501531219255583004946602398335429679611060352945217394796043239930091608277072649116759272552782738509652127704397937805803765060453227431707173558610709028353310285416838231779675030806909676367408958888101332903296549301430515776614311329019590413077583963354664307608596896132273530912659207575751784525883550293679226093333146956702137713418,
  858729017512155829081244728102336521067411476104553353634637060356535488155575462549352121013348063650384275148697368558501400341056019022678087574715837616118580896526400789087562839671641404725745922100344268395898788657555145949993220158641832513320845097018133747291459974687738797907546632975634502749269417537761047609067860409656012600969697963210228154896962614751371832786378213678167632057681427550806192,
  369653177813561791272810915992599180609097614701435658857451785384245981416013920834858406257475159345929065631280365825284092683217487771448643454696209032876443114727997693556888460042392359816287519899716926734171655085236174278947854229671753118201643076974259655146551807403750811487603293303834131561109785997306868729354509625135558864207124307532072075244984980257150239504821728552825685987653247461130944,
  281929307561036729325837728217312690677924115932198280930699750739050980404768]

private def model_packet0 : ClippedChartReplay 64 115 12 1 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001697/10000000000000:ℚ),(9549/10000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(204591/50000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998039429929/5000000000000:ℚ),(722873/100000000:ℚ),(47739/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001697/10000000000000:ℚ),(204591/50000000:ℚ),(9549/10000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498039695359/2500000000000:ℚ),(361391/50000000:ℚ),(361391/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000001697/10000000000000:ℚ),(9549/10000000:ℚ),(9549/10000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998039431343/5000000000000:ℚ),(722873/100000000:ℚ),(40913/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998039431343/5000000000000:ℚ),(40913/10000000:ℚ),(722873/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(771263/25000000:ℚ),(408743/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993310325761/2000000000000:ℚ),(872627/50000000:ℚ),(771263/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 115 12 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269856047538035094003049428294466507400934144483084335906452433465802558866838708376495718024975667105155850995920413946395471577500377334505075285119892919178402624729467125862396225964357585954958407917161366419898227506553501926573678146719873 (-1883056455800391921/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269789758097677290069653080304335461544949581544542638621295934006541733221243849659734478730987879078775038687277318273679533208925193902030306820493086586029723029438830083017796884605419514234059496445181460493115892252605144521151415017848963 (-376603647359107593/100000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269423355913976849442963040435570154818655225517183483581827230358961799504032072296081637317875064205964382424908460601037219073039453026862477562348852914315696648904153740534978342748476625082667396062701405375496544030655814387701341216473348 (-1882807296088771971/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269731100408213206251275104904234049122441595985646165287468472347250544445748562016005688667906215185678316624097554928322793385623790703782861577158087059165175497681819330618774284828252882398181994326875713834859187087263746248989588322156804 (-1882984537243287381/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262493543773812219033064474195535070506085809760770150901626139702004000120401874842228840938082161427861363584650349594536817063716562096039515952875315606871831800750904871940905209495837521606377063128182550691467557058007476733169657261752582 (-1878816496588059021/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269650302827076894302388498383419092228865541897062650160654982942116606162736817867588722818712930536305316207687780620509727452434283726959683421285719956766252755705400386765899038266657514997399390468241550637078830897444186697016133472387334 (-376587592407747789/100000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269278170318473149808393547896362287621293653288240161224075311844585992943913526871710245859993475813253886548617027893882429306548896280898846604390634326363668586832545166029337233283583645768861016116588434978435323038606137917027214509900033 (-941361844209898311/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268919113369421870086960185573240374524815400384132877776178401541286048331462283367667677101892976918283797511278016095306640606193346821952626910078220718791365768630502018565784070714607015887604178932399607281624255275335492141432252883960065 (-1882516882112095107/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267841994616129060359274297777304056817077597241681328949397322622175749952712729291184674792441118300515880964272759162070448929304773322299771309379068551084094513672512477292536639007091000552020291179513638527617519615789593230542897831379201 (-37637931648582819/10000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269122279434173487476073286443409957651248641218265667786212036852885386368144804268744363384191717348871114715565112398869739674604528250871365366001415070132651229522052290152994609944821791923347739712147715507283852690467281125843193869127808 (-376526771180318583/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268801329145728396163883831216047588957629475922277837847868736392227866302625687866647585278203611585048613618765399356317895255783663782359745472037889727014565897588913313625368402077845821863002021603012937562867244688448334130190118106857736 (-1882449061593191757/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269817862736634560311594927672744412970275551348601698583987933823485729738229797283436333734802452936095714170335358804807028934169210092220517373176769389198190311924380476788816033756554436961860565572665076824122506618828358020936542753681536 (-470758622206769229/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3256562996109050080124288497500661254914428844892587024186234491842952001292067508818132966815339505233336890169316058594173960259585970508771080093764300921991641386221494308827332955155912459740607233200723510965736912360464309063156223142953225 (-1875401208527225199/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269765716780014866722727147910615097292836885717520850849583957977329006696397226140625224183342033219177014108862352500007708088829322312332859340602149692673710687477042734113979999318003999547882286650967716792495373929374339216094977092124937 (-1883004407960850357/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268284818496494059734555192600798870054159506157505642116154580591825478801515111302030358973269524727224254002140607719063020335205929555651990669182612509214443021740326347952190461896921989464479724026744154813400200049819861502595934540587138 (-9410757973262331/2500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267805034020503467057641610831050077984521005228184002118882076521373951953928814948390063604391785048797435279204903431232387313112903471016754033426729263484008015232086961170485344470083441734643941859122783480000631408081185769748387553251458 (-470468826590862507/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254047696039697259006602452084165374175327237393265860185290913591219147890612820565420804388296248949428545736519909225438428614289022500756481852066209435822582536339438802266670550110895117936434911334289355402922840592173630125644224399564930 (-2342440860695169/625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264947972164534162429893606125413839214596679532663214084687293998898885012832920303893788199828256788285903562953462145833231078960829898419578315099462708258868011125076263205176547420443871754052116533313922754875598460925518616001470614995074 (-37604599084952853/10000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤115) (j : Fin n) :
    Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough115 : ∀ j : Fin 51,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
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
  by_cases h115 : j.val<115
  · let offset : Fin 51 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough115 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 115 12 1 :=
  .leaf (decodeClippedLeaf 16 3269856047538035094003049428294466507400934144483084335906452433465802558866838708376495718024975667105155850995920413946395471577500377334505075285119892919178402624729467125862396225964357585954958407917161366419898227506553501926573678146719873 (-1883056455800391921/500000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 115 12 1 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269789758097677290069653080304335461544949581544542638621295934006541733221243849659734478730987879078775038687277318273679533208925193902030306820493086586029723029438830083017796884605419514234059496445181460493115892252605144521151415017848963 (-376603647359107593/100000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269423355913976849442963040435570154818655225517183483581827230358961799504032072296081637317875064205964382424908460601037219073039453026862477562348852914315696648904153740534978342748476625082667396062701405375496544030655814387701341216473348 (-1882807296088771971/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269731100408213206251275104904234049122441595985646165287468472347250544445748562016005688667906215185678316624097554928322793385623790703782861577158087059165175497681819330618774284828252882398181994326875713834859187087263746248989588322156804 (-1882984537243287381/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262493543773812219033064474195535070506085809760770150901626139702004000120401874842228840938082161427861363584650349594536817063716562096039515952875315606871831800750904871940905209495837521606377063128182550691467557058007476733169657261752582 (-1878816496588059021/500000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 115 12 1 :=
  .leaf (decodeClippedLeaf 16 3269650302827076894302388498383419092228865541897062650160654982942116606162736817867588722818712930536305316207687780620509727452434283726959683421285719956766252755705400386765899038266657514997399390468241550637078830897444186697016133472387334 (-376587592407747789/100000000000000000:ℚ) true)

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 115 12 1 :=
  .split 2 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 115 12 1 :=
  .split 0 false packedTree0_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 115 12 1 :=
  .leaf (decodeClippedLeaf 16 3269278170318473149808393547896362287621293653288240161224075311844585992943913526871710245859993475813253886548617027893882429306548896280898846604390634326363668586832545166029337233283583645768861016116588434978435323038606137917027214509900033 (-941361844209898311/250000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 115 12 1 :=
  .split 1 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 115 12 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3268919113369421870086960185573240374524815400384132877776178401541286048331462283367667677101892976918283797511278016095306640606193346821952626910078220718791365768630502018565784070714607015887604178932399607281624255275335492141432252883960065 (-1882516882112095107/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267841994616129060359274297777304056817077597241681328949397322622175749952712729291184674792441118300515880964272759162070448929304773322299771309379068551084094513672512477292536639007091000552020291179513638527617519615789593230542897831379201 (-37637931648582819/10000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 115 12 1 :=
  .split 2 false packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 115 12 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269122279434173487476073286443409957651248641218265667786212036852885386368144804268744363384191717348871114715565112398869739674604528250871365366001415070132651229522052290152994609944821791923347739712147715507283852690467281125843193869127808 (-376526771180318583/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268801329145728396163883831216047588957629475922277837847868736392227866302625687866647585278203611585048613618765399356317895255783663782359745472037889727014565897588913313625368402077845821863002021603012937562867244688448334130190118106857736 (-1882449061593191757/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269817862736634560311594927672744412970275551348601698583987933823485729738229797283436333734802452936095714170335358804807028934169210092220517373176769389198190311924380476788816033756554436961860565572665076824122506618828358020936542753681536 (-470758622206769229/125000000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 115 12 1 :=
  .split 0 false packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 115 12 1 :=
  .leaf (decodeClippedLeaf 16 3256562996109050080124288497500661254914428844892587024186234491842952001292067508818132966815339505233336890169316058594173960259585970508771080093764300921991641386221494308827332955155912459740607233200723510965736912360464309063156223142953225 (-1875401208527225199/500000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 115 12 1 :=
  .split 1 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 115 12 1 :=
  .leaf (decodeClippedLeaf 16 3269765716780014866722727147910615097292836885717520850849583957977329006696397226140625224183342033219177014108862352500007708088829322312332859340602149692673710687477042734113979999318003999547882286650967716792495373929374339216094977092124937 (-1883004407960850357/500000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 115 12 1 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15 : ClippedChartTree 115 12 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268284818496494059734555192600798870054159506157505642116154580591825478801515111302030358973269524727224254002140607719063020335205929555651990669182612509214443021740326347952190461896921989464479724026744154813400200049819861502595934540587138 (-9410757973262331/2500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267805034020503467057641610831050077984521005228184002118882076521373951953928814948390063604391785048797435279204903431232387313112903471016754033426729263484008015232086961170485344470083441734643941859122783480000631408081185769748387553251458 (-470468826590862507/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254047696039697259006602452084165374175327237393265860185290913591219147890612820565420804388296248949428545736519909225438428614289022500756481852066209435822582536339438802266670550110895117936434911334289355402922840592173630125644224399564930 (-2342440860695169/625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264947972164534162429893606125413839214596679532663214084687293998898885012832920303893788199828256788285903562953462145833231078960829898419578315099462708258868011125076263205176547420443871754052116533313922754875598460925518616001470614995074 (-37604599084952853/10000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 115 12 1 :=
  .split 0 true packedTree14_packet0 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree16 from rfl]
  exact packedTree16OK

private theorem numeric310Signed330BoxG16S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG16S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP501D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230402979873, 10230402979876), (10462475211877, 10462475211880), (10696203222509, 10696203222512),
  (10931573847225, 10931573847228), (11168574218894, 11168574218897), (11407191756856, 11407191756859), (11647414156524, 11647414156527),
  (11889229379511, 11889229379514), (12132625644241, 12132625644244), (12377591417017, 12377591417020), (12624115403513, 12624115403516),
  (12872186540672, 12872186540675), (13121793988980, 13121793988983), (13372927125094, 13372927125097), (13625575534808, 13625575534811),
  (13879729006331, 13879729006334), (14135377523865, 14135377523868), (14392511261460, 14392511261463), (14651120577143, 14651120577146),
  (14911196007286, 14911196007289), (15172728261220, 15172728261223), (15435708216070, 15435708216073), (15700126911803, 15700126911806),
  (15965975546478, 15965975546481), (16233245471686, 16233245471689), (16501928188175, 16501928188178), (16772015341640, 16772015341643),
  (17043498718684, 17043498718687), (17316370242932, 17316370242935), (17590621971290, 17590621971293), (17866246090350, 17866246090353),
  (18143234912925, 18143234912928), (18421580874713, 18421580874716), (18701276531083, 18701276531086), (18982314553977, 18982314553980),
  (19264687728922, 19264687728925), (19548388952152, 19548388952155), (19833411227821, 19833411227824), (20119747665324, 20119747665327),
  (20407391476704, 20407391476707), (20696335974145, 20696335974148), (20986574567559, 20986574567562), (21278100762242, 21278100762245),
  (21570908156615, 21570908156618), (21864990440036, 21864990440039), (22160341390686, 22160341390689), (22456954873518, 22456954873521),
  (22754824838276, 22754824838279), (23053945317576, 23053945317579), (23354310425043, 23354310425046), (23655914353512, 23655914353515),
  (23958751373278, 23958751373281), (24262815830404, 24262815830407), (24568102145081, 24568102145084), (24874604810031, 24874604810034),
  (25182318388964, 25182318388967), (25491237515076, 25491237515079), (25801356889594, 25801356889597), (26112671280363, 26112671280366),
  (26425175520468, 26425175520471), (26738864506908, 26738864506911), (27053733199290, 27053733199293), (27369776618576, 27369776618579),
  (27686989845856, 27686989845859)
]

private def supportGrid310SharedP501D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP501D160N64[i.val]!⟩

private theorem supportGridValid310SharedP501D160N64 : supportGrid310SharedP501D160N64.Valid (501/341:ℚ) (501/341:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[916935706922219043882901613143011009988469241576478181570851022170304338021359598006609479394509945901003093125475247614209447192302519640388446824057024704000508785533756584050399729229282155390944922285245588779805108256669985991152426605953210594618521985259738716842937294943378445186670438541038593938540856301827218465015594425568258371045519404964361980400279021133942659202927198749689227933668832793679386,
  346704659752805129569572201295781872037580521478957413801909159819850793924772603436220241924098346361978374851233697304344109135294685493821047943608668347483014270969442819284423590311542810148399835101704775514237990478905874655356512826806235904922662188690582801773788102005215884053821727447808230248694591266467687018680845239021129403067759295334584502402954081900716793571134563126539349202453904938232582,
  968817941462574028001726916297336615250503862125096202282709149762788994843934884086519142747991392231895299300549425039826039930494782492987977805277165299855242294407427912915098148520845844553292499726403154790190467321564128321430185030635221693320551603539873570753515337039126701670512863351945592981451325185584146894498116844522632033619171484591682660708554480092452088003717787577678252525907148570902537,
  966383735105243768754713994268892981022678703385127316908450330354889910214033040500143935449522756236745300316486854645480911783335383093953225092619755711090371997452082887092457492386953855864753905953154012674374998308741410635096635724440798535302645854053678145428698255308387216585251486578713332311434591290271907422079367577875284414858280016890343966302388918492744882967826975911520992661527869989663645,
  964067083439415620360737963567386269834703963983447877632736338293947119249911678927884667913625711314289849662559236701679449438095467631149772748085565382334447513547302901268992930972920319338192210785237213026489508205450213548650643785611407095177091265824882997663746507095470979262753683710833471301292924101797471490134339277711457574641562912065756452126506687168593607545375947949228144973430775038764437,
  1003429273513596998871178688802033765062109734727605102511210145079354898698185038168424407325098296189718372274940587824870141293557734285407256584810676308486796629274983573315014506501004798527872966720621478086888527033698716447811745542397185236434575872938241459300733581598612201422005027258122698596436455871024354269426667076797055912046420129256565401522795740471406572487733783236442326153260671676841214,
  879052129157086775546908342208871569350745848139130153391546061294436902359764651791232801393962591824559960802077478305958901222933419381125766484557402358003509070793385045531740625047990600466925211727672675291269818281244981836271171683788988284825712136963746189113784702878456255630959649327057040195259970922371453765518130279388758357992867772802967413754961329538984578847699413836342989336108315796045359,
  1332212589350731361956395372458228928177623876628705]

private def model_packet3 : ClippedChartReplay 64 114 11 1 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP501D160N64 (by decide) (501/341:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(88383/100000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(77071/20000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(624767990297/625000000000:ℚ),(85291/12500000:ℚ),(88373/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(77071/20000000:ℚ),(88383/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312268019521/312500000000:ℚ),(85281/12500000:ℚ),(85281/12500000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998143923933/5000000000000:ℚ),(85291/12500000:ℚ),(38531/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998143923933/5000000000000:ℚ),(38531/10000000:ℚ),(85291/12500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775518073/10000000000000:ℚ),(1481657/50000000:ℚ),(192481/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(334867/20000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967775522591/10000000000000:ℚ),(1672633/100000000:ℚ),(1481657/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(334867/20000000:ℚ),(334867/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 114 11 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314099703787556392832957865059562237148797103491636951062870221593057647213882863638916724103761066081776798602062297162679847541872034742192445297699655872969553720604523297076012221943744305179064787926174979133586952160541307086730357389009025 (-59164604719663892508843/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314013332163105299040766946854990144791412915053500049426969003561741443265046603627789843758810318467588094136362936364214656655415774681184238657175275404900565563654639740938445455901815310573138908621008282253292497377577268999087797984473219 (-59163063552079931141157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314180813931868516148190069534449752573722153239035321089669711066223387302213383240497802725074601735396113228762206505314045540842450436299193292840126001209693855229358519885962964235922977063391633068275053165940320762764533565319419110379780 (-591660525969617997/155000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3305779063652577320509867381963873095520311085927971625267510359002398419250069344099322789558698466222615318126175070039332566439135261275866820792007587931417996225412240612519749907469372071457007754441413561269903863531204428381876684736450821 (-29508030758235057551397/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313996037000670351179135278308809410156548484687323588475561141513254815296809443174029600736685746891568896121986727545135146918361928524060493014575751313212331543810369712999567961623404231943285935760046640283509407052159406483484618053406981 (-1183255080735577233/310000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313614188986662040094298014521995549042578813829825111446255143618750513667363971148793189207197266474114334742422382991642377898866037437479180740981956152224294166149429069222589708357588454986185273170503098209382376192860452834963073916227841 (-29577968327072120122407/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313291493553814529677665463791538149649369741416038261887233553303672792065895282074721271481444600731884474324205585768652689838443787071491188363895106457035549436238919554256845937678898686965464337852328869876771800808800681515136369423831297 (-29575087869256435233843/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312288895071196364710748532185388587013286127298368309631680289036838836438165601354418605587094440186984703220205473904048506892880948289798608329119541639306148475846482557990570487079714630289769754378419793311100044718445952008718824235356417 (-29566138454937771652593/7750000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313445300683604134051582221688180854889471686038471441483691866333239763076219030873423462680490149677222068229615395214815584639071808661318210129615576333770485220877590882741476518918737133740597590451372408491738441967560496484079327495864448 (-59152922558646925091157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313061394962018059744873296289273344493738422853233020123665967511712866576928137533098174349126360584625252327092855700558690197898142475337588812736970077677923806531281276875242185053185716042304224163125460120546874137096768467789623342891136 (-29573034173498775753657/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314106918787548210574058366151581347346647530868860851731613804624104641455729418812431745479618352436171920773997952413849334034172125911718530372646951744109275785388504363842254935556791887635825170630572656438101555275284347999961997646442624 (-29582367846787926847407/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3301008359795165607274580323810967334904664927720659666015754224524397258681602726158862863760691328841495511414750071690928387939546642292495953522162472828370191778892575757586336082010168029471254440017837928450417948575920862285983492644294920 (-58930892136317482850319/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313502916495813283371643255464862372237644234252453020992996751204360148954807237239098828774190145523833957686725304503105275040664601878315123469306351690146721280610309843600479333799435929726700975109623295404963121890801590044827573830570248 (-59153951634789620667009/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312487763392270388131600270967430418173946883607263374408922483098516345781577464737676920070977923283072587287279079597521828611857798649310269651952732216119309020979959104279836730789989971823329982402989110313202760608727006623601547633057922 (-59135828028090393041157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312140479656201603898034823966890426785245254373364802533675615848399369115585831988495426346692935482025306402851084375262494415903407578445454888859422498676699200424594961312108052258236070172637444944128862869027583698833877230148241645838466 (-14782406921592308752131/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3297694747325995242654133818278520769238290420294218394666069171836027288257062454277969033771495680598729620230945484161802438449798700079753339473361484582919226004129281286796467360802245744910639405110804462250300294036439234277924620697837698 (-58871737618108875558843/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311213234946060340184892802799057925612747138626837872944450139527108845648854145455744450104839546312649475474552281839647661184460033502181952870449232258507156516132589852603809183086944970358062201568746910474252378877286116617539169648980098 (-29556537390946341950319/7750000000000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤114) (j : Fin n) :
    Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP501D160N64 (501/341:ℚ) := by
  decide +kernel

private theorem supportThrough114 : ∀ j : Fin 50,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP501D160N64 (501/341:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP501D160N64 (501/341:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet3 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet3 offset
    rwa [atIndex] at valid
  by_cases h114 : j.val<114
  · let offset : Fin 50 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough114 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 114 11 1 :=
  .leaf (decodeClippedLeaf 16 3314099703787556392832957865059562237148797103491636951062870221593057647213882863638916724103761066081776798602062297162679847541872034742192445297699655872969553720604523297076012221943744305179064787926174979133586952160541307086730357389009025 (-59164604719663892508843/15500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 114 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314013332163105299040766946854990144791412915053500049426969003561741443265046603627789843758810318467588094136362936364214656655415774681184238657175275404900565563654639740938445455901815310573138908621008282253292497377577268999087797984473219 (-59163063552079931141157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314180813931868516148190069534449752573722153239035321089669711066223387302213383240497802725074601735396113228762206505314045540842450436299193292840126001209693855229358519885962964235922977063391633068275053165940320762764533565319419110379780 (-591660525969617997/155000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3305779063652577320509867381963873095520311085927971625267510359002398419250069344099322789558698466222615318126175070039332566439135261275866820792007587931417996225412240612519749907469372071457007754441413561269903863531204428381876684736450821 (-29508030758235057551397/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313996037000670351179135278308809410156548484687323588475561141513254815296809443174029600736685746891568896121986727545135146918361928524060493014575751313212331543810369712999567961623404231943285935760046640283509407052159406483484618053406981 (-1183255080735577233/310000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 114 11 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 114 11 1 :=
  .leaf (decodeClippedLeaf 16 3313614188986662040094298014521995549042578813829825111446255143618750513667363971148793189207197266474114334742422382991642377898866037437479180740981956152224294166149429069222589708357588454986185273170503098209382376192860452834963073916227841 (-29577968327072120122407/7750000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 114 11 1 :=
  .split 1 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 114 11 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313291493553814529677665463791538149649369741416038261887233553303672792065895282074721271481444600731884474324205585768652689838443787071491188363895106457035549436238919554256845937678898686965464337852328869876771800808800681515136369423831297 (-29575087869256435233843/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312288895071196364710748532185388587013286127298368309631680289036838836438165601354418605587094440186984703220205473904048506892880948289798608329119541639306148475846482557990570487079714630289769754378419793311100044718445952008718824235356417 (-29566138454937771652593/7750000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 114 11 1 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 114 11 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313445300683604134051582221688180854889471686038471441483691866333239763076219030873423462680490149677222068229615395214815584639071808661318210129615576333770485220877590882741476518918737133740597590451372408491738441967560496484079327495864448 (-59152922558646925091157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313061394962018059744873296289273344493738422853233020123665967511712866576928137533098174349126360584625252327092855700558690197898142475337588812736970077677923806531281276875242185053185716042304224163125460120546874137096768467789623342891136 (-29573034173498775753657/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314106918787548210574058366151581347346647530868860851731613804624104641455729418812431745479618352436171920773997952413849334034172125911718530372646951744109275785388504363842254935556791887635825170630572656438101555275284347999961997646442624 (-29582367846787926847407/7750000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 114 11 1 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 114 11 1 :=
  .leaf (decodeClippedLeaf 16 3301008359795165607274580323810967334904664927720659666015754224524397258681602726158862863760691328841495511414750071690928387939546642292495953522162472828370191778892575757586336082010168029471254440017837928450417948575920862285983492644294920 (-58930892136317482850319/15500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 114 11 1 :=
  .split 1 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 114 11 1 :=
  .leaf (decodeClippedLeaf 16 3313502916495813283371643255464862372237644234252453020992996751204360148954807237239098828774190145523833957686725304503105275040664601878315123469306351690146721280610309843600479333799435929726700975109623295404963121890801590044827573830570248 (-59153951634789620667009/15500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 114 11 1 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 114 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312487763392270388131600270967430418173946883607263374408922483098516345781577464737676920070977923283072587287279079597521828611857798649310269651952732216119309020979959104279836730789989971823329982402989110313202760608727006623601547633057922 (-59135828028090393041157/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312140479656201603898034823966890426785245254373364802533675615848399369115585831988495426346692935482025306402851084375262494415903407578445454888859422498676699200424594961312108052258236070172637444944128862869027583698833877230148241645838466 (-14782406921592308752131/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3297694747325995242654133818278520769238290420294218394666069171836027288257062454277969033771495680598729620230945484161802438449798700079753339473361484582919226004129281286796467360802245744910639405110804462250300294036439234277924620697837698 (-58871737618108875558843/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311213234946060340184892802799057925612747138626837872944450139527108845648854145455744450104839546312649475474552281839647661184460033502181952870449232258507156516132589852603809183086944970358062201568746910474252378877286116617539169648980098 (-29556537390946341950319/7750000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 114 11 1 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree14_packet1 from rfl]
  exact packedTree14OK_packet1

private theorem numeric310Signed330BoxG16S4Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(501/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (25/8:ℚ) (501/160:ℚ) (501/341:ℚ) supportGrid310SharedP501D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP501D160N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed330BoxG16S4Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(501/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S4Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP1023D320N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228180058446, 10228180058449), (10457963708681, 10457963708684), (10689337666808, 10689337666811),
  (10922288956297, 10922288956300), (11156804896441, 11156804896444), (11392873091405, 11392873091408), (11630481419836, 11630481419839),
  (11869618024991, 11869618024994), (12110271305357, 12110271305360), (12352429905718, 12352429905721), (12596082708664, 12596082708667),
  (12841218826492, 12841218826495), (13087827593493, 13087827593496), (13335898558593, 13335898558596), (13585421478324, 13585421478327),
  (13836386310125, 13836386310128), (14088783205922, 14088783205925), (14342602506008, 14342602506011), (14597834733178, 14597834733181),
  (14854470587114, 14854470587117), (15112500939016, 15112500939019), (15371916826449, 15371916826452), (15632709448408, 15632709448411),
  (15894870160583, 15894870160586), (16158390470818, 16158390470821), (16423262034742, 16423262034745), (16689476651588, 16689476651591),
  (16957026260159, 16957026260162), (17225902934964, 17225902934967), (17496098882489, 17496098882492), (17767606437621, 17767606437624),
  (18040418060195, 18040418060198), (18314526331677, 18314526331680), (18589923951963, 18589923951966), (18866603736298, 18866603736301),
  (19144558612303, 19144558612306), (19423781617108, 19423781617111), (19704265894589, 19704265894592), (19986004692693, 19986004692696),
  (20268991360870, 20268991360873), (20553219347572, 20553219347575), (20838682197859, 20838682197862), (21125373551069, 21125373551072),
  (21413287138570, 21413287138573), (21702416781590, 21702416781593), (21992756389113, 21992756389116), (22284299955844, 22284299955847),
  (22577041560241, 22577041560244), (22870975362606, 22870975362609), (23166095603240, 23166095603243), (23462396600652, 23462396600655),
  (23759872749826, 23759872749829), (24058518520540, 24058518520543), (24358328455734, 24358328455737), (24659297169932, 24659297169935),
  (24961419347704, 24961419347707), (25264689742183, 25264689742186), (25569103173616, 25569103173619), (25874654527963, 25874654527966),
  (26181338755534, 26181338755537), (26489150869668, 26489150869671), (26798085945445, 26798085945448), (27108139118437, 27108139118440),
  (27419305583497, 27419305583500)
]

private def supportGrid310SharedP1023D320N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP1023D320N64[i.val]!⟩

private theorem supportGridValid310SharedP1023D320N64 : supportGrid310SharedP1023D320N64.Valid (1023/703:ℚ) (1023/703:ℚ) := by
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

private def model_packet1 : ClippedChartReplay 64 80 5 1 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP1023D320N64 (by decide) (1023/703:ℚ) 2698925108445361326127901251030229481794859524479675774097919985430984654229575818660656857298403843761332635575891428005971518233976306064909515799615666834440635630015672969722597312510179422156041920739947900729517701609930915666746773072936976468670139506619009174711827212602178651755884527619317276865199205809618702965761310866162744891812003079462954037095215879606112283027755286004472814038145414161918744308823287101419885245459778970310529576188022022445165352031137069575350106866866489845379389050163662465256144157168270865795853076939167455290519574027559800604150349158341595621285566891384663050366382336468599118980115929458095356537423491998999420536867884334294219578624296907562743107455092365237312151381492920844582873912781127277364801458267922281361824446582895845187694039791994950757598615290741033799269597520914405463899078798236177323117494010713574119170574270606212067588505719487119433297730205969238746152234321255874441706103867060893753707739028698972533355633877296746804621229711869499077270542802821411719225808323950897993932246975071581121837323669614439519298059402096998399296113299800681495320866538033177014631381750464803534740990399418202995467457063678891930325100585814620020295957756344711731165025930617972067515715491164528836395111837922558496507794658726454629640759495553630350482392786351439497477271190043380727049187911696829818038239342856784722153105544920508864738094936121302825425824070047183362578008618226950126760094768950669830462011531398859141180323939111615845009573252828198169919656927334868597274805946889472625408583162032009908278185892165450993346427599498866802221498929982524602903903453957117984420857697174540883403534108495007904313850494532420774352829556257007344239331336628116728999338993345792765211329783661346877558923654073992974789397787208358672148079669984412238051875213193339273489078549487926375587844551142757298193453816240615141338565209369986942386573006681686494592635495660583291518936665951884531027169382151701060671243480525446343297631417838092329967779906647748506 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(81713/25000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623182739781/625000000000:ℚ),(530589/20000000:ℚ),(326559/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(81713/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970923834323/10000000000000:ℚ),(372143/25000000:ℚ),(530589/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001919/2500000000000:ℚ),(744949/50000000:ℚ),(744949/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 80 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432555026667813605298068230149370723901280788837554483184959164547311825440944988289803249366432787947131381042992489666851203769529142296902956159659411050507410288763009143311202033271857523508471534317783460029629229338730236488479378170360064 (-31313731488491652256349907/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431730198491852955650029779257692476864311946420365924027973531421932420723073935269151178464689241373772692322723963080998551563587375627704255801463419385351685440623667079491672768897179207042878278454762080773976410973526482012517525188948224 (-1956637883984793107145711/495031250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431355044539208777216177146817321309588938066513138582461801395812747584861592033122923948111600641223359931665798793598495280724833897217576545964764711819778328308628130718842161362562520010809033786898651952450938205975502897939455986345619712 (-6260556687315954916426269/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3430590567103251657644671346200586495963203877266130623527049720441373586898479769978414103044342990448324259730279666212742019443725693420371515958446679175137164553294084761593760188608661041488760153612067044240596588320224935473734721959276800 (-31295809216785006526318593/7920500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3431561909268216247271216752483055140248043459028485281756097528804516180672890551006089093273868818484567117556176642150345967227194442085373822891958003023839878465696967880724468208384045571281907251269833163215489817623869493417202154210332800 (-489135477473668620037791/123757812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431277633059151952210012871253312855581340736606800421116972501165920549583641692036507987179676071116989439058474489365130894485110358931686417128874507194576538193333302863444018822280962058309924336848291364597010854786608138209550116632862848 (-31302077202322902298787217/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3432395385025395069553484843948487373000791228463124066802386269048083200009725524023162770114754244029172241352414226223511692692901701700032415933340637453375517941751002629614725526942199354168321266885750683635664952710683058658535744210108544 (-7828068557343126085045167/1980125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3419506217314363793398077384183964210808465655288436205340615736526752023764312806253485230555149272936122059432895170005828045224565471599449533998507267246268380387851669813040028961603631195830346162975218935903500468847749212387252327824929026 (-7798672954162544180203011/1980125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3431440061723228094392220816434351465478239970514023092383292523837501218755910687851318288802113322571113772893051577277178679435032823786485853586089954480226560730746330895029494020048888775539080716206634767198685857743107381055903904926183682 (-1252142385520220968250403/316820000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3432554427588391667740226758835937957576109056084825020320719300706441495739136329342731641689603497232485680534544643370048956412659842576937332918279456596899752450386091358259237411103502954986657053421134574172103823610131706379640992061636738 (-31313724827081431547048031/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3426306185501606873115279777375934779733500481228195639661340202956540436489260342833776724063111277069949774736157585091164482758105271625743516037278667447064238132886847623086327596845160686513322720598307083647393146081356833752004165925015682 (-7814181290367568238840511/1980125000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (511/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤80) (j : Fin n) :
    Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP1023D320N64 (1023/703:ℚ) := by
  decide +kernel

private theorem supportThrough80 : ∀ j : Fin 16,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP1023D320N64 (1023/703:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP1023D320N64 (1023/703:ℚ) := by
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
  by_cases h80 : j.val<80
  · let offset : Fin 16 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough80 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG16S16 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(1023/320 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (511/160:ℚ) (1023/320:ℚ) (1023/703:ℚ) supportGrid310SharedP1023D320N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP1023D320N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG16S16 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(1023/320 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def model_packet2 : ClippedChartReplay 128 71 5 1 where
  core := ⟨⟨(3595839/3100000:ℚ),(395758029/170500000:ℚ),(877/1250:ℚ),(302650986293/1250000000000:ℚ),(1679669628103/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) 74871782012464593720403261325378668783094113660250626310307495520913072641258769522181091020245959639071968748217130230878742180071664997154869395178996268839802003353281462753667172779688270463563292094446583863403429535522499559678803493941637039967611285309567658213298291466509407531350733762189086142790139832128585946976450174433219730920025910743798973018325473887597124671197422849012369063183095529338007991089808387600597750365679378421888721214250844556434554256411308313507934856866526909115242861243541824164462458435736834204227651602774483779783117251547134338454318885401542513066485708000829011753128633247169796779535479007204083730487867504774260378130921719068638377465403373485457601188760463453872068646895072025793865998528777832982077552353939445659154178893844502854618731547378765871760590718440734479596238228874825732013351347098719045885395962757339726997574982161577613153442588871616167290283395347838798018549036999709171428145529885074685267548561328505166312235287253739860159507700605434171736184627318376592497010422662769337510904065306784538421817187496444480163737921667590439302315983155077296002611047117628720241548890027259837360828113424174560294303088658536277719128209817822852685001786591111974889388876851690021006296836875853969254724960278237095360186127653942775716224816453729927084718950419181128340523841516299508492522890780702718926018104345793943765409859255450109392702362473049842341062503837730351122906681197342196407257606011711554227551537209799818509694182959053202295734951710565850711936111097994188122706803888138705110254675711866889687562651298101025427128563675335095698781515474172031236635756235226595801492628482898959101043171946768783640958330814164743753939977954793062905732202242971853679178749793856618153126718605164896512410422197310509748455552906030328880 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000341/2500000000000:ℚ),(162209/50000000:ℚ),(162209/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971059682173/10000000000000:ℚ),(659911/25000000:ℚ),(324129/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000341/2500000000000:ℚ),(1482031/100000000:ℚ),(162209/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971059684643/10000000000000:ℚ),(1480719/100000000:ℚ),(659911/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000081/1250000000000:ℚ),(1482031/100000000:ℚ),(1482031/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩],![⟨(12969827437/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩],![⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(12969827437/10000000000000:ℚ),(12969827437/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(118929464999/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(118929464999/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(118929464999/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(118929464999/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(118929464999/10000000000000:ℚ)⟩,⟨(118929464999/10000000000000:ℚ),(118929464999/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 71 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3437908530614817597986410419683713496089837224111230021796969638681525015017368156836536147017716188548753382053154957648436092569811500553414643685945407987185442760450110142493771272060373188511231721832717684013598086706965383601264667549982976 (-7671861216766603357233/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3437329090579373113400510727318667061636786088100959100956134391350747737604798360596885360641585440587437987453428741888764628421994433253434209930822735281985461496043055603579036320205330361682621686017404256298827498772355682015716390799630592 (-30682272357172213499421/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3436698598558426463865823728933325260245018288323026236935124110023071681557237768068676510007386812418927819300031706383104268561105429649915425104495261663850017972764759947688755918566309814197667087985218539754374952147585288593598672003621120 (-30676644538350489749421/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3435965169064672484817141156572543295599118956277959501781593494869403598621936516047317328518731329110781210245169568659490685252120360198296001805429993739354108278138363167141292832257932285336830030963377735400885152317265096536628688879051008 (-3067009792048487426991/775000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3437035723991257921240922291896030132200737392465319187055192359594371538569244493711230798468204769538254396382220095206876390543550130871232509239473328394292049103479319787388325913277623032278232581378853830517681348857900256580841985285169280 (-30679653939523578864777/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3436989438594198318437531451044128910333518976521229379055202516447246599921847086105038752230656329692777320882297361461121468401456511003886760406030306128654409408472582921669220926099517251506920813187603323990527503738135080796456776017096832 (-30679240555671903339777/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3437805176391107872389617661879903808095020424560565743051918504264964461438192391661831418326123384051693011625409661333109807519767316880882204163865586241070096407463835815506271178405027455036481555866600004997820433764392380306308603740643585 (-3068652332263690586991/775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3424949296658378348417675855184073738089576057143186512711503699374769952968862117295607140686086072153589722305026605644338315146894627185856333241809866504338323548638346705368457184371813653918978613138451525086050143909376433434256217991766274 (-30571767823031510481291/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3437823252961484464729432458866292097110496494500992387607505035930691680939554592854982327413067374780354653767858537026502431855521595774880171363494958277197028819500792430823492141844217816405910330659782342447528648381445921852441845473960194 (-1917917737687668833163/484375000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3437840886734028058118474354250020131750935558204709105252866832110339248015214052074049089296549099408671457890011205662387106872320001771617401765797030630727700457234378384006620465977906692014802290546756107973605478906261476012859089649299586 (-6137368162887719945451/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432709979862583534196426806259517489653610149330638668213144200050973488496268902277537834180716728560194544932047251839400117698507482603026534713243555071091040071576249263342091761746656205972511876287934375621160692538711866896153260019777666 (-15320520616538299839807/3875000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (1023/320:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤71) (j : Fin n) :
    Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough71 : ∀ j : Fin 7,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h71 : j.val<71
  · let offset : Fin 7 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough71 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG16S17 (p : ℝ) (hL : (1023/320 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(1023/320 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (1023/320:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG16S17 (p K : ℝ) (hL : (1023/320 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((395758029/170500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((3595839/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1552650986293/1250000000000 : ℝ) := by
    change (1:ℝ)+(((302650986293/1250000000000:ℚ):ℚ):ℝ)=(1552650986293/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14100877518447/10000000000000 : ℝ) := by
    change (1:ℝ)+(((302650986293/1250000000000:ℚ):ℚ):ℝ)+(((1679669628103/10000000000000:ℚ):ℚ):ℝ)=(14100877518447/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (1023/320 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1552650986293/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(1023/320:ℚ)) ⟨1552650986293, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14100877518447/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1023/320:ℚ)) ⟨14100877518447, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S17 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(501/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(1023/320 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (1023/320 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3595839/3100000:ℚ):ℝ) ((395758029/170500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S0Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S4Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S17⟩

#print axioms solution
