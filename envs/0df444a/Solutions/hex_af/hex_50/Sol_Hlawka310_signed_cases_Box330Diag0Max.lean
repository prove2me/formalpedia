-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag0Max
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:58:33.110055+00:00
-- url     : https://prove2.me/submissions/ad90ec82-9137-4610-bb1a-b83b1f09293c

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

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩

private theorem supportGridValid310SharedP25D8N64 : supportGrid310SharedP25D8N64.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[999412367166703883767789572226987286386655482381102950137342987618809129066723001711214896221389675546434808275242107141438355937653699553169670123912410687890909828297452740540135325303961252860452092057679583419111143240616668432309512086239772344561493323773408578371860536032476285777007036752096485079650516549480775935113972533401971420118298983473735033106698286990353624633875217872164451020680018684444435,
  980963317036024395831673392888770903340059156188251483484605422711657123482557813189769663395709631909898487718383472752079878764864185998399534557622930872413218725520517377206586723980645515068115750126383039031344296771002969561059285419503187655463968289730937800619837126915356780265422112699592298936398474133456769506600722473344255292040730558179452240652751698545001227330868667801736539655812669091327920,
  861175726227132497815282736900941804682807108034101218288265126376283908587971604414197948317130915068159145415436955691846077010612730883897378861299005164085684628495341305442010853164853689294788750996865493916781985951033205606191549437235010386727478353698306829854700766580840990941805276175590695004472802721683073959578790157538880729667670049706142326318978630603639008335177097965223628210280125765106549,
  399627372712685110051640846401233841254984258420242043855878001837193529260798708914723226511109581398479327867078161037416273791368647946341660177324226012076860339397552879985540619200676727213161784920461532983886025615994476418169789355735092140893070993617649356732905591453003395492071148122189505453508571047373112731194126925080723968727322597958776050576472916812276674948450405441582779023851006820598973,
  398234797635008377282386010388942302872966138962775560821706726390188397288089411301476303538080959015914199697306058657383538742923591347387141722634508736608907219947887335867487043297517809184218911695881641880075080413851957488288654202233300674150103695862294288206622455937567411051488002146519152936496939004924136273864667666242290478308838813685934931371094775262902301491073168463958099870452212329257054,
  988487621452943806177692317747271427759184441850997179631638193279358976466289122199595239004481776141748113190982230564455654678840372696196682037873192592545482735339550152402768973930065667801106807852802276766368725877543006057720298419894415168757339776835129066024569609546121400034082032615664042715101541598256621149278984096004406547593167024272797443216428033600338586811399117054024829899816793559654549,
  400988344313269655210705516666906498982764917596514367834858391956957609480728116995955613194073677046562836523693207166236528399051198578218707116103703644878001244799564464331315880834396597820881356942260987119571992475201709550388540895795623354767651182268743898213678875855710668015591031712198623917229141733352429447263359616292864878253933502459041899822086378574015473979698867861137296922786628527289788,
  851780801031080801801410546320389341211720807643315540939064995375159826434381973170440812400582302511018142655839791263967987118240822366652508079509174418552098595700488993822200152956857581369369112419617856170876623965957592351556022017068438281332072639246480847471007944769817015266202713632478100386269032429299438223515756643121651121092090691243013358928014409801179423382769744219344617573235823827011691,
  806563006503815665319759816397833064216588173068842468822706835295834761213080146046674570071660122999278577450111614954947593164778392168892443436713882685768582339719210323235588537611568888278772620702947317597875567776594186331560116548142418175509605525654898823385553703112934172072543091058238377835638134132086508762734327797754]

private def model_packet0 : ClippedChartReplay 64 141 15 1 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(204591/50000000:ℚ),(1747117/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(204591/50000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(771263/25000000:ℚ),(408743/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(771263/25000000:ℚ),(23847/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9962639485731/10000000000000:ℚ),(771167/25000000:ℚ),(361049/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(408743/100000000:ℚ),(771263/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993310325761/2000000000000:ℚ),(872627/50000000:ℚ),(771263/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1241647488167/1250000000000:ℚ),(1540883/50000000:ℚ),(1540883/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1993310325761/2000000000000:ℚ),(771263/25000000:ℚ),(872627/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2494859852679/2500000000000:ℚ),(2054029/100000000:ℚ),(23847/25000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1988155210023/2000000000000:ℚ),(164643/4000000:ℚ),(95131/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(2486513516959/2500000000000:ℚ),(1540883/50000000:ℚ),(2051833/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(2476883602443/2500000000000:ℚ),(153677/5000000:ℚ),(4111699/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(11151516699/2000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 141 15 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3259576704210329655921374310424203853006631034109805205068773035710544738482914433387391329208722069630348037810002642584425919387612762014539233069160152906041654864429836478249772293843056668997052925899478832240074290669118873097298524344582400 (-1877136718181201007/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268855741185378226206191144038800846848193726234751855631986528668017125643684568445831002248069381544524965634687210747735044934332685531483832794178331442005647804592462556485294617099391362523478090186079164478429051176480536261498362875064449 (-376496081421447357/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269160907033408066293894988522173820342765323078438093114602462205830239931797201572791928258990837397371166295767924268138163370606080196224943629242078961305782199919589344585195605367305770546331108187617916136039092739606544504254346058170624 (-37653122302148409/10000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269834975570550484416844321456867656706729511296508473934350467413044539967964192535167672729717339019705250344346704587675845347191619759179414332150698388734055950324551728934794128764037268309576831643054650093258802731975020401658295784210689 (-1883044285631345373/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268903693586045325187617258095178583549611521003265952609413565744433043584136104053769112697945389493505717035867228206641958521862172821558612327328884597639179940987232340193329132662848433985449330350106844770426409366269390588078977908691073 (-376501597586054547/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262979553466402239788927835038392918456437679727015771537769060073856061673057691341151680025434276416954668780864693217872910768519026062371088995285216634101093116245724608078866194597121597330159066157933978744363921168559349309537927828480129 (-375819272419117047/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269876390191441846171703195133675523167428074570426356858035195776067194836740938898274147005739883032994088128920839494547821664827600940692508094110244241228592123141429939966510998939180174672974248648700996836794186731686752612097904627728513 (-470767049418797121/125000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3258249482821941439490347471103819610268618360784077837628628652261152703843786999298215818532404692384581808397646222711367300571323157746223240844987354117316959115356607212527731129370581134928189397268610255142062280901960773982257894758948993 (-1881561199290185199/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269366391275051917030139281228167889887840408959573098687835684460918447293610275844549386468201712810302840882186698802017097205676517145648711931250492472916603368336008763287732546954580074573216394801399898859587472126996074414717194226008322 (-1882774473407051457/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268314538045196836963505364678166010770782238258663717491082468333666743542559493964458449638580647521756606650356704329161565769867905139212377740029079258059581575410229057933336275596305659453795086805459496466452058332842376801224079261048962 (-1882168688651494293/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269421819145025681338899360538999068126630804194509745376621470468691250822344118575721909698237078798842094622233772109301883915830676220604930841213816152296258490019325997027876047346282399699662161574050005485372340089014060336665332406976777 (-1882806407313721593/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269396814090902036176867983220758439351777621742080526951782107229983466881447413307223556048926165853940130599439405662054051037616004684225337344854407818961432846096946920988325451440691068673164756055635616043680845937141823038712437740339331 (-18827919443069757/5000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269580653332571541071876199318705296309814823874317534938050360261273653334182521213075685057193693765505480809251185019046661459756258250340641000410658932412052067849589521496746244917100267057609923714499750988337976294444424373185510192873732 (-1882897877383219833/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268823286708880264184041641828113008295819688145408091933357572080163656257939656729077422676782723367903462802870520865729624824310527934561482256537120288709998901807705067549068233749351530897114768099582414767106588959614091885721571517432068 (-1882461661514739213/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269653688928156460454422182589395113153983463006626411216238421367119284966904556318012602402727973716844666126688510307690624848452680720824172463226432982237046903433533108857688803621381644350126340592552981216747226587810574106278356257243394 (-1882939926141499467/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264598604673954604755513557060161976584468903692453090061397387003132839028540645813708848118403110346884589303640416448057738456405974834785297386855635407255515891890015269893728791040684523887480729552305214245993420620906165390490283190157570 (-1880028767610151233/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269415463693769407307371038757531156501523169021245175650776471052061375802558888571403040923868404143420616276983857151696783879535283565300672091406839602007372496807191776587606715871977828976077816169613394332003007270221761749829553260441730 (-117675168771175167/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268856887250358950370580365807821431374064614615249947702254846228305651890625569263457165398150209749505204198716996746158681844635032327586203801996937164629245556833527586164142629633277652848174385250024495674993016857389469361891512858607884 (-376496219343332877/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267562563136301019426497487051909626643430767748185375149395620116950125401847162073679380047128912700949416819658415261016330850663628207508279779738806736200685265672465797720563590065677826321338457376713040470001208704146797397725909961752706 (-940867845598240071/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269277753567571607488081067487632420971315933634706225345619795157370791349986322965667310531360717830548847132949165556063637977232270947594383767765548450209201893019619574108948397289171524308166866228553139367247882147398779323638260728496392 (-1882723406382723723/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263640312021610593883738134395403425535778494287571086338851840175463416150388351585825622012204279081307861247385261330221252570707366646078791071781961420690147791487801911454587984383443130368111635069990174805388002737980942225940774897221896 (-1879476894963220839/500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3260015959661095310828013582329053196048584457160425260752794312588938537352075290773591072046816962440578075541016643439448155458886451246592518555564417128678211991493871629478113011170768151525484868032090778590888685134700959305153825862484233 (-1881888516201699627/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269672520859543053114200136000962668285912240532712143042255743614376358583830251490573288293376904889236485857371144231166408060466266717335380350367937400257888566813850649567582298270419106291236028665068872953894994022365450497717933180879118 (-376590151590915597/100000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤141) (j : Fin n) :
    Fin 141 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough141 : ∀ j : Fin 13,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
  by_cases h141 : j.val<141
  · let offset : Fin 13 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough141 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3259576704210329655921374310424203853006631034109805205068773035710544738482914433387391329208722069630348037810002642584425919387612762014539233069160152906041654864429836478249772293843056668997052925899478832240074290669118873097298524344582400 (-1877136718181201007/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268855741185378226206191144038800846848193726234751855631986528668017125643684568445831002248069381544524965634687210747735044934332685531483832794178331442005647804592462556485294617099391362523478090186079164478429051176480536261498362875064449 (-376496081421447357/100000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3269160907033408066293894988522173820342765323078438093114602462205830239931797201572791928258990837397371166295767924268138163370606080196224943629242078961305782199919589344585195605367305770546331108187617916136039092739606544504254346058170624 (-37653122302148409/10000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 141 15 1 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269834975570550484416844321456867656706729511296508473934350467413044539967964192535167672729717339019705250344346704587675845347191619759179414332150698388734055950324551728934794128764037268309576831643054650093258802731975020401658295784210689 (-1883044285631345373/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268903693586045325187617258095178583549611521003265952609413565744433043584136104053769112697945389493505717035867228206641958521862172821558612327328884597639179940987232340193329132662848433985449330350106844770426409366269390588078977908691073 (-376501597586054547/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262979553466402239788927835038392918456437679727015771537769060073856061673057691341151680025434276416954668780864693217872910768519026062371088995285216634101093116245724608078866194597121597330159066157933978744363921168559349309537927828480129 (-375819272419117047/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269876390191441846171703195133675523167428074570426356858035195776067194836740938898274147005739883032994088128920839494547821664827600940692508094110244241228592123141429939966510998939180174672974248648700996836794186731686752612097904627728513 (-470767049418797121/125000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 false packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 141 15 1 :=
  .split 2 false packedTree0_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3258249482821941439490347471103819610268618360784077837628628652261152703843786999298215818532404692384581808397646222711367300571323157746223240844987354117316959115356607212527731129370581134928189397268610255142062280901960773982257894758948993 (-1881561199290185199/500000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 141 15 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3269366391275051917030139281228167889887840408959573098687835684460918447293610275844549386468201712810302840882186698802017097205676517145648711931250492472916603368336008763287732546954580074573216394801399898859587472126996074414717194226008322 (-1882774473407051457/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268314538045196836963505364678166010770782238258663717491082468333666743542559493964458449638580647521756606650356704329161565769867905139212377740029079258059581575410229057933336275596305659453795086805459496466452058332842376801224079261048962 (-1882168688651494293/500000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3269421819145025681338899360538999068126630804194509745376621470468691250822344118575721909698237078798842094622233772109301883915830676220604930841213816152296258490019325997027876047346282399699662161574050005485372340089014060336665332406976777 (-1882806407313721593/500000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 141 15 1 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269396814090902036176867983220758439351777621742080526951782107229983466881447413307223556048926165853940130599439405662054051037616004684225337344854407818961432846096946920988325451440691068673164756055635616043680845937141823038712437740339331 (-18827919443069757/5000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269580653332571541071876199318705296309814823874317534938050360261273653334182521213075685057193693765505480809251185019046661459756258250340641000410658932412052067849589521496746244917100267057609923714499750988337976294444424373185510192873732 (-1882897877383219833/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268823286708880264184041641828113008295819688145408091933357572080163656257939656729077422676782723367903462802870520865729624824310527934561482256537120288709998901807705067549068233749351530897114768099582414767106588959614091885721571517432068 (-1882461661514739213/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269653688928156460454422182589395113153983463006626411216238421367119284966904556318012602402727973716844666126688510307690624848452680720824172463226432982237046903433533108857688803621381644350126340592552981216747226587810574106278356257243394 (-1882939926141499467/500000000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3264598604673954604755513557060161976584468903692453090061397387003132839028540645813708848118403110346884589303640416448057738456405974834785297386855635407255515891890015269893728791040684523887480729552305214245993420620906165390490283190157570 (-1880028767610151233/500000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 141 15 1 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269415463693769407307371038757531156501523169021245175650776471052061375802558888571403040923868404143420616276983857151696783879535283565300672091406839602007372496807191776587606715871977828976077816169613394332003007270221761749829553260441730 (-117675168771175167/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268856887250358950370580365807821431374064614615249947702254846228305651890625569263457165398150209749505204198716996746158681844635032327586203801996937164629245556833527586164142629633277652848174385250024495674993016857389469361891512858607884 (-376496219343332877/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267562563136301019426497487051909626643430767748185375149395620116950125401847162073679380047128912700949416819658415261016330850663628207508279779738806736200685265672465797720563590065677826321338457376713040470001208704146797397725909961752706 (-940867845598240071/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269277753567571607488081067487632420971315933634706225345619795157370791349986322965667310531360717830548847132949165556063637977232270947594383767765548450209201893019619574108948397289171524308166866228553139367247882147398779323638260728496392 (-1882723406382723723/500000000000000000:ℚ) true))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3263640312021610593883738134395403425535778494287571086338851840175463416150388351585825622012204279081307861247385261330221252570707366646078791071781961420690147791487801911454587984383443130368111635069990174805388002737980942225940774897221896 (-1879476894963220839/500000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 141 15 1 :=
  .split 0 true packedTree11_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 false packedTree8_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 141 15 1 :=
  .split 2 false packedTree7_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3260015959661095310828013582329053196048584457160425260752794312588938537352075290773591072046816962440578075541016643439448155458886451246592518555564417128678211991493871629478113011170768151525484868032090778590888685134700959305153825862484233 (-1881888516201699627/500000000000000000:ℚ) true)

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 141 15 1 :=
  .split 1 true packedTree17_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 141 15 1 :=
  .split 0 false packedTree6_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 141 15 1 :=
  .leaf (decodeClippedLeaf 16 3269672520859543053114200136000962668285912240532712143042255743614376358583830251490573288293376904889236485857371144231166408060466266717335380350367937400257888566813850649567582298270419106291236028665068872953894994022365450497717933180879118 (-376590151590915597/100000000000000000:ℚ) true)

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 141 15 1 :=
  .split 2 true packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Signed330BoxG1S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG1S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Signed330BoxG1S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[376258382131583669012470321638028461774679897149398268720075907320673135592457240493923292562960319510521834835665885284951548946820920397672613559278581267003518103706465428531404375498677485026401077150844414814056016246703623615801069477160579064562629337956444886311780252824374526449529134598702278343906691973219805839863641101016463126758881330320246927082340528328430525662692492745334304813611302535375051,
  941881253774851251028292414186143020172070614510872944186090433022352143753840963067035547840189739883923260514353140824009055777186520435789686920043049938819398910206539497250113233213212114086333955705458167797650732830740997322561590078559313281407265821550627363631755386007426764188748602827110753325978339750576695110796800691936621638067168377341599267217228618256817467759069380118081676436888469654252101,
  860507911933825765439612262759240031443131115331822558657565971055045185708503506510140595958566919843038372953615171468259394941734269844000980257436400837201040824732998256889976430253936116674522696244577397308394373119676744829223028667518532911529757038097901017003817173505739404734512245175208903439290210189750987252235884796605736185511697656385476450945004909324568619077985939775470008203289544777624074,
  961773263944800846956787018816435461500511010547787913546538502498641454559469995359466093878178297595932787082244891079068114089128085745377208023316837506666212025037361560940039920203767675440793423603403477868353376622595789097826903985770542380489256620382660244729231846079090213428849105477866247282536770405267140053257958724282849642227892679632923547827516596512485269739439586792191763166391878754458958,
  940194822701946409678337833348900207647845662033780602673086827384920528060947967335828767085126052902642497217562773072893406886267368373284520690834210069893517977745531920483062314150862478670020691307556736897517643161812204210134599287192083974124795112350751536166093588705012065004366129686488435397864850914005412961471151996578978723568545294593850810397031657634897207564584530904159263977373077880275203,
  945369335929095558983411381854328315597704767443869321262186989813283293554933728090457329503613818225255213411407047358586173118244903604256276799432259367943018779076798190900950307396204422668035385283083263264332489403989547371334554436445509667565272251792781670886624617460233114573015755224434579400143775361514994157170303643953087975032919454678708581576966036293307841474092838497827981344132957572090179,
  401598511725871605947179122115060838364236586523095200615594610577554766673662751143282984510839648426804990850751502486422683506933431403011537094491444165704472114052765034079854241128432195264692369136873536842579700937802676619960735736794514928000564681271249031258889368786335366033559326078691697891441420862245079289317916345943253028463562908806904470070676120332189095257115139234276620664957497252674601,
  994288970225097398823106896574879182985400665399832858136053631099560705100705073847367332432454771991794432704277771224115708492930697766111932882833635000052838631676967503395951927890836137632876892632062958713831473054235387735961802306055799092452707387479315394762303190534791827578253116165274714010620591621994463773698650327620953437638039505250467792428572715524748404465865387177064172162055407040794890,
  102317966103690468944868326414262469783022246444001312967100616749377132829031]

private def model_packet1 : ClippedChartReplay 128 131 15 1 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(77071/20000000:ℚ),(334867/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(334867/20000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005573/10000000000000:ℚ),(77071/20000000:ℚ),(77071/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775518073/10000000000000:ℚ),(1481657/50000000:ℚ),(192481/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9967775518073/10000000000000:ℚ),(1481657/50000000:ℚ),(88293/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9980290580573/10000000000000:ℚ),(1962109/100000000:ℚ),(88293/100000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9942745394447/10000000000000:ℚ),(3964519/100000000:ℚ),(88063/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9964071491587/10000000000000:ℚ),(370371/12500000:ℚ),(68163/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967775518073/10000000000000:ℚ),(192481/50000000:ℚ),(1481657/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9967775522591/10000000000000:ℚ),(1672633/100000000:ℚ),(1481657/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935621337929/10000000000000:ℚ),(592061/20000000:ℚ),(592061/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775522591/10000000000000:ℚ),(1481657/50000000:ℚ),(1672633/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9948123787929/10000000000000:ℚ),(592061/20000000:ℚ),(1960109/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(4955355977631/5000000000000:ℚ),(369083/12500000:ℚ),(3960501/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(334867/20000000:ℚ),(334867/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 131 15 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314238012993175942581232737089366217448621934254469098302990542225836241585289903465678108370388969206842677056612757182087177120066369146741997480719013585847706678650014452617162758032451917094747654290792445952939710127670706598323074658017409 (-29583536727153475541157/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313929721513380990671171594001192232810284316318048221857480375453499429972359290111888082942583549847208813125883292254293987126011729366371012209539689866750142846453126633703439769398319668589163326062564925898932356991277033947447932794458368 (-59161569234609071935971/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313762317885411432065521141140503814532200944232921605237506918537954761581208996973165072097018398057800192279153658744318225917753824382532965555276949962632146919866211400074491928169615900127495264128760150074582139510930678509402096761590018 (-59158582654180080160971/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313127189510679361245312150265608606706359285154087099997943701728526178384619218568860844734011628240876536444657407092769904049885604354677945266006527325694016555717365867202379249412817155496594848205814767036668001753785010412622377275379970 (-29573621194754938477593/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313644221098541231664468528198047946224796718949716456315764026058660333520313270029974911567854415399641353711666076256471112819464339741216773721409486455453421089653653505238421987061470555481732996957001883263244195946659105284200270689489154 (-1478911838239001263611/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307389363091186243553479200141335111604597891876612052295359535024887353045247300625255338155293904610340534345741486353827004870992683114178684748138181444876817950396073034059333482604480624922717676015617716606988387484342831128790841267081474 (-59044809441988524203283/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313618069979437517784318832452401996168937681320819776101317250322395171219930942748257243902637681226016381898881919711813524521945271473391909555181624853422898639358483108708819443073087909693416617670801517915302621948903882999050873390313601 (-36972504085631253/9687500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313108201297704830004782562798215582358497134928697862977543065475434866638683193485897036008827007064113027366594839147013403138487308511030354155842831257380983434100451487023466854215464105462179996194415751574303674035393297050038619481264257 (-59146904270790113553657/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313442383427290166527117236521139563538716294543455511956977242499350552850982094682568698190833174312695978931979760081711050442205104613263281054770727610407742613534263660341407453818222545578650808693490882500144520172099936020603560843935873 (-59152871077715317053657/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307286790275417930473300270699272532430955465187175757751869102918307671196980559126223099253531387126579789076929289891211620417512781251569471516629796735829966665317752800876110942243110236313970921710298091662255619784346291350486335615676545 (-59042978235355655346717/15500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3302830316598155589518135317045975316267131313164781218705258674656111944968223022632567321587288911840083812482251404668851670568246940686461876848585892381307340830739686503914875313101391245858982678796961642298387001292518428046653398220034304 (-59094345469386897582633/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313684515701383901819691778202433756914717637235485070000981561421623912526726815547447390214495321701526595982889029609971398406862806805703508226102602890265383004112219383195706082207463287869375231182430873601907399375193887207463307211985155 (-147892981415991189/38750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312720753193450483229215687336064176010901776621062111946453459595057994341892653075985880322155119600799540871261902228774644370551606462984284032632151376974931775688199569099536096909287582053309030329044076436704524392530695200628010879824002 (-59139986993053566284361/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314059799888684838633499677846422841663815056672948973264151774328646893532710597691347831378254390068864106219885388468199734394863578999644154546476873151709169474019818469365943696132804416789818274010321329560979224286615562889256578060931339 (-59163892582492183700319/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313471555990434130325892140578621839874293255301122327646020561659287186091823641501136774399937883823790737268866449301041395905872981055154041169786663616424017790970844349532771876507150748746271478745780224977643257673140580194369898755965059 (-59153390040314675103657/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314165472289286621999385892586033096121837253974739563528865333890948533895822211791126456604914837520761517715442439505426043975970345093630056074982250983572192075122290504323176894322503700390025997246707332424901942149851792823436540761362695 (-59165778777339165023097/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313380938716168724082366958749575834728577287920286275777070868352896151552142047871851561682035663072843484755663231010281610492798023674124604880888319686501698325554700872478830468748351854920888086388516959105171747424107988242592465588605191 (-59151773318034871300977/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314145155682811344681420358116574757296957436029102348379732255421486934827531006141643122780410312813277516816319863564444337322483428585116812584073619998913006008680949224147215530124853962008965862407487505359062510658192087694547235948220675 (-59165417933149397610597/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307818824895754050072742990896070681824422542584796188302483775387900891965438809535748468482069424140361525902547359745489622355979171376109832072885593380658929922913832912107100010765694486917631275895414766371305246133697029838311539960467715 (-59052475564227591603657/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314018124798478792027917633860399656736760534649099068858013410757811585577314031599884372098912747158958317921419173694086346598142778064900123343931639785347318454718184724581630389194869305669490948693574367214123779710354172607500458025353346 (-2366525973862890445833/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313379271712559999659602061754071960027316157281521906722136818444868702881068016897097024067969529007051566944870547492406813171724421273800790880131121788672321654457199798402340697306016687228155385319667591380613678654105019182638071015821580 (-59151745377059349487041/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312051607526338751220729571638156698081223921679164128913004248650884244079425106355315162735545194282006078016654145381757358257070547442830976643185945108413646830816076671182826258303119547235936241407466302031865265780020155108519719976161410 (-59128041779889397353657/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313836004654280954675335990512814772394866467567986471205326835103309517151426982018732992092276033435748692104114526107470397383869670798219152991138493632550235827238882816602080515356965178677234480341859554900124326244712698896906230264516874 (-59159899098009000041301/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3308086352927942339594494245339013507302338713653223195830349923879838721152688342475414150850472658675812373778057867205741751473821150556061485166659967251618427745426504707421848892608880128664815761382041264010723271012171926048270575987085578 (-59057251225903234391301/15500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3303293535225789992841823414546369011927829605532470400046326196336675413420939721177072558682070821615786559315551248574415526703059173688165824941014322823151068718610451769192162256993350217653288735991273909100995102549796601254985382371021067 (-11818541970459310258359/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314125125592581322657735450924973313650804381631024326218909572180138862282422938032021436785236834377630443842360552221000118426229211890827324066860976210848969190152783179941102332066219757319874833294616247841361013213460456288411182141296910 (-29582529939128375582991/7750000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤131) (j : Fin n) :
    Fin 131 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough131 : ∀ j : Fin 3,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h131 : j.val<131
  · let offset : Fin 3 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough131 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3314238012993175942581232737089366217448621934254469098302990542225836241585289903465678108370388969206842677056612757182087177120066369146741997480719013585847706678650014452617162758032451917094747654290792445952939710127670706598323074658017409 (-29583536727153475541157/7750000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3313929721513380990671171594001192232810284316318048221857480375453499429972359290111888082942583549847208813125883292254293987126011729366371012209539689866750142846453126633703439769398319668589163326062564925898932356991277033947447932794458368 (-59161569234609071935971/15500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313762317885411432065521141140503814532200944232921605237506918537954761581208996973165072097018398057800192279153658744318225917753824382532965555276949962632146919866211400074491928169615900127495264128760150074582139510930678509402096761590018 (-59158582654180080160971/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313127189510679361245312150265608606706359285154087099997943701728526178384619218568860844734011628240876536444657407092769904049885604354677945266006527325694016555717365867202379249412817155496594848205814767036668001753785010412622377275379970 (-29573621194754938477593/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313644221098541231664468528198047946224796718949716456315764026058660333520313270029974911567854415399641353711666076256471112819464339741216773721409486455453421089653653505238421987061470555481732996957001883263244195946659105284200270689489154 (-1478911838239001263611/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307389363091186243553479200141335111604597891876612052295359535024887353045247300625255338155293904610340534345741486353827004870992683114178684748138181444876817950396073034059333482604480624922717676015617716606988387484342831128790841267081474 (-59044809441988524203283/15500000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313618069979437517784318832452401996168937681320819776101317250322395171219930942748257243902637681226016381898881919711813524521945271473391909555181624853422898639358483108708819443073087909693416617670801517915302621948903882999050873390313601 (-36972504085631253/9687500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313108201297704830004782562798215582358497134928697862977543065475434866638683193485897036008827007064113027366594839147013403138487308511030354155842831257380983434100451487023466854215464105462179996194415751574303674035393297050038619481264257 (-59146904270790113553657/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313442383427290166527117236521139563538716294543455511956977242499350552850982094682568698190833174312695978931979760081711050442205104613263281054770727610407742613534263660341407453818222545578650808693490882500144520172099936020603560843935873 (-59152871077715317053657/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307286790275417930473300270699272532430955465187175757751869102918307671196980559126223099253531387126579789076929289891211620417512781251569471516629796735829966665317752800876110942243110236313970921710298091662255619784346291350486335615676545 (-59042978235355655346717/15500000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 131 15 1 :=
  .split 0 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 false packedTree1_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 131 15 1 :=
  .split 2 false packedTree0_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3302830316598155589518135317045975316267131313164781218705258674656111944968223022632567321587288911840083812482251404668851670568246940686461876848585892381307340830739686503914875313101391245858982678796961642298387001292518428046653398220034304 (-59094345469386897582633/15500000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 131 15 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3313684515701383901819691778202433756914717637235485070000981561421623912526726815547447390214495321701526595982889029609971398406862806805703508226102602890265383004112219383195706082207463287869375231182430873601907399375193887207463307211985155 (-147892981415991189/38750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312720753193450483229215687336064176010901776621062111946453459595057994341892653075985880322155119600799540871261902228774644370551606462984284032632151376974931775688199569099536096909287582053309030329044076436704524392530695200628010879824002 (-59139986993053566284361/15500000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3314059799888684838633499677846422841663815056672948973264151774328646893532710597691347831378254390068864106219885388468199734394863578999644154546476873151709169474019818469365943696132804416789818274010321329560979224286615562889256578060931339 (-59163892582492183700319/15500000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 131 15 1 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313471555990434130325892140578621839874293255301122327646020561659287186091823641501136774399937883823790737268866449301041395905872981055154041169786663616424017790970844349532771876507150748746271478745780224977643257673140580194369898755965059 (-59153390040314675103657/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314165472289286621999385892586033096121837253974739563528865333890948533895822211791126456604914837520761517715442439505426043975970345093630056074982250983572192075122290504323176894322503700390025997246707332424901942149851792823436540761362695 (-59165778777339165023097/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313380938716168724082366958749575834728577287920286275777070868352896151552142047871851561682035663072843484755663231010281610492798023674124604880888319686501698325554700872478830468748351854920888086388516959105171747424107988242592465588605191 (-59151773318034871300977/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314145155682811344681420358116574757296957436029102348379732255421486934827531006141643122780410312813277516816319863564444337322483428585116812584073619998913006008680949224147215530124853962008965862407487505359062510658192087694547235948220675 (-59165417933149397610597/15500000000000000000000:ℚ) true))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3307818824895754050072742990896070681824422542584796188302483775387900891965438809535748468482069424140361525902547359745489622355979171376109832072885593380658929922913832912107100010765694486917631275895414766371305246133697029838311539960467715 (-59052475564227591603657/15500000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 131 15 1 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314018124798478792027917633860399656736760534649099068858013410757811585577314031599884372098912747158958317921419173694086346598142778064900123343931639785347318454718184724581630389194869305669490948693574367214123779710354172607500458025353346 (-2366525973862890445833/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313379271712559999659602061754071960027316157281521906722136818444868702881068016897097024067969529007051566944870547492406813171724421273800790880131121788672321654457199798402340697306016687228155385319667591380613678654105019182638071015821580 (-59151745377059349487041/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312051607526338751220729571638156698081223921679164128913004248650884244079425106355315162735545194282006078016654145381757358257070547442830976643185945108413646830816076671182826258303119547235936241407466302031865265780020155108519719976161410 (-59128041779889397353657/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313836004654280954675335990512814772394866467567986471205326835103309517151426982018732992092276033435748692104114526107470397383869670798219152991138493632550235827238882816602080515356965178677234480341859554900124326244712698896906230264516874 (-59159899098009000041301/15500000000000000000000:ℚ) true))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3308086352927942339594494245339013507302338713653223195830349923879838721152688342475414150850472658675812373778057867205741751473821150556061485166659967251618427745426504707421848892608880128664815761382041264010723271012171926048270575987085578 (-59057251225903234391301/15500000000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 131 15 1 :=
  .split 0 true packedTree13_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 false packedTree10_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 131 15 1 :=
  .split 2 false packedTree9_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3303293535225789992841823414546369011927829605532470400046326196336675413420939721177072558682070821615786559315551248574415526703059173688165824941014322823151068718610451769192162256993350217653288735991273909100995102549796601254985382371021067 (-11818541970459310258359/3100000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 131 15 1 :=
  .split 1 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 131 15 1 :=
  .split 0 false packedTree8_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet0 : ClippedChartTree 131 15 1 :=
  .leaf (decodeClippedLeaf 16 3314125125592581322657735450924973313650804381631024326218909572180138862282422938032021436785236834377630443842360552221000118426229211890827324066860976210848969190152783179941102332066219757319874833294616247841361013213460456288411182141296910 (-29582529939128375582991/7750000000000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 131 15 1 :=
  .split 2 true packedTree22_packet1 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree24_packet0 from rfl]
  exact packedTree24OK_packet0

private theorem numeric310Signed330BoxG1S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG1S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG1S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet2 : Array ℕ := #[972430527020775836867550779211026344284671974945355514299785063851446237434165645698479944826687563502931920776356232823860472771764691150718677140872032861971208642544922654166153778421828385673260467221539095633924289019938368731221687668974385840815616807658061878876544316385716379682855793313971501327656332875123223276113660167382426658396401231300396414147228374000253493937457253012046022827734140354254307,
  392668349431087938154487837614927048250791402726573583781083503856313398547742505779578699767671943634805959576912642038953673775332520530908464392309893905272414608725867966410028847772855259100688255021533081536989060604577262356338268441341226891487778535264267155210452297336348317774262451009464697666228998513771896941831744455295680806746321025390019201593250796929407159925399384497551706613492203098535609,
  996487237728546134897832154573891542304574656313313317165383669869459850736111406074040632912675035064053842362444759003193168822811800728133656319458587509746428667582948851757526498410974514582970266541559082777589772491957532338040495642285603407693639311851583729234152578587121340311634875141451334069063011126983308753532344538259302402055136254430042591057343403134545280078295507365828234554764118595923230,
  940582493890884396516629326677399847426136076541313713443131678754300997765391333957361194200213510564116243922317166636399779234493672512529958575398921193959897341353277543734076272502818832922037011938600243774618177196419365509091601066244232836694179777831912841481253291955324214391436879164889846091253053717512012439077971346026810812955389433145077904647522643897480580809499180061456244393932941102676544,
  990026461079424087720709217548443077506421258280281800142038594293962087052945658890463175154358503185165598226909405137378354723723875811489055109160034679504389071889670952306634904050465934630325939393910832324866024809677292038337933334342673348283072983662069501400079355160260198598075727526851399999339643776936467773181547523590332891818575774452378336659743230419002117316654168301126163120586713464225900,
  983338346871863802633916225492146645767091973809325185936907656895430599922002529799193508349216136159139296199967810190333437873007888796510302234155778545214360161256367255985830878600860195028053290279384572476149844509585146366529403037331794261269105765056150449005079473281883530862837199358300715477682775515034721616780469350068155283098358429962416955882140826028867473209695211974284738177960922298404725,
  990417204052559367123452311846806199390915655018581744030205569925563157699043767202266775850659325526486004325228096152078608450340199551077089066595716502063462746699817326168245934927400671935807516530796466710037191518875774802534678360968380005497794427334363046326525565150302204086283549996896085144465479174008609969744873194249575919469498933234776218017294590651122107761704294357583816235010663545463212,
  841785900767205387065073981746299261588720414597990046498858225982445134073567428243022370531118553261868780224535549703986102890081223490737670556492423541507710142893481722504990937917644062014309147389627014435997832652234608991570550771933651033820483383615353338744251237718822456197764366276138109442086912126045718303369677546058528918107038319550079942508125904470854916755779512362087388229169877629362546,
  402787513344119799871835651430430045920752892528054076776148647840320155115792172411330509293164963327918054680871519721878286239856113728078606705450063079879324248788326020249613794836266831200789843865238250821837054136054405041388455319142564868931912808468165152031128231904404556331468493507944825878198186453197107153150363270457244987905235901657908503613610147120294901493926266475902285589640153725753004,
  997117544406722031755621798218078222488633655996478520277010441074625239712562357827044029067208103962403456423521106237551192276940467529591938767382310687405932058251173433920001925511803789356927874273244437811372724290430745864523209996383564276382638350724150293920992815500464655708405277146071731411508581845018702041077308920480476530725056144182204073943042060953965483722417697741150322996997332858765827,
  267346209682487829017921534793352489517791667744673684391009092315136534267979]

private def model_packet2 : ClippedChartReplay 64 163 17 1 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(1604681/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(362939/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(181293/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(8173/10000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990553935647/5000000000000:ℚ),(187431/10000000:ℚ),(8173/10000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653650709/10000000000000:ℚ),(763707/20000000:ℚ),(3261/4000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(996544965507/1000000000000:ℚ),(88941/3125000:ℚ),(643441/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(181293/50000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1603127/100000000:ℚ),(1423211/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002849/5000000000000:ℚ),(1604681/100000000:ℚ),(362939/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1604681/100000000:ℚ),(1604681/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9937977397381/10000000000000:ℚ),(2843667/100000000:ℚ),(2843667/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9968956473471/10000000000000:ℚ),(1423211/50000000:ℚ),(1603127/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(997759974257/1000000000000:ℚ),(374821/20000000:ℚ),(643441/100000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9941159569459/10000000000000:ℚ),(3818119/100000000:ℚ),(320913/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9950117122381/10000000000000:ℚ),(2843667/100000000:ℚ),(1872489/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(619611664423/625000000000:ℚ),(2836571/100000000:ℚ),(1907423/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 163 17 1 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345609223661610466246615706908782048090661548605662604646636857929933684773619676054179635573776297847375659851533034844875834439348553240386986609193103723909418389838609796359746224813738161751534584607618436225050175506201582111090830152646912 (-52261234965211532723331/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357037497132419655622631983075118833033632654985696225698542186082102885153751085717581566069042058356235067580670402760208478820798374014117966635880015367932314196225042267860080317196714229744752040197083144827734927614999633759429054584262785 (-13109938304648385530451/3390625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357645797167831022735208966401409453922483020699381815842943503930115946242744772897610280359602196940723939699558084445957998663983815425858611685087781893917962974829048747907114657391576578536283800459808893415551018467762203372307848492302592 (-104898513768053336368137/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357827630795784176317273583427645514523820781993563427574789150681504922874355298142855455352914210052099987924076608057388907663973062464852603934503971885812745748986939218760577084313428484984198862217447298047240453758130314817681742574469249 (-104904191390194052998899/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357393584731293714867951426076614404816428460754195674513819971258502126580330865594848551908388650293014005315012992263027706294936502461081045008331244685752447602430601287871637450428550200746562506344094805776679988484858761543123494913786113 (-52445315493346949795847/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357680231211113305182399726933476443827705831925634161459765958300136810730390138389226842422441321045375016637971505647745778173059073484346021146914207258636447232154053449631548776116089114393328927168344439815664944581336485125790293236728065 (-104899589696729166752247/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350802851543813647482798560840784623461859717102832096675350184605672589597213996878877218942860093662596562511931207352176581445904497316622990563596945680557594772130186733613121123869663809228948551704458218354763038066814339005371121256816769 (-6542795514504481349979/1695312500000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357692134658753911148734718593868701005471663480658191335198663557115719440797619439356324265364541550161410359013608997220046048156515090803973596034152571785583105964725896404661303284845838937777015577724947932508197318665197642017238636118145 (-52449978992860887808833/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357244387908358165620762695507583215476037003487720442296020719627437637561235033733938196786822275400442087918531356254164710927593653924565672328648250358324560808214539506044142399344273517345338282452567736246773671510147543662235683159376001 (-2097719437534821399/542500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357491182583168809899211703163553462907321416168728292153128648164224108870068613218659317664621493557090258396865531528708551466473683355415393168365871526951253446930341696759438288679819323905311373802406853567018440613208838312908388287770753 (-13111710512041988653347/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350765969088982162157622683429347560553846922081575651515701787748115124607358612396500730636538876679993401678225137487203771596362285840990636668758454248708102544172533958897030763032598821876372260417361871350910874330561602560232379134959745 (-10468357517598284103411/2712500000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3344109363212045913249906872501735472661572896603352640493142647580250633841975086217145062945039971742695231277904141692305539981091912358706449849806472527208053741251492219359576532633032266585901580552850267343000391831321169741182152093286656 (-104730437317296205753809/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356493585111374488151046027519698349594826591782381986485746758281690345094849603625446836340106723762519162392185847426057277359111174636149235092136645828977228472397078128298715422349032512476276049391884601112007442481752588630541490580709505 (-104862515484879324190083/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357727584532359595942816359626314034459071518600703183842090628668429582326805078793703961639030731258858578150263631327601007890643614269777672020063887306247087496930859590980856358184105560257213759094212307993289678500076257686777480704508162 (-52450534163292175707777/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356740379786185438980682777999676970335866174006020546485633961423207054107876801903634557543477948321194146174095245541572154789386193451917736574000315434809215771055753022422840202150274109566388806530825266187712866051338005726303225093226626 (-104870227083095971338879/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357604408593871285023612370517287922820384074513948047081282046677673395726651162137587948516698441503679845826959365719975188947977488888914819713360751287628476877518850728921835671902864782830554706642879051198745397064136573002853460042137868 (-52448609079481731376527/13562500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357549032817760175398425906507439601411641352223673022544896433370355711573037676868388163842941264772244437694049650693632635119307326701306573874841166871411595873807259408221405259137601651062640363423143582043857221155075581712797017017380995 (-52447743673780705465083/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357462765381035352695484646959123286350752332433016619056372965411903651029875521782536823245073051533554427768632243982892279395538515389223460235356990376440788917148306810966130616225346653039716997411137998268383911320629050651062160433955078 (-52446398642053961464683/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357318517475061425586971463861456581719791968982663709954537126193316874293454418530606183872905355317723727343683594612932933388443128138018603121493697420255150485139191853343594168890524328433308913964912499818805845755422392157260455178748166 (-104888285195365811132667/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357523142167970612304452222631180525481630729944854984085340291176355271608378506683226384738720015240187744788829077955971140639336519729272034708386174130919738396081996752944415392079754919107285458647192430178634012448014360569674428047974531 (-5244734063146908191307/1356250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356878298287834334659168949437471004012418353760130251948643434787831130598000054537595456663376364827846623746728249676359653020228230398514893358427671722943086778772229332070568774618325170776544973579876610202576255555057262387410908869656707 (-52437266470410337596333/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357439453377451096186659376883122889968732288723797960792132877292355880449853099913300951062496924195003484934978063964382349114538349442338264385028687544965743231390322033115485452021031844393986961934926522246225032149826560784207928361304326 (-10489206880798887885339/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356723839984760518032796820783184933146763486930724546593719894663785804079054893447719297573189109899222173715214386841173618165497291546961950871503925294884984184030299564612534681906814222193223094728954425876757296456774622160668898596569350 (-104869709397553832961693/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3351870515261016206789514515291009502949233022951223682439717659813653029476973085790587983120947101073758756401349653171120824001383724536372059409265651800385608873796121572675549500210509438636675549978373634862788445254924999941417993526132994 (-3272440142191641623493/847656250000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357383192005673686528453445263651041329508460058197215623763103705809991764036164201529777819795753456448770188316672135219593579955165896002385459167968804606183243323658265851955156207971573180754478091784495344150289785756072234265806616477967 (-104890307999753924855013/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357123113395860255962840855948739577576559473155854612471741476803383573234457169227014834947366727639769955852906344147655507387382822981451051193180691592351354791100978504298324976256684149975733244843560706371304566151299362209036119695937666 (-20976436431197340548559/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357569375471167022946409022745735330411012919853314348227247323601983771283865123592744567305663951742156984312801728949564066636174879063140624326086487472485734583501247154707316664665883202780283412141463245881906712211236119129833630100439311 (-104896127196424058068653/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355278912513473070763890271033632878083420878733603244462389437712332422345651316281866425197700194524573135485407751261328560794171415211815142782531858736888230592612171802572516738613902458845392564920400088983624132513002478214630782512332930 (-104824566406421363274747/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357901916644075250573577774418688959385594505232859968393859844920979104256574376705171719869340943253489358489048265669194543781589395336504412950577470281523234922443039853623824053768172373291495296970024597276340207211398967509195789688979723 (-419626054644922539/108500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351308761091977117240631994265257415660701620432709848597880173334545320881093892369847241916788327200600375414216921074098398543337296120505340667089736476347783906931728180064940336850350845585786258617331571144315391619651961295981045239595275 (-104700530669268124614123/27125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3345633473354723812587621765252676018086336662602107529512336705512467676272161137161307931853450881238171706689679192496275626183429969057587766200741941202596096863170134805774142668551105010129324192640597670655966522203701488005684063776358668 (-5233956769129702957089/1356250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357445704640982255919386084835599983801217293620678358808898356394161180413934695821809386711624388429571404103538655092202708903854065891440244658554122136065735307391474637742834152400725411915483442702451422554290821810664875377894529949843724 (-52446130038391323846333/13562500000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤163) (j : Fin n) :
    Fin 163 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough163 : ∀ j : Fin 35,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h163 : j.val<163
  · let offset : Fin 35 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough163 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3345609223661610466246615706908782048090661548605662604646636857929933684773619676054179635573776297847375659851533034844875834439348553240386986609193103723909418389838609796359746224813738161751534584607618436225050175506201582111090830152646912 (-52261234965211532723331/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357037497132419655622631983075118833033632654985696225698542186082102885153751085717581566069042058356235067580670402760208478820798374014117966635880015367932314196225042267860080317196714229744752040197083144827734927614999633759429054584262785 (-13109938304648385530451/3390625000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3357645797167831022735208966401409453922483020699381815842943503930115946242744772897610280359602196940723939699558084445957998663983815425858611685087781893917962974829048747907114657391576578536283800459808893415551018467762203372307848492302592 (-104898513768053336368137/27125000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357827630795784176317273583427645514523820781993563427574789150681504922874355298142855455352914210052099987924076608057388907663973062464852603934503971885812745748986939218760577084313428484984198862217447298047240453758130314817681742574469249 (-104904191390194052998899/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357393584731293714867951426076614404816428460754195674513819971258502126580330865594848551908388650293014005315012992263027706294936502461081045008331244685752447602430601287871637450428550200746562506344094805776679988484858761543123494913786113 (-52445315493346949795847/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357680231211113305182399726933476443827705831925634161459765958300136810730390138389226842422441321045375016637971505647745778173059073484346021146914207258636447232154053449631548776116089114393328927168344439815664944581336485125790293236728065 (-104899589696729166752247/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350802851543813647482798560840784623461859717102832096675350184605672589597213996878877218942860093662596562511931207352176581445904497316622990563596945680557594772130186733613121123869663809228948551704458218354763038066814339005371121256816769 (-6542795514504481349979/1695312500000000000000:ℚ) true))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357692134658753911148734718593868701005471663480658191335198663557115719440797619439356324265364541550161410359013608997220046048156515090803973596034152571785583105964725896404661303284845838937777015577724947932508197318665197642017238636118145 (-52449978992860887808833/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357244387908358165620762695507583215476037003487720442296020719627437637561235033733938196786822275400442087918531356254164710927593653924565672328648250358324560808214539506044142399344273517345338282452567736246773671510147543662235683159376001 (-2097719437534821399/542500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357491182583168809899211703163553462907321416168728292153128648164224108870068613218659317664621493557090258396865531528708551466473683355415393168365871526951253446930341696759438288679819323905311373802406853567018440613208838312908388287770753 (-13111710512041988653347/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350765969088982162157622683429347560553846922081575651515701787748115124607358612396500730636538876679993401678225137487203771596362285840990636668758454248708102544172533958897030763032598821876372260417361871350910874330561602560232379134959745 (-10468357517598284103411/2712500000000000000000:ℚ) true))

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 163 17 1 :=
  .split 0 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 false packedTree1_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 163 17 1 :=
  .split 2 false packedTree0_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3344109363212045913249906872501735472661572896603352640493142647580250633841975086217145062945039971742695231277904141692305539981091912358706449849806472527208053741251492219359576532633032266585901580552850267343000391831321169741182152093286656 (-104730437317296205753809/27125000000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 true packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3356493585111374488151046027519698349594826591782381986485746758281690345094849603625446836340106723762519162392185847426057277359111174636149235092136645828977228472397078128298715422349032512476276049391884601112007442481752588630541490580709505 (-104862515484879324190083/27125000000000000000000:ℚ) true)

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 163 17 1 :=
  .split 2 true packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 163 17 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357727584532359595942816359626314034459071518600703183842090628668429582326805078793703961639030731258858578150263631327601007890643614269777672020063887306247087496930859590980856358184105560257213759094212307993289678500076257686777480704508162 (-52450534163292175707777/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356740379786185438980682777999676970335866174006020546485633961423207054107876801903634557543477948321194146174095245541572154789386193451917736574000315434809215771055753022422840202150274109566388806530825266187712866051338005726303225093226626 (-104870227083095971338879/27125000000000000000000:ℚ) true))

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3357604408593871285023612370517287922820384074513948047081282046677673395726651162137587948516698441503679845826959365719975188947977488888914819713360751287628476877518850728921835671902864782830554706642879051198745397064136573002853460042137868 (-52448609079481731376527/13562500000000000000000:ℚ) true)

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree13_packet2 : ClippedChartTree 163 17 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357549032817760175398425906507439601411641352223673022544896433370355711573037676868388163842941264772244437694049650693632635119307326701306573874841166871411595873807259408221405259137601651062640363423143582043857221155075581712797017017380995 (-52447743673780705465083/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357462765381035352695484646959123286350752332433016619056372965411903651029875521782536823245073051533554427768632243982892279395538515389223460235356990376440788917148306810966130616225346653039716997411137998268383911320629050651062160433955078 (-52446398642053961464683/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357318517475061425586971463861456581719791968982663709954537126193316874293454418530606183872905355317723727343683594612932933388443128138018603121493697420255150485139191853343594168890524328433308913964912499818805845755422392157260455178748166 (-104888285195365811132667/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357523142167970612304452222631180525481630729944854984085340291176355271608378506683226384738720015240187744788829077955971140639336519729272034708386174130919738396081996752944415392079754919107285458647192430178634012448014360569674428047974531 (-5244734063146908191307/1356250000000000000000:ℚ) true)))

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 163 17 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356878298287834334659168949437471004012418353760130251948643434787831130598000054537595456663376364827846623746728249676359653020228230398514893358427671722943086778772229332070568774618325170776544973579876610202576255555057262387410908869656707 (-52437266470410337596333/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357439453377451096186659376883122889968732288723797960792132877292355880449853099913300951062496924195003484934978063964382349114538349442338264385028687544965743231390322033115485452021031844393986961934926522246225032149826560784207928361304326 (-10489206880798887885339/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356723839984760518032796820783184933146763486930724546593719894663785804079054893447719297573189109899222173715214386841173618165497291546961950871503925294884984184030299564612534681906814222193223094728954425876757296456774622160668898596569350 (-104869709397553832961693/27125000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15_packet2 : ClippedChartTree 163 17 1 :=
  .split 2 true packedTree13_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3351870515261016206789514515291009502949233022951223682439717659813653029476973085790587983120947101073758756401349653171120824001383724536372059409265651800385608873796121572675549500210509438636675549978373634862788445254924999941417993526132994 (-3272440142191641623493/847656250000000000000:ℚ) true)

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree17_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 true packedTree15_packet2 packedTree16_packet2

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet2,packedTree16OK_packet2⟩

private def packedTree18_packet2 : ClippedChartTree 163 17 1 :=
  .split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357383192005673686528453445263651041329508460058197215623763103705809991764036164201529777819795753456448770188316672135219593579955165896002385459167968804606183243323658265851955156207971573180754478091784495344150289785756072234265806616477967 (-104890307999753924855013/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357123113395860255962840855948739577576559473155854612471741476803383573234457169227014834947366727639769955852906344147655507387382822981451051193180691592351354791100978504298324976256684149975733244843560706371304566151299362209036119695937666 (-20976436431197340548559/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357569375471167022946409022745735330411012919853314348227247323601983771283865123592744567305663951742156984312801728949564066636174879063140624326086487472485734583501247154707316664665883202780283412141463245881906712211236119129833630100439311 (-104896127196424058068653/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355278912513473070763890271033632878083420878733603244462389437712332422345651316281866425197700194524573135485407751261328560794171415211815142782531858736888230592612171802572516738613902458845392564920400088983624132513002478214630782512332930 (-104824566406421363274747/27125000000000000000000:ℚ) true))

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3357901916644075250573577774418688959385594505232859968393859844920979104256574376705171719869340943253489358489048265669194543781589395336504412950577470281523234922443039853623824053768172373291495296970024597276340207211398967509195789688979723 (-419626054644922539/108500000000000000:ℚ) true)

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 163 17 1 :=
  .split 2 true packedTree18_packet2 packedTree19_packet2

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree19OK_packet2⟩

private def packedTree21_packet2 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3351308761091977117240631994265257415660701620432709848597880173334545320881093892369847241916788327200600375414216921074098398543337296120505340667089736476347783906931728180064940336850350845585786258617331571144315391619651961295981045239595275 (-104700530669268124614123/27125000000000000000000:ℚ) true)

private theorem packedTree21OK_packet2 : packedTree21_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22_packet2 : ClippedChartTree 163 17 1 :=
  .split 1 true packedTree20_packet2 packedTree21_packet2

private theorem packedTree22OK_packet2 : packedTree22_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet2,packedTree21OK_packet2⟩

private def packedTree23_packet1 : ClippedChartTree 163 17 1 :=
  .split 0 true packedTree17_packet2 packedTree22_packet2

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet2,packedTree22OK_packet2⟩

private def packedTree24_packet1 : ClippedChartTree 163 17 1 :=
  .split 1 false packedTree12_packet2 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree23OK_packet1⟩

private def packedTree25_packet0 : ClippedChartTree 163 17 1 :=
  .split 2 false packedTree11_packet2 packedTree24_packet1

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree24OK_packet1⟩

private def packedTree26_packet0 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3345633473354723812587621765252676018086336662602107529512336705512467676272161137161307931853450881238171706689679192496275626183429969057587766200741941202596096863170134805774142668551105010129324192640597670655966522203701488005684063776358668 (-5233956769129702957089/1356250000000000000000:ℚ) true)

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 163 17 1 :=
  .split 1 true packedTree25_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 163 17 1 :=
  .leaf (decodeClippedLeaf 16 3357445704640982255919386084835599983801217293620678358808898356394161180413934695821809386711624388429571404103538655092202708903854065891440244658554122136065735307391474637742834152400725411915483442702451422554290821810664875377894529949843724 (-52446130038391323846333/13562500000000000000000:ℚ) true)

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree29_packet0 : ClippedChartTree 163 17 1 :=
  .split 2 true packedTree27_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 163 17 1 :=
  .split 0 false packedTree10_packet2 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree29OK_packet0⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree30_packet0 from rfl]
  exact packedTree30OK_packet0

private theorem numeric310Signed330BoxG1S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG1S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG1S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet3 : Array ℕ := #[978731719604904434702529707133022657452531668241288245180295297304829811208038461361832253457611593283782292564070356933853394870063237182463617285881741618639655078351531012443636351707026037491818343216652706112301320839569275859954194943367978877795518257102505839196987915330375439687731242471723495642397233660542249492717755997411438134450461853574957248086975016569660941118129574053810864167103838211883428,
  946137612972017557287669329308747445475905346518272138908006152558593912687705340903538754851798673889138527432635204861930191378452274457142616705637271344713915114972623210274352685269297317964595524616953896910364296820628989664420025799403073441862557736139846915625687239308674548931138617489731280727176774817790111537492576421611118870077596335831282722024362501938270292684022849497922333895574621809341463,
  848341438773706116761785582076638511512946645777824923157500663516667109139220648025881549192662998092640015732055017415285408100896689843180657848093531743550503305291962735372427411178278336363359210423581727429813407205228778068447854265371695489993172185171434420317887788570411067233210930659130040899220153148864511114485680301088336593274451113807216495094639668633877467613718972562429887703421491791329924,
  926073780267571744398929901502988523607188293549132239637801920266096216287523317297482347338104765187873973937930674529385483726948450978162066291094723248958917801340620979855014336597609643089078327596593141213411143733653023655827717729994180093498198516025568737554321887261528435691503734200550275732518633041656911172688838318323281763008112662410210641385273592365225371906561559611450592281018272901163398,
  992891037676739077502432999417832701973534704630513583069141693384685390853491111071888930492774071173784456629250816384212024953427785628465021558847287780282533282578764419251890023568043496498924405159182960285501389047228708281258968947744040427515750268969450940992302064135858262032361684669445792040189791519030481839369009784110343394481676592494913833619928826166211174861613392002865598791883594745378712,
  993065200962714226401599998978313612004742645208510865598037494940731260201919950480989582882287774956332813363204692726914008702570049882839581073947557638132196081694358868790805971913404728587318866846291874673458823211398067765179046816910556615531730972115714254007612476874100234443529953650665843927440516019009471558473736444649983373028664069338358652121348847121600064448027433348327516815479335657951662,
  960617291170675640504450566316882733082433840966669796360992007806000464169051751789325702810930186583377181890491135045530013308365457625654990301936287378629783905629855353290398065810694398037550558076138727655415113648227167170889284181717853516318470449151357476853097063376747968727806942664255016181155915718764193379700244223307738008450696887709655456448509335707641942759791046832181624095164445212172537,
  396152069534766418602646052690096403833522604685338864781174192305968277887343514415627369381604786020660975259121119680082997561581191126867218884388636887326683889603479702672483935162181967138235443320924578052746710203273509044866407351826455925790148330119877160023133776359682562194530921901121972950884192112933214538901639057502967951237035742966090275935879050181833939815236883406978015129823118687906563,
  993976443286244769399165875768412570678985877108722642951296938079098054963279983434224931358820567710588732630673427885314738593899935701103179903188736552268472518180794825361444346370064874984303672199846488044899607980185420555576569758828345883513513001737201949479695324474777319205679482710509159434214787060585261183777629007656227532136608090268403905508944097736597136920149722493421415995167619124805394,
  947133092324116237244626183116983331663484623710636914071908957542190950736959044428110966293352261397988860692259335759161813448123893898084223554792195980561604674828195606925763356667284733001836481107011695757563816549203975364362768094259107227472202530109479936818610959566442467165292313934437535331878975912517629669821145070615632180550156730779561430391664466326845521351134318626708943031868767447455764,
  831512258269829967107823472270030002941612543819790618573558908079898260140576390030592260785081872434110005193108788627115793020000205104774499725526434658436248913711294973001304576063423212576150798189824864743899078021935084462973612219260719752599383067688879177178383299000178828230066168813339922318528299420275458847601012698445388634398676005715779507658168269362803220303180439904931919521447424210171832,
  400923552222026072857312662996536622934549692447476439975793780811255607605779025581568914220249245801712907636269267007850692904950804060119397756311212489146025363451930711533962628651867092786833476446033421576657434905196829009777416012772606283200817326938285023246885474241630487655019681080176099338849102314187509541441437546633040556646199577748092828426786320353587201896575781390729537919783943103999885,
  423961726126485264726211141124727311725065582888086735288050909185254291239586483060382981293937936746797615171609033761113723312259127139722822161614245533680275421311833348387888353721969376718177672292035406618824016549286740686420920010541868433789632737361704083411759267545985157372093212551863720313300012230592690658218501786079371910588754641513046175429472011078770823162066158176876247408500759301906091,
  850265510402894658095766647182148729494500887637430155930797094856175755873720134912482895866060375358929101343310882788166852234755663599335242012054205311646800436439051688989400208749881995604120793979036541556279430304776158884798912535350540550708569363433512192858675489704285740464641191722710714338907565591685148636593729565252626171078903997500782300407674988110619898163982873007095791295960055690717543,
  1775347006234033008224940750121961431867522081808125971781250127659086243444015886945342904970219529063957725704084449478181687522357575867308604105249049163959916411232880969930367034952921647503038721748932550935322416032505854682090099271563666854041001794]

private def model_packet3 : ClippedChartReplay 128 234 19 1 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(341849/100000000:ℚ),(48063/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(341849/100000000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(341531/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1247736563363/1250000000000:ℚ),(111903/6250000:ℚ),(75661/100000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9946502425351/10000000000000:ℚ),(3677919/100000000:ℚ),(75477/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(75661/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9966775922779/10000000000000:ℚ),(170869/6250000:ℚ),(303701/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(341531/100000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(384149/25000000:ℚ),(2734183/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(341849/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242531340591/1250000000000:ℚ),(2731661/100000000:ℚ),(2731661/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095825351/10000000000000:ℚ),(2734183/100000000:ℚ),(384149/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978571423309/10000000000000:ℚ),(223783/12500000:ℚ),(303701/50000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9943194135837/10000000000000:ℚ),(459693/12500000:ℚ),(75741/12500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9963822498337/10000000000000:ℚ),(178879/10000000:ℚ),(178879/10000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4964259488139/5000000000000:ℚ),(918633/25000000:ℚ),(1784459/100000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(2488009153057/2500000000000:ℚ),(2731661/100000000:ℚ),(178879/10000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(2479190328057/2500000000000:ℚ),(170317/6250000:ℚ),(918633/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000351/10000000000000:ℚ),(48063/3125000:ℚ),(48063/3125000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(12294731463/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(12294731463/2500000000000:ℚ)⟩],![⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(12294731463/2500000000000:ℚ),(12294731463/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3391847579963023238376642225407005898445867313924881009182687635629665536295266136904804328377089727591053106852062327613272675746338356010663773515237756440190271691136760328050789017196842760354556126632210135569695900471656719606574667059871873 (-1538035794633767054621043/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400392275801719614402563210075332404116822614589535372398510528882025423579978200310029140839815296432881071535900784922126527883888306131559365345682764899107595103465580603679831871985637315213525056919528444387168027659235046295288541728387201 (-770955214891878429284919/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400726874682206887335014180019040482087045051129635951660163976639821372265492522284842179209664832537282753644574611950881366902093882085863457114942308475781002630490506988899108827910791376246712709946496628641336381375217691455100289316114688 (-1542062091769081808188107/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400685538202109249113051771968862506390526986381901959904489637453649369989959526434487358782485884460082096852373299391073255806245531587326454709660719626284906481170214539904495030164093644515941933531560437806936052315788137674083916185198721 (-192755422010763351470103/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400260113671905083014478919667127160379596264364057004110233031738823379889187966851261324682668710747492930676979527944768176294123644923470735035443449133800756600620627018929603547572625005764356939150273339495903621733974511653226587653263489 (-1541850463860810350677419/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400865809014179486635721622972072582484911389593725813445920469189772369723387990449351415089949460992476343807026950040965797504480493510463936350478656107486595732537707091603839655711638970630902470116028896505618263286171486259299947796582657 (-30842502439721158468983/7874000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400534986938742098531518514491923339860428740348695901739510118195571947750333258722227296532341044383453578726570589780531221275821126281943727854958799069656070165314954918350157292829884804699292338679534324152426951366450005039100960570953985 (-12335800913685739669677/3149600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399895196163293926319163092703121451896039284869751756571286685437998057961628192559826286462514291518659786915253885924654609986213994456533243236126376181451216996295491687726200658887649097001586851482796841261043643968364449066442330373734529 (-1541684972780750367904761/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3394526402667569836600621276766410628688527736231333475705620762104825994455358222157028254665028411918775140610982538717778957115058310364234806558326451240378408101096753052683355008543439928347367234583661382073641671863422033892045458590224641 (-192406312042334575038039/49212500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400624093490987764604817200528955702740494448141440950732708179606933417995293165218277026107611619604165990702426167347965867600101082409316275671932257910308870962748357633473914097293879920013953976882812581840684990960774569216968603576717441 (-192751939783121860689897/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400074763708216870559681636683771831817029820082050764843280971754369274587687966546714089878196840090197482520940286398689402422772790894082964943794686009406897072461923931933175282754458191448898294053935817223946782213843851125033773963325569 (-770883196854642585537993/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400844893328282555759961570992950984847343201521156113831244370935350534154610518784538509100605205200213958345751071193405658470105858288505550881919184363324364151207706842137109686987619107528603335833248794653245152869192707094014103976804481 (-1542115627775188281/393700000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400416499447901848456907455044596413834992042959932349960046851276111589599821238869771362649219165273235158393247330982248895487536519521351843001737319045752151937599344961600285630319817025470388237112053167194850701406738814608398706265440385 (-154192137171834536387697/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399571068149220657080838155113731620361361361546410274675105146433064859977476543874052862549053404792110122421753944032322545290460260859866340069757799497576220954434546612236428365516624857012186435364546694660795117149376646752817232142123137 (-385384506128659958014467/98425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3394076728444252969998223820009785626971976704277207924605747902466926736179514208638593741961269233276395358477961406675059306855602024074351965840575545812613107070377692364785714939024357313858509541561342949308948513741264286284290347960008833 (-1539046576835229751267419/393700000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3388438870147389969430487328566458256568344821695829262282439941041122533148433220275871162191167039678597281565730160342316624290612045938178053668524722851727142137465666207797472350783250391798335230491324074238264623145992780706873348269392001 (-1539229994523110330227743/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390492227888746335512564028875262890808130085882888794633294879099850281910857503174090235848392409163958894328197157635189355881808102836018653702545821221743303718217745767895317666954640522778203049432641571158479505373650057189559083515597058 (-1537421208200664129862581/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400160249737000762920369698867219354118180483511465675096477752430471908824811593315726916924833418010721312131430435842945228401855583110103834409832912756976611285358248715938440592983632040341320096927389198632970911925756084267898906121687298 (-1541805201734687487916893/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400130321812846782055644356182410117630211730637570657186965992487472942523120614567781679746302684023461270017698425441104325686095879596858238834857413340232903813502112357228818543083326223444055626696816389895778369750963267272659263029641346 (-192723950539297381894479/49212500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400842835620703827948933666270233712852047984081129376086577358883914609768819927201400585608603287211974234226551762712866527185655030212894585656311234125330909566513441761321071929210524989349878673876897077191600351807654199605715335624872203 (-192764339488539707208039/49212500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400825306035886035545339253141440203590034640102146501642472310110898113651610801251474032412000274615418416976445221201771860768380201602781922872437916583831003463836899627796948475653823912865571405280016043450037390421997543266639970682486915 (-771053382402770170342419/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400818299411345156655849931701976845628706950070524328131357265731161335927120163893497188056740041414883461498998288635306458547677171837999818939891868844092557155895150483748616932173710081044161505320917794375659840821730661666568593113436428 (-154210357105063835313/39370000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398880147247476137409211940334349074050161032457912476888936344853103091456953941209540730346518371844053228527616898317728502456632464293009701859980077297455264943122999111651858519047029758399032247419084375467949810227661062223669387739279488 (-48163272760079418205989/12303125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400575411776241715116054849660731726906882246368066276163925164130531599407785361473435715421052651778709940919912630413319840687281307279561626323742060255797138477126815673182444233125963313505614706609712687592691548229909143009092065886294284 (-1541993454240122435421297/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399176431091905802396904953486013152782060983741692042080931270980986426968587935748135295891220006699754453715278997970092025717240107693970204635335451584077558812649401178755983907467798202086901032754574468847133555125973213004884427408896128 (-1541359072970302719307419/393700000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400461352263734988106458209454237574446269151208969230314964500428668580524837049762871544328004267300331698201513266443624056426678960358660731276011324653299999227036481939315273764688421842526504741852857788043644005083091072732954920879739142 (-1541941692793705206128727/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399657596055259551891310888882490152817942574172198665660559743189237990687453870494866801361286593897070259272520842079162362796653320159186208837595135319066980466809016264302657348146101010684121419567048959673832920881900319665920019989614854 (-770788619683863497917419/196850000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399962240964661384002410125235536124113636217556388276437397476099549678511228247248563015464088615379696885488118400809094438378653804107451626652115853532574937434160556537246101264727473542331483224568301533172515952966810660255983704271048835 (-385428847540603620146967/98425000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400757844483616214432888055369327242845558367002271639197797721939266118627711727827854359142450733218646117013747339293454675128155098760493721095476735201859611684472065872302480880729663398345524798998268839785652062574624827465874610242277644 (-1542076175774835074817879/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399360843366065188640428378662453691214125289651676480366549598960007045251402008794914872971006417538912565536823419985465119563848174573162419977078608097261234843092512523551763034711600629921398071803979580328187948504352192265304621491687552 (-1541442704396434549942581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400419052047176522266334936309442248721435664887898943841544480514810281656960460803412859278395487691679186066852935825957544142594534504238548155312985347811774441140473467208253711461617210617895230613270106974341773842307317082487004582203654 (-1541922546260545807970817/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3393446575033414461509408657259850438195543023472827779637752558985884079076613239471294687166421277090828259846448399959327922862040507322203386286400776885780612373734930608313150319964104599350855924576007435243606096773870822429297787747782914 (-1541131706637888181855611/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400770060494432470209428664822041131351332484147486375118664517091262738373088484855078511644967762451057708666111479249537885119242124529808254498167274812135558386658114682520029690714286488775773704490527551338894842411741643685518489156145422 (-1542081673093773786407829/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399007360460328524900202676984399483100889131957312002422871752548852119084133109328842794223974929267628361346070200824343851245614220630509427867659734126975999801488225461420596862877256373208081070275147134972225912806983784656060077033451648 (-77064120249334682379/19685000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400752530909615093810619244373150155257936358781751292719297656473649641763972881696131636825778217806829631477906348274385727551995194984123553738437807811404842485450623196218741862823144970418185679558811990882779670277897518481025339815952514 (-1542073783098949524427419/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400563378093944671672843958896893504099205261430013610767888627726237598762472016971124638664809664747246596853973172473364540857762984864584798640368053883580810514897501406360713099291825784397601714665419333572519169946945567150363959823520016 (-1541988004936200456590073/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399645744701482493896451962261095688592691192971023818809588478082451294939776068546264553650625026105145989491628603012758569677685791681083678880951766964675367771590267456812864356088398178288347400240485370246484234666541884458160905561657616 (-1541571869452016554944087/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3398529842067366955544615948559152148904391231659945508751858638654131343346778213395659423668012620698131571386789651643207492886227737573877426611723196118009658107463185661433416233802827985279964325801983736679292100550663971024713299841634434 (-385266463112789026960833/98425000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400865053653169356192482868629808179648755705484554465819568300188970028229039752966217647067316410527217149534940666825340433324428283603966363567713971237498522831298740117116196954618960955733874975676807762732848683467238459586569967530000514 (-1542124769268895838857419/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400419390657284969667065131920132432784908875288825459536630510945460085137965511968110918565274032834916072378378448537308270014307845731741355546288060808852704487672685617767770327447529273992141802308376349288584174057775479385527346883174530 (-1541922666057815724652581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397725773295714777499220836363265172667849994744183059432493213403188184773087813088963060474084275878735041741982712133667487624611928159016071697846884284430021625471440503946687952047159988058776282470966455731244088847799945797539401225900162 (-1540701272698482035887419/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393386120105684774508522806817123790008109743209106402277896730175782478336394606787829338097514915346573539383625095390243407272420286487841228465923616383665595074959221192241071501322256447054320485456094571894210666732744440114133596839170314 (-770468735084454075253599/196850000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3389786720705429951993056470774578951128537853482800273912952948523009691060192840739310465350493960467214320127273822931561993317426355662610317132185328922580668847849856343500231679080855553005760306377036395010233932205327764398599594798829835 (-1539894587809698834892743/393700000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3398842952229467334912219543314449957439083893767106982417927217507891446186097680555660247181864947185079598837577709750980420934877477411767959429326543058038634499336025034230539102393686103860580788197526500954426542743632761848672902212989057 (-154120784484065742687/39370000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399676740549822502960868683037780430606781977203605457199144758163339938719938442327874319293085864484955742896450735397836414853342669998808675661633243237898199444895634975321171399968426376694280964516073553902238821784015802341515866011160843 (-770792955918981391935081/196850000000000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤234) (j : Fin n) :
    Fin 234 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough234 : ∀ j : Fin 42,((model_packet3.core.support (supportIndex_packet3 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet3 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet3 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h234 : j.val<234
  · let offset : Fin 42 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet3 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough234 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3391847579963023238376642225407005898445867313924881009182687635629665536295266136904804328377089727591053106852062327613272675746338356010663773515237756440190271691136760328050789017196842760354556126632210135569695900471656719606574667059871873 (-1538035794633767054621043/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400392275801719614402563210075332404116822614589535372398510528882025423579978200310029140839815296432881071535900784922126527883888306131559365345682764899107595103465580603679831871985637315213525056919528444387168027659235046295288541728387201 (-770955214891878429284919/196850000000000000000000:ℚ) true))

private theorem packedTree0OK_packet3 : packedTree0_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet3 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3400726874682206887335014180019040482087045051129635951660163976639821372265492522284842179209664832537282753644574611950881366902093882085863457114942308475781002630490506988899108827910791376246712709946496628641336381375217691455100289316114688 (-1542062091769081808188107/393700000000000000000000:ℚ) true)

private theorem packedTree1OK_packet3 : packedTree1_packet3.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400685538202109249113051771968862506390526986381901959904489637453649369989959526434487358782485884460082096852373299391073255806245531587326454709660719626284906481170214539904495030164093644515941933531560437806936052315788137674083916185198721 (-192755422010763351470103/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400260113671905083014478919667127160379596264364057004110233031738823379889187966851261324682668710747492930676979527944768176294123644923470735035443449133800756600620627018929603547572625005764356939150273339495903621733974511653226587653263489 (-1541850463860810350677419/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400865809014179486635721622972072582484911389593725813445920469189772369723387990449351415089949460992476343807026950040965797504480493510463936350478656107486595732537707091603839655711638970630902470116028896505618263286171486259299947796582657 (-30842502439721158468983/7874000000000000000000:ℚ) true))

private theorem packedTree2OK_packet3 : packedTree2_packet3.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3400534986938742098531518514491923339860428740348695901739510118195571947750333258722227296532341044383453578726570589780531221275821126281943727854958799069656070165314954918350157292829884804699292338679534324152426951366450005039100960570953985 (-12335800913685739669677/3149600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399895196163293926319163092703121451896039284869751756571286685437998057961628192559826286462514291518659786915253885924654609986213994456533243236126376181451216996295491687726200658887649097001586851482796841261043643968364449066442330373734529 (-1541684972780750367904761/393700000000000000000000:ℚ) true))

private theorem packedTree3OK_packet3 : packedTree3_packet3.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 true packedTree2_packet3 packedTree3_packet3

private theorem packedTree4OK_packet3 : packedTree4_packet3.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet3,packedTree3OK_packet3⟩

private def packedTree5_packet3 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3394526402667569836600621276766410628688527736231333475705620762104825994455358222157028254665028411918775140610982538717778957115058310364234806558326451240378408101096753052683355008543439928347367234583661382073641671863422033892045458590224641 (-192406312042334575038039/49212500000000000000000:ℚ) true)

private theorem packedTree5OK_packet3 : packedTree5_packet3.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 true packedTree4_packet3 packedTree5_packet3

private theorem packedTree6OK_packet3 : packedTree6_packet3.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet3,packedTree5OK_packet3⟩

private def packedTree7_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400624093490987764604817200528955702740494448141440950732708179606933417995293165218277026107611619604165990702426167347965867600101082409316275671932257910308870962748357633473914097293879920013953976882812581840684990960774569216968603576717441 (-192751939783121860689897/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400074763708216870559681636683771831817029820082050764843280971754369274587687966546714089878196840090197482520940286398689402422772790894082964943794686009406897072461923931933175282754458191448898294053935817223946782213843851125033773963325569 (-770883196854642585537993/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400844893328282555759961570992950984847343201521156113831244370935350534154610518784538509100605205200213958345751071193405658470105858288505550881919184363324364151207706842137109686987619107528603335833248794653245152869192707094014103976804481 (-1542115627775188281/393700000000000000:ℚ) true))

private theorem packedTree7OK_packet3 : packedTree7_packet3.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree8_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3400416499447901848456907455044596413834992042959932349960046851276111589599821238869771362649219165273235158393247330982248895487536519521351843001737319045752151937599344961600285630319817025470388237112053167194850701406738814608398706265440385 (-154192137171834536387697/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399571068149220657080838155113731620361361361546410274675105146433064859977476543874052862549053404792110122421753944032322545290460260859866340069757799497576220954434546612236428365516624857012186435364546694660795117149376646752817232142123137 (-385384506128659958014467/98425000000000000000000:ℚ) true))

private theorem packedTree8OK_packet3 : packedTree8_packet3.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 true packedTree7_packet3 packedTree8_packet3

private theorem packedTree9OK_packet3 : packedTree9_packet3.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet3,packedTree8OK_packet3⟩

private def packedTree10_packet3 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3394076728444252969998223820009785626971976704277207924605747902466926736179514208638593741961269233276395358477961406675059306855602024074351965840575545812613107070377692364785714939024357313858509541561342949308948513741264286284290347960008833 (-1539046576835229751267419/393700000000000000000000:ℚ) true)

private theorem packedTree10OK_packet3 : packedTree10_packet3.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 true packedTree9_packet3 packedTree10_packet3

private theorem packedTree11OK_packet3 : packedTree11_packet3.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet3,packedTree10OK_packet3⟩

private def packedTree12_packet3 : ClippedChartTree 234 19 1 :=
  .split 0 true packedTree6_packet3 packedTree11_packet3

private theorem packedTree12OK_packet3 : packedTree12_packet3.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet3,packedTree11OK_packet3⟩

private def packedTree13_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 false packedTree1_packet3 packedTree12_packet3

private theorem packedTree13OK_packet3 : packedTree13_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet3,packedTree12OK_packet3⟩

private def packedTree14_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 false packedTree0_packet3 packedTree13_packet3

private theorem packedTree14OK_packet3 : packedTree14_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet3,packedTree13OK_packet3⟩

private def packedTree15_packet3 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3388438870147389969430487328566458256568344821695829262282439941041122533148433220275871162191167039678597281565730160342316624290612045938178053668524722851727142137465666207797472350783250391798335230491324074238264623145992780706873348269392001 (-1539229994523110330227743/393700000000000000000000:ℚ) true)

private theorem packedTree15OK_packet3 : packedTree15_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 true packedTree14_packet3 packedTree15_packet3

private theorem packedTree16OK_packet3 : packedTree16_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet3,packedTree15OK_packet3⟩

private def packedTree17_packet3 : ClippedChartTree 234 19 1 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390492227888746335512564028875262890808130085882888794633294879099850281910857503174090235848392409163958894328197157635189355881808102836018653702545821221743303718217745767895317666954640522778203049432641571158479505373650057189559083515597058 (-1537421208200664129862581/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400160249737000762920369698867219354118180483511465675096477752430471908824811593315726916924833418010721312131430435842945228401855583110103834409832912756976611285358248715938440592983632040341320096927389198632970911925756084267898906121687298 (-1541805201734687487916893/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400130321812846782055644356182410117630211730637570657186965992487472942523120614567781679746302684023461270017698425441104325686095879596858238834857413340232903813502112357228818543083326223444055626696816389895778369750963267272659263029641346 (-192723950539297381894479/49212500000000000000000:ℚ) true))

private theorem packedTree17OK_packet3 : packedTree17_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18_packet3 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3400842835620703827948933666270233712852047984081129376086577358883914609768819927201400585608603287211974234226551762712866527185655030212894585656311234125330909566513441761321071929210524989349878673876897077191600351807654199605715335624872203 (-192764339488539707208039/49212500000000000000000:ℚ) true)

private theorem packedTree18OK_packet3 : packedTree18_packet3.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree19_packet3 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3400825306035886035545339253141440203590034640102146501642472310110898113651610801251474032412000274615418416976445221201771860768380201602781922872437916583831003463836899627796948475653823912865571405280016043450037390421997543266639970682486915 (-771053382402770170342419/196850000000000000000000:ℚ) true)

private theorem packedTree19OK_packet3 : packedTree19_packet3.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400818299411345156655849931701976845628706950070524328131357265731161335927120163893497188056740041414883461498998288635306458547677171837999818939891868844092557155895150483748616932173710081044161505320917794375659840821730661666568593113436428 (-154210357105063835313/39370000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398880147247476137409211940334349074050161032457912476888936344853103091456953941209540730346518371844053228527616898317728502456632464293009701859980077297455264943122999111651858519047029758399032247419084375467949810227661062223669387739279488 (-48163272760079418205989/12303125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400575411776241715116054849660731726906882246368066276163925164130531599407785361473435715421052651778709940919912630413319840687281307279561626323742060255797138477126815673182444233125963313505614706609712687592691548229909143009092065886294284 (-1541993454240122435421297/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399176431091905802396904953486013152782060983741692042080931270980986426968587935748135295891220006699754453715278997970092025717240107693970204635335451584077558812649401178755983907467798202086901032754574468847133555125973213004884427408896128 (-1541359072970302719307419/393700000000000000000000:ℚ) true)))

private theorem packedTree20OK_packet3 : packedTree20_packet3.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree21_packet3 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3400461352263734988106458209454237574446269151208969230314964500428668580524837049762871544328004267300331698201513266443624056426678960358660731276011324653299999227036481939315273764688421842526504741852857788043644005083091072732954920879739142 (-1541941692793705206128727/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399657596055259551891310888882490152817942574172198665660559743189237990687453870494866801361286593897070259272520842079162362796653320159186208837595135319066980466809016264302657348146101010684121419567048959673832920881900319665920019989614854 (-770788619683863497917419/196850000000000000000000:ℚ) true))

private theorem packedTree21OK_packet3 : packedTree21_packet3.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22_packet3 : ClippedChartTree 234 19 1 :=
  .split 2 false packedTree20_packet3 packedTree21_packet3

private theorem packedTree22OK_packet3 : packedTree22_packet3.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet3,packedTree21OK_packet3⟩

private def packedTree23_packet2 : ClippedChartTree 234 19 1 :=
  .split 0 true packedTree19_packet3 packedTree22_packet3

private theorem packedTree23OK_packet2 : packedTree23_packet2.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet3,packedTree22OK_packet3⟩

private def packedTree24_packet2 : ClippedChartTree 234 19 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3399962240964661384002410125235536124113636217556388276437397476099549678511228247248563015464088615379696885488118400809094438378653804107451626652115853532574937434160556537246101264727473542331483224568301533172515952966810660255983704271048835 (-385428847540603620146967/98425000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400757844483616214432888055369327242845558367002271639197797721939266118627711727827854359142450733218646117013747339293454675128155098760493721095476735201859611684472065872302480880729663398345524798998268839785652062574624827465874610242277644 (-1542076175774835074817879/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399360843366065188640428378662453691214125289651676480366549598960007045251402008794914872971006417538912565536823419985465119563848174573162419977078608097261234843092512523551763034711600629921398071803979580328187948504352192265304621491687552 (-1541442704396434549942581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400419052047176522266334936309442248721435664887898943841544480514810281656960460803412859278395487691679186066852935825957544142594534504238548155312985347811774441140473467208253711461617210617895230613270106974341773842307317082487004582203654 (-1541922546260545807970817/393700000000000000000000:ℚ) true)))

private theorem packedTree24OK_packet2 : packedTree24_packet2.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 234 19 1 :=
  .split 2 true packedTree23_packet2 packedTree24_packet2

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet2,packedTree24OK_packet2⟩

private def packedTree26_packet1 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3393446575033414461509408657259850438195543023472827779637752558985884079076613239471294687166421277090828259846448399959327922862040507322203386286400776885780612373734930608313150319964104599350855924576007435243606096773870822429297787747782914 (-1541131706637888181855611/393700000000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27_packet1 : ClippedChartTree 234 19 1 :=
  .split 1 true packedTree25_packet1 packedTree26_packet1

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree26OK_packet1⟩

private def packedTree28_packet1 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400770060494432470209428664822041131351332484147486375118664517091262738373088484855078511644967762451057708666111479249537885119242124529808254498167274812135558386658114682520029690714286488775773704490527551338894842411741643685518489156145422 (-1542081673093773786407829/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399007360460328524900202676984399483100889131957312002422871752548852119084133109328842794223974929267628361346070200824343851245614220630509427867659734126975999801488225461420596862877256373208081070275147134972225912806983784656060077033451648 (-77064120249334682379/19685000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400752530909615093810619244373150155257936358781751292719297656473649641763972881696131636825778217806829631477906348274385727551995194984123553738437807811404842485450623196218741862823144970418185679558811990882779670277897518481025339815952514 (-1542073783098949524427419/393700000000000000000000:ℚ) true))

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree29_packet1 : ClippedChartTree 234 19 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3400563378093944671672843958896893504099205261430013610767888627726237598762472016971124638664809664747246596853973172473364540857762984864584798640368053883580810514897501406360713099291825784397601714665419333572519169946945567150363959823520016 (-1541988004936200456590073/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399645744701482493896451962261095688592691192971023818809588478082451294939776068546264553650625026105145989491628603012758569677685791681083678880951766964675367771590267456812864356088398178288347400240485370246484234666541884458160905561657616 (-1541571869452016554944087/393700000000000000000000:ℚ) true))

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet3 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 234 19 1 :=
  .split 2 false packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3398529842067366955544615948559152148904391231659945508751858638654131343346778213395659423668012620698131571386789651643207492886227737573877426611723196118009658107463185661433416233802827985279964325801983736679292100550663971024713299841634434 (-385266463112789026960833/98425000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.check model_packet3 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 234 19 1 :=
  .split 0 true packedTree30_packet1 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 234 19 1 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400865053653169356192482868629808179648755705484554465819568300188970028229039752966217647067316410527217149534940666825340433324428283603966363567713971237498522831298740117116196954618960955733874975676807762732848683467238459586569967530000514 (-1542124769268895838857419/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400419390657284969667065131920132432784908875288825459536630510945460085137965511968110918565274032834916072378378448537308270014307845731741355546288060808852704487672685617767770327447529273992141802308376349288584174057775479385527346883174530 (-1541922666057815724652581/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397725773295714777499220836363265172667849994744183059432493213403188184773087813088963060474084275878735041741982712133667487624611928159016071697846884284430021625471440503946687952047159988058776282470966455731244088847799945797539401225900162 (-1540701272698482035887419/393700000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model_packet3 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 234 19 1 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3393386120105684774508522806817123790008109743209106402277896730175782478336394606787829338097514915346573539383625095390243407272420286487841228465923616383665595074959221192241071501322256447054320485456094571894210666732744440114133596839170314 (-770468735084454075253599/196850000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model_packet3 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 234 19 1 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet3 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 234 19 1 :=
  .split 0 true packedTree27_packet1 packedTree36

private theorem packedTree37OK : packedTree37.check model_packet3 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet1,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 234 19 1 :=
  .split 1 false packedTree18_packet3 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet3,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 234 19 1 :=
  .split 2 false packedTree17_packet3 packedTree38

private theorem packedTree39OK : packedTree39.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet3,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 234 19 1 :=
  .leaf (decodeClippedLeaf 16 3389786720705429951993056470774578951128537853482800273912952948523009691060192840739310465350493960467214320127273822931561993317426355662610317132185328922580668847849856343500231679080855553005760306377036395010233932205327764398599594798829835 (-1539894587809698834892743/393700000000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 234 19 1 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 234 19 1 :=
  .split 0 false packedTree16_packet3 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet3,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 234 19 1 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3398842952229467334912219543314449957439083893767106982417927217507891446186097680555660247181864947185079598837577709750980420934877477411767959429326543058038634499336025034230539102393686103860580788197526500954426542743632761848672902212989057 (-154120784484065742687/39370000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399676740549822502960868683037780430606781977203605457199144758163339938719938442327874319293085864484955742896450735397836414853342669998808675661633243237898199444895634975321171399968426376694280964516073553902238821784015802341515866011160843 (-770792955918981391935081/196850000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 234 19 1 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree44 from rfl]
  exact packedTree44OK

private theorem numeric310Signed330BoxG1S3Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed330BoxG1S3Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG1S3Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310Goal330Diag0Max (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
      (1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0))
    : 0≤(-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases here : p≤(25/8 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Signed330BoxG1S0Grouped4Support16 p K below here X ?_ failure ?_ hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
    · intro i
      change signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
        (((1/4:ℚ):ℝ))*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0)
      rw [show ((1/4:ℚ):ℝ)=(1/4:ℝ) by norm_num]
      exact tails i
  have beyond : ¬p≤(25/8 : ℝ) := here
  have above : (25/8 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(63/20 : ℝ)
  · have below : (25/8 : ℝ)≤p := above.le
    apply physical310Signed330BoxG1S1Grouped4Support16 p K below here X ?_ failure ?_ hEscape
    · change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
    · intro i
      change signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
        (((1/4:ℚ):ℝ))*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0)
      rw [show ((1/4:ℚ):ℝ)=(1/4:ℝ) by norm_num]
      exact tails i
  have beyond : ¬p≤(63/20 : ℝ) := here
  have above : (63/20 : ℝ)<p := lt_of_not_ge beyond
  by_cases here : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := above.le
    apply physical310Signed330BoxG1S2Grouped4Support16 p K below here X ?_ failure ?_ hEscape
    · change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
    · intro i
      change signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
        (((1/4:ℚ):ℝ))*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0)
      rw [show ((1/4:ℚ):ℝ)=(1/4:ℝ) by norm_num]
      exact tails i
  have beyond : ¬p≤(127/40 : ℝ) := here
  have above : (127/40 : ℝ)<p := lt_of_not_ge beyond
  have here : p≤(16/5 : ℝ) := hb
  have below : (127/40 : ℝ)≤p := above.le
  apply physical310Signed330BoxG1S3Grouped4Support16 p K below here X ?_ failure ?_ hEscape
  · change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]]
    apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart
  · intro i
    change signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
      (((1/4:ℚ):ℝ))*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0)
    rw [show ((1/4:ℚ):ℝ)=(1/4:ℝ) by norm_num]
    exact tails i


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 1)≤
      (1/4:ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i (![![0,1,2],![1,0,2],![2,0,1]] i 0)),
0≤(-41/50 : ℝ)*X 0 0+(-2688657/5000000 : ℝ)*averageOffDiagonal X) :=
  @HlawkaSchatten.MiddlePrimal.signed310Goal330Diag0Max

#print axioms solution
