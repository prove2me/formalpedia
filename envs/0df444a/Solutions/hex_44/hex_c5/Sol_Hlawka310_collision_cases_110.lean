-- Prove2me | solution 1 for Hlawka310.collision_cases_110
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:51:45.570509+00:00
-- url     : https://prove2.me/submissions/127eab6a-9676-4f89-8b84-380012cdb187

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

private def supportWords : Array ℕ := #[664150168734358432111366767852180940865431512133741507616918391385303408165118752324482343410739283135704850588110189977531530201724124211251481398746346978625131163305322275715306049064795026981192012393973337119829862104569562933210170156378057163135686387078242746021259632907501890415057884854017903868703107931811125825418187357942306431145880703594509517905365900097041866627405533564546145933512760987345714,
  1077269224563380711745829896168162165675384491404250100685054898045530500119126367956985194234329111329067929015972390796126872382684221014957251631962259922885824161394625339960101061126325514840487375157639447908144397422819037734015665636733692104053128948967233699829203932839584777087934828576972512237740570772025117883750077016907673891207985072133092401363462598054931868456274840282997678680559584632945207,
  1223179323884720896433184834727261736538290977370113047886557684795076784003653505927122437339574425492734624051616224987084060817621244654410339284712955338800224204674384361609370122631142962962328987058589419562801352666484139122729567714126718920722516535755889125500158112191259063930414662913213531738426339612220256661923332870569251407627584019202451833406016771133535439166118969890976428386429624945330678,
  679739416270072362992224644258629181698018911454914220219489153350332391016490480403146611269119454469546796524616289315527096828076462269932842874966365867312161245336240164030026595610356552591592254164647190793881540654556944479275575042230322232338600003324330094505385649364740329301481687400643892684024638970763877896027277657013504121314530902487123967592901129584523013978349933363092402529366998950998112,
  894585583740037399591135218389649432229962484919232722907437627077949523791659487179501704687278116033433593682110965594613257791488690749361534618053740655730896246228712532457183082565527149523719636914895226953498115799691871351306537925365549589710108199045243963727718374556086827967348080905368588681316842870201458919575502396057724033052704847938594901148026321375169226403025097332204828852080316576306719,
  614474912025093621430053579426600197663721961276826083947802201834989334325646945622484155783400102049421446607705033913941861718634377977723234874539716707256391987525735320529490179652449516131527303968314803331213972139441716238165892693738551672891196781171485064403245291867401902618958631344164548910116384277717100058174362935600191805434872836775246993190592151717855967797985631691918437677538485088206623,
  644511472488014464200648767276458491711919707259000027206139864151409987523575166647665574091393559404142515685406975573640216682310256869339181867421439163270059980933049882359691032637634040414545248777019829231180406398318801979159819092084112867771426401755776511950903383257616742213787734860050968469359178037497078845958266571408860198515306498802796199042590575774124886918314384031948147269775266751799000,
  772966365779417460305242905051155760968605868479896461301175036429156637238062946074209140094819333888158695616764314600610559030198012329391335796700552035669460993654401036683606383041274276758743533528339255287880162367468214451640128984302315404188664382138878556794733044826482980698227727276023235119494885112568351911676599911965582636099525814772518791332460917461604275281975579155762485705970351317057156,
  1010021588826313426927581997806700674395010243784722648738085864589380127991205621245720676290055147733265963621944704137140246634810940050213510177564682688320204276683563988284542180748556998580144988567279946365689646746867355246416750073282177323599258489285310254120266642477725950361715386956227566505511835520129381029994081469751034028452424942597865369393486961668856248168563959604129602915943551455593909,
  606959927396118685881905438942777410150351181147615097300751662183502681012218751994275795761205262919273460876208580102843818397419231820458373342861830853367650361815083256172762680257133093479837377274379176471983529703792541797857522731634817355149191134107344482472445897306897121796998838604500478213512916479876554942978313935837770580665192594331296792134701127664456294788460428642819083628963270142998689,
  684958022906271997969762463339850693246862663471902352466073630139726533004420606389391652966042372071342820722548063862984051735814025825617173215205368019648093435470522219996678005815554492062171736646298142887161813950669643256854489866085576238426861340089255142926369649346435737452547522938743543123999940152265892927913170366666387330870813701651867223226783881378654394753979897642016603960687725771252446,
  334745366280664552216449707686261902875664898473942890091178889467993699855158465413849685816395241450855115946130543908708503581588094888051331998803064406790361499401275179191734473842072114823866182226610493961923294757482540948076722590505634939322341572530218969822935062061442727809238978851400593221749498649598020471809794059166319274913762775179847006698598875330140623406118029105482860906654725337723807,
  890624519105679124347095235739897020456503520172769409430261428796277219013717213012876429279124778962151784204827914541581417333459957029611726899178772889091429978304775633986980859024841960388909922695156654032743495830228199065131570699501372577794874290156262622661753172639829300312674944085805516480180851826185660347151639513832964413310902705755758892025344743660333511245983285337325397087942222305439201,
  1128484470278808718501811842824294439480558996706368906146256457371641431563207635632596797998485474686372756660508301835834240706995748553502003628448199461672735023818002663834322141478412820719995278022104967404536388879659840925580787139148059490265643428086732978986401749003540917947792872735627228143395037494460888362668749594703410062518701810504300427553278182719286155611887931650726525450617275326304213,
  894516590159030880625865527619403566347774275100384783798676377421552144213912516303049361244257260187058046230245775041386680075510769798955448995856490129534907002522016976419535220507412105345771803013226797901934891923450785487502681715598965485606508122777559661464613022119703551304306251136533708381206032256671881694899492024068889930066408840746481046680062284947331397435007128131024073878979645666558857,
  741156432550154723640563747200528648491812741804365223940923253181384430860149308974031815573679481816335301363123393761406005091833876587292791111817162884438474361278515692078521438024798554297269081555423236539102485781096032196563934515546193257193438533220229124301809284597463401783630788410209064672699218884731318909118611475741073133407588576522089162161654258033370004492208053781997901725973359898285720,
  764198042465541172978841002897886690934549129750417012677672899742536631958174417137342961090045156467993702938449896576613551646162674641923424435409154918022835958217907449700264292375683802721541243355325241338435399953180668265724226352610763764580688654496836825901953747490183034580540414127805350344800356351934915451983953503473443667448728574772811665637083814538743442419527315990635374021652672685594855,
  774324819046848264838825868055912675781192746082383673329652890666520051646151371548347473852405548885356408009284652336674529078751100241000062519594930195584173403151903277736654601464062446150557045237380192626009803690357328684921049134583248881779850588639711222494207866154574647169000151830652203009864946996013573178308037442152405420417480610258914181446128060323792171030730801358034860015895106831055990,
  801384426893095829872060995530763970938991550506462133572137951790606809984091801644162196807838279740550568190539346138188098929617166848498941884341412514716785489719155135163957046423724761166859239602122195721413992472856518872599732089410854452371241630192186944551403702881978302531422695295922091746363476281638070808420737452086781673720505482330714799513783345490293066363593866439373878607261506581785343,
  289568888696747818075286395214026435140703139155924255443180975341502746142326960154108009265659022771504066929434269901839289233200415207980221562488244786359524961470905383642745924063610380742834988790956410375927850842210366389615085695951060785745489670043751201241741862008232827027789820746584422936500607137887603759550650097119612780994948371257388349467950653349828937613880072561765219710529352587268504,
  727107722234904225921355053547557703317790568466601356230661573505565291656202114755322217037869084777566636090181057587153712744903206003509504137207855988681223302335119344783199997386880093452432209471554243341602843570411066981240220495880930914504280080987058982007067827358905985872411789458060590645631430777785050282470488537729043751205245534118632020220750997959838518028629662628281619161710904857006707,
  770722339229642344839315659870846928027458481508513456760119994823995309733181960436123398157754120124106699790882408873111301161428763220585586236135967595175441134272452185589655730943518981525926647910008697092285416656603516922902709389253686494230018809137900131555538586526127106322577059112135761706383836560131420376413982561343740349330366160468996937012189381460665066452978423892726127261301488212761321,
  669951480268335202198912150467723928788420165872976393216522443766603096783744266803197558722505224935982448171659288128371395410572560349024494881056134844237191900238608015426920667775285141081392340101625652943615369281788915240495124746220586346200277694059150875204266178308345779863160495776811812991868677658762473086040140303983170796374260309397666221688697059184620122100747550252697498203932322812298385,
  3074465710138828922239662280094177002247567456849089975596399071244464663880662448880545062496798553000166365150994493739422239071822682412432832516330252567103725089992420710801834303367042090388703894572131328490178866128499656587167052050822029100712718264]

private def model : ClippedChartReplay 64 378 33 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 378 33 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3092769733298201696684087192441253440465138028885133245848566495747755061064639322805276897233583680135035681391500199060642491862979054611680698209560357271413504990179276974728518478655902629946026459960512410918242264918690722516297993709293697 (-356215069123432649847/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698342301687236728021393539145502538050794466606675663188994129583931565718254996895710717263615992952493525537736224026423061231365662417080761889727977484450371004985179115944538115591691236287184973443564095836727946672203459184816577822658817 (-1872548924373290368629/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2725445618461588727774134755079633424560418915117968558680593584434836982874429711205742829600048506326378550767266480840086065380484337361861509241883191557723219703675107578194944488132496069637156009926263552208023620012971932153128944163307776 (-373441672491516458037/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3241002976054473941950382643716371102970727037545230866404843121758295251958438652020298482532634209023910418094277573009812999794797774042884239533105155317260497138417121516952237592754991144059133328489200643193370242657958213777555260098744450 (-74657618435404526511/20000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3081189293654279104011212622943584528137932350297134530292397156635078633024501455578011151753241383969688068228847730812588782572454320703883715240636088350871650041093394011319793893253470985931135448344042663635912785339397013394834871858245890 (-470516047954519822269/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3214040468991153599627405389267756013441341734241484218308815249207871475997666163267563488994969780556328189545441039985490534680808689637633058180053662361067418344261750350020068840890200246265488110520881545692650328494177964304206442713219331 (-1850913213073734783717/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237046447178089657051839699704963177302091657581187466335054635521116290026803445829489286737041110334385944554659310857649881952263768097498669753600399551423510398248951916609825759820406277721033026330033107458856760759512599286395972156817667 (-940654976219795479647/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840509188078540579784481743695509193912604994423454506117183870031442953364986156038189907503456658418081363419846755644943311225804474112305878570089335990152007694185675010866907870004707160852313510068315377690192091392883124468637855717961987 (-1870019325939177355359/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2946454143770802598382331818182229641995658196899285037533680980098157993285586624059409121189221681066988883068207987464558732638702646292717785407739058911692647723225911314743535463433642327126699389512053569490367250831974505870064749592080641 (-940581255290237262219/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258158005998939798954021355866724334907752122472186305072632785538550624077456268775559007220117870361392798403003918968794328858716684353154916990988459636625490245948426033565939952869456173745794671596933145671341382938196103941577644776243329 (-117269983863248666259/31250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3141483798333271627586146797511251102886637751692845225812296839142811986352165326585183777869246775210644205666497173348102004338867261931228126514376176717011356305834107717842497821023556081497771080373986957079668188450034123656920806840750209 (-1877545749002140920597/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2861124526809700121509618263192847877231471287889919606058364970388661732311244484654471635525991255654633860195209655387915787659565951682172653631063541955288528696237602219149804530711933493444198920709909424582260373730976749544960141007134978 (-1860161174141244821607/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037382612074944159409642528346210676822750459153913149029382540266235296922996681233339972993742122191475354302721045667845769812357718396540782104982868190730741041225195836606498014939207896447671374755430655410334332189932220584650262330663172 (-1882963960835411570253/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2734041418379649630907123399686963074086337627463013118937371940980763210426453566538732633197347530537126516853381785957559506042534735208223827235236445370353864549838403726614182001814776771589235758172774322108582467296705345965041688446156929 (-29005030760842601883/7812500000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 985685976370972916280372085651089492172804070400234745828069439675996172851783796897186966531506329785884212696627013638049184783006822493636577079077034189821281598927348159701282423322511121046678193045139076982346219586838738049540864040411265 (-939862176521302616829/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1019209132416031613823331933253120689550955297446103932635767358380697131783172465732507710983700695373848608790711484218929124979519792175773347314221453768132412328168868952989966278804757974061891918255446582406322536032550300022414024709325058 (-469706716372808819901/125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3021722378125973874383572999151870475679273900942575175552835343736147281177976687404674044995562999117822004520658854025019627238610964899318620516075940982441411314712082093701341755288819870615742735340011371027575163199112602648514608293384321 (-1871190114617481219753/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2237480791108206233815864622054602277713634363713057106741020145436399954341086990610102207642170192004919199289163680534829774124537017969097606555945841639529597616993192242252073418220166938571000967245188082022816461370898021878232351102791939 (-934440768477879489603/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161736638572269048588273237852954305181472387125764486223526879837856526206665913878175372542335206263269340436636153510901337109873032893122920927614622916332395079303885404759317841598264658580295878613546270262197793418540026626517710472675587 (-936200927308338371259/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2938804498635064194667840615432334968296456422617595012801312975586373895760187904430726821019661117947035130972189157148870502434805359997127027852648439958421924842395194920644646417341348707185867338649254360022583499469127453281387475027460355 (-940942364687204724447/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2292510012796773297610919288283006011717420438665985479081030976665499983363821654420179099235338692565012296638044801454955271574666466191932513679924349279333117095795626584053874499248245828570993182867475257239767762250550525825068439996719233 (-941323408873697238957/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038658089560064754578236717635170835392830670731433948439353339026453520482543558088180700565887314373832370424722736776318700388373040556839953169927970904942378311533631118779671512927582937630298011958742090784802193651069151379347533830037763 (-941526340003961412459/250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3053939905688757292046110369107889534255984296490862360528479317706969074418384979201912922658006086812850635763699504190956099363416320380882372631681083799573678351153235955333314168707523113800659428396124121641522396343100771517235513285423233 (-18788028972991588887/5000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3183144666914238578283776404003867815561866107206939609076214141463741221077329314106240718883444760902884673111810244954270016531121407410602773367819150277144657477886414060832579311538759661837541849419508490638649214008201350876859858722533506 (-465143194420835019/125000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2868653861169402200442250508072617162142425450892121102510353713001345983237919726602786763296114029801510197984163930596651066425717280083379987032822573471574723557911169203435777026193168797399202527694582401516986735862851067929201420604698753 (-1873867104234963381741/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2556496704194486051538100203850007392403307282162926729828548592447648223679193046456000759660590552445739506804595600179827121896719973148937153507281228680001957728359684098082142403419162269613063067126653900396754226335213319708155444106719362 (-940502178307517690259/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1757170062915827828168234156946283459634074560221056500195165309478347083698171904749678041762363515797598103628863683282733462864872195921524305528819767722398551179926940790437305679659446159327857116863593561764993560834773499394467318830088322 (-1873832554601536648623/500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2977062101209055335691543931523333004079789664386629055304081933942487970983180876596686330029343266562013828809926367918085889701999882278187815312203536350603803998971053286930509239817247082277642288801966792087117407213175720357025729365762177 (-905360170634099019/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2996655879291553762569636548481144916696822607353146415860092894618364057026719247316888154818576351820238074977304194936625443777401860831163113480409478401135415741592019686600645347432554917281313875642190962713012399014336291083843597498392705 (-469787751203358706107/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2852195326169995698952983734685401799788055497362787510154903272335913961584752711839170707644058676939526812982263452670892906647799472643163270112414745142750281231777263094095900553644905700387095265102493280322489631011939653698816597099208963 (-117125769364489801767/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2078537857623992909831091299650751420034480337568535719202556337964346820784029793351577862535654477790826643111354101074778153781244191290156728727533485740446882201595523719679755538418600265470714916575202702191069112237441101107707277592731777 (-939437072039321595189/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2983195710750843497263583183400788266820068264064698493846640839437129688675383639873001488581505260068499591701174723373774633461872533351535682927487561595200681640175327290365433504027241975085815371902260207116065585885403375804731216317616258 (-455657837938945377/125000000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2599831478820487797241658533699933290880515780264262381390405263314298534546072753141078159764047175845784694185851814242930201785402919605592533441373282657736674800689054447457037312118320566830643079593843800466905221369074235910501357406187649 (-375165150019887363009/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3180733684805056413270578434396170432569833030655689418698024687720293386476009945131932074644773116347750192182677328996168121592298309006772714350265813859089338183561576021800932637874048310169198672941461860135505507468680596315231734131331203 (-1878662196191008169637/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2200156866836405941705845976772299612700625682816111356102372537976893212456708413299858782790163732484655468618554865896180273588623503719346166348721663520523430008899735738699273910338168117946772200841254857878951124946675269460229021341991041 (-1879644059349536475987/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2163991796588564469937892574535338659685136945061521705145519455604837532019724097466406005015418296429962226759466504688168462715219779359998201812494013565726692352058335273405100926306334066881668941907888747696158089265194936838552272102203650 (-935691085773236628699/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1360952321523497949553245713631908552709937822752394924205048243309696172078413738929795633262045739300648525802570608371656894001694998654147115720276223561181686398920396903170009052352422369478855209154550147816743092402965673582121119084736770 (-1880120448111846797013/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3259913048235219098318844115102163330563235959341663479113956531387389805765732839024425803917382551378105330273746820354547805819580816150183309959750690491996658629302127635477790191763196870030469493113881895586089622310136933579961202593501313 (-469332616279086678057/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2641352787943128632624121823326410801078415411152458856751252074220000529813431516429685412975558287961743496849058088246148804009025976581165063032948316308852745490220700118332318410274306881063231447797745897235348040196469845661576375482695939 (-23206297322158381587/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698854514592793628470860560114500096109372361277820016270103233091163785111228490116928968302888640331428235186961372469748206541765268162590161257329483506920988549629288956338915342815872970248365677131622882390187327086829863885311210640367875 (-233886850553229077763/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3177292129808954314663482988666858859441903679197270697548304238349735007475534207201264999820924181842863486420405319704183125225042592956391041683667784724568640519517290507062839405722932583623392564568320288610203012582375113709561255995457667 (-914875208418992413737/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2607395898396756489739600327974624026765143533866377283155356276653281351307283284927315232476990214447657100611994582727427737884775280241976616039090664297686467782924899575361003372971300441017398947994393696375526454507705547221856105524347139 (-470347220526251232363/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2068266198141043422885513699130754161738315920390078474801856130041163534494465302049195053017110806671797611839882540036832355174184720524556092842128330505714100573173983218841557514098209711793888353498349085110252149780462143905533195307860227 (-233818453190423193333/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1176823255649042167667102602924784562404499388902633745957199954421331867172193684430857365736319401641418179237848965995803712703450476214436843581127586911332508839789169045838671314786276469401843505155440881269025880798189027579608232021364995 (-939469062174553623429/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2187312604035071244955473139086282344709109335789768484751191995775331733421457342349380620731320058742248389338517611001601965590632378295916575562792235469036264571982367413692214234029779969998774207795932873775447094958037283953399283782308099 (-928597337420955905607/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3166770341643978333437643305434960920280792119049602896680293708699207027720580621265620353387275211544886227945501557389046013427392971827921057391547093736787074398373312359099280624725382575039682487713022519207465600413800495262465039206371587 (-93090056133438612711/25000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3210290414139805765366189675182235951749099805383044638024526841969358881291717269717997570086543474365328292344728711015769582996990617199870236215964568853089215908215239991833934374696115046666109093470095477548258291762599862092494221334020225 (-462188401608411425457/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3256385746741019888273326807854459955735777550050918231188189527452228641718858873529121904672504299471528092943685248591317292164584357856261539307989397392739728100278534548946801356483910279711672370648035073924104059096827646556021986188869761 (-4688247874954712157/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2816831798141462337114692838794770362796092887213079997977971818847111434498720079610858470116254817989482105387701431578204031906896721871854002485075814321126113571685851345960502793450198562319229811837263108346936401460042736574462300005531777 (-233180561913955288629/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 844099077000673659478790582984037171866819352287475542785041395477479891167833352478536585425360987602771053269284818941560380869627773303817827145780116322887063835813494511369239916685191228151083724754191326628537657586694007110393022941614209 (-1874274299866907661699/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2775476798675673407092626358814635259187529068394999813574419362896596716821483952212462907651064702141169716073615014848053178520062632716807070173272724069943640200885973931408868354617803361740906946603980765693484238799199947107308945210667266 (-927422379305262263643/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1420640818297039414428576258292859000137326710636707875048296018512596200820813686893400399120499778811556021377030539820546616814757260400490967497224832174352620726452249082407379876999009195456751124672772298485306631965152035945869737055326337 (-470554718270815502457/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1762186910274765617552285248764962817661471034718908352708467562740126545679762975945074755148260190562895585391266658529901436933187440001020252130456473894779101485760554192364121559251891779960056876482723725280210524598313569325661399536120068 (-1879077006546140645301/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955473842799497683029794631461533517330546876059491295621516455317805972931463441782085457285966012142994637768996833142482487994590376025499349011208769345380023202066735739168331287967641595471851392376966678093664970876727650242848519305789570 (-94073628509049802173/25000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 620343980918397078815444315554507232655171231498020486358208539386128806924160321699774430006352964884538486996393861736895439635992791046998370555864660773379248576055741032705903841633566139782885188100467257415051457321662179247692172344328464 (-117636435588126372633/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 613159560024008200942645718956627218820975703519051667230957205868277595287123705214758534248400819993147100100781892921308055186562258731306454690036372810992293239816510360680109490515260235644747926878030228487471000527022157517272423318679826 (-941439616223444904033/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 960208639287919600269509608998711920384636331973753313389671198883591873954958868956260755385940584043228106962792601807207391120753048087488084923325775878308043744321373405264588010902211769843661341040607486852848491454045204589571026141257858 (-937695824041555240491/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 857526009656943389696201021429315688885438326293994217158715880517433493081018885071912503948260638808478747389928037432957280320842129496168893877118285828341512917424176006018211736434449716590943698880826571140667381537998814316195299305894146 (-376268922947563931757/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 453843738670181548374074042684449084128682630913222730333421640611208665207950729805959316146900798484530874433617780618225962667680072103894762112937599341511110774873690055783486804508436897618220907751333958953814378174752780357005529879671044 (-1876081692140909662023/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2917628317377463311240522224995066630505425194445145579699210070063615873300420598561274573861135439349319414082495517209909041881041608418524270362859902314525548325119020999520667690269978069493346112592568611458731100036781874307975615427617027 (-18547602351205541553/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2043044694017988933493350434804120156934331526814564449594809330190667004423679090586584064945438390480445619781481551068233062471428245502554087765046962262519337247192976542341266947353322033839722906664841541831761202085499487037659102058189059 (-93954056017036396197/25000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2305256026572948025148774020690812061261974858644433602422467985651266316005883494095921878972619799714765858345423300466869991448822322234841764097864898670288530154790707873437358955612139090653111265238385265257170336157761742336411036635136259 (-467492951985206846547/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464961104618676327431698365856420088454381023422937366223082094830072087368684799188161426089478316886827752927199430646770556692045815463625072954321540246941281321114433804204252933972365212027986951469644120183104391947804851733240874404544771 (-46959508587521487603/12500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 825227111480534999175615903003239785938079444689300502827066544619928152797426213346248909596089484799500077412652986460984401525960984327969832986968485295246928776242220282860770028015013671914007774180222087662721729266957859836433976658702595 (-941516824547308741863/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 766913501979803672165680076987869862328967161860646978719143612322669103453826757184036220344892933316781079469005320607376430199118857396924256635151603680200246852475166511520713486930353536582174141420423362098455558046732465861361028424954115 (-470684820493533328299/125000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2383116217116519012978633796264058559377176569457026336758843697861295590417517568003621600406186610755866672441239786697994310377397650069915493530739483270441438399833814661294797981841031090912787074831493157623001598451981863200590165048066178 (-185636169773688591/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 575665575337238592228085543137940514546939580336743015816773777293196186652389689408117396613368547667764121191047145495271903198263626995062965019512775859419835531495518338814479241802518081188167679015834607628140697880027851217472046694649986 (-469190568886694178519/125000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤378) (j : Fin n) :
    Fin 378 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough378 : ∀ j : Fin 58,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h378 : j.val<378
  · let offset : Fin 58 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough378 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 378 33 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3092769733298201696684087192441253440465138028885133245848566495747755061064639322805276897233583680135035681391500199060642491862979054611680698209560357271413504990179276974728518478655902629946026459960512410918242264918690722516297993709293697 (-356215069123432649847/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698342301687236728021393539145502538050794466606675663188994129583931565718254996895710717263615992952493525537736224026423061231365662417080761889727977484450371004985179115944538115591691236287184973443564095836727946672203459184816577822658817 (-1872548924373290368629/500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 378 33 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2725445618461588727774134755079633424560418915117968558680593584434836982874429711205742829600048506326378550767266480840086065380484337361861509241883191557723219703675107578194944488132496069637156009926263552208023620012971932153128944163307776 (-373441672491516458037/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3241002976054473941950382643716371102970727037545230866404843121758295251958438652020298482532634209023910418094277573009812999794797774042884239533105155317260497138417121516952237592754991144059133328489200643193370242657958213777555260098744450 (-74657618435404526511/20000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 378 33 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3081189293654279104011212622943584528137932350297134530292397156635078633024501455578011151753241383969688068228847730812588782572454320703883715240636088350871650041093394011319793893253470985931135448344042663635912785339397013394834871858245890 (-470516047954519822269/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3214040468991153599627405389267756013441341734241484218308815249207871475997666163267563488994969780556328189545441039985490534680808689637633058180053662361067418344261750350020068840890200246265488110520881545692650328494177964304206442713219331 (-1850913213073734783717/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237046447178089657051839699704963177302091657581187466335054635521116290026803445829489286737041110334385944554659310857649881952263768097498669753600399551423510398248951916609825759820406277721033026330033107458856760759512599286395972156817667 (-940654976219795479647/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840509188078540579784481743695509193912604994423454506117183870031442953364986156038189907503456658418081363419846755644943311225804474112305878570089335990152007694185675010866907870004707160852313510068315377690192091392883124468637855717961987 (-1870019325939177355359/500000000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 2946454143770802598382331818182229641995658196899285037533680980098157993285586624059409121189221681066988883068207987464558732638702646292717785407739058911692647723225911314743535463433642327126699389512053569490367250831974505870064749592080641 (-940581255290237262219/250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 378 33 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 378 33 4 :=
  .split 0 false packedTree1 packedTree4

private theorem packedTree5OK : packedTree5.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 378 33 4 :=
  .split 1 false packedTree0 packedTree5

private theorem packedTree6OK : packedTree6.check model ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 3258158005998939798954021355866724334907752122472186305072632785538550624077456268775559007220117870361392798403003918968794328858716684353154916990988459636625490245948426033565939952869456173745794671596933145671341382938196103941577644776243329 (-117269983863248666259/31250000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 3141483798333271627586146797511251102886637751692845225812296839142811986352165326585183777869246775210644205666497173348102004338867261931228126514376176717011356305834107717842497821023556081497771080373986957079668188450034123656920806840750209 (-1877545749002140920597/500000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2861124526809700121509618263192847877231471287889919606058364970388661732311244484654471635525991255654633860195209655387915787659565951682172653631063541955288528696237602219149804530711933493444198920709909424582260373730976749544960141007134978 (-1860161174141244821607/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037382612074944159409642528346210676822750459153913149029382540266235296922996681233339972993742122191475354302721045667845769812357718396540782104982868190730741041225195836606498014939207896447671374755430655410334332189932220584650262330663172 (-1882963960835411570253/500000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2734041418379649630907123399686963074086337627463013118937371940980763210426453566538732633197347530537126516853381785957559506042534735208223827235236445370353864549838403726614182001814776771589235758172774322108582467296705345965041688446156929 (-29005030760842601883/7812500000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 985685976370972916280372085651089492172804070400234745828069439675996172851783796897186966531506329785884212696627013638049184783006822493636577079077034189821281598927348159701282423322511121046678193045139076982346219586838738049540864040411265 (-939862176521302616829/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1019209132416031613823331933253120689550955297446103932635767358380697131783172465732507710983700695373848608790711484218929124979519792175773347314221453768132412328168868952989966278804757974061891918255446582406322536032550300022414024709325058 (-469706716372808819901/125000000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 378 33 4 :=
  .split 2 false packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3021722378125973874383572999151870475679273900942575175552835343736147281177976687404674044995562999117822004520658854025019627238610964899318620516075940982441411314712082093701341755288819870615742735340011371027575163199112602648514608293384321 (-1871190114617481219753/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2237480791108206233815864622054602277713634363713057106741020145436399954341086990610102207642170192004919199289163680534829774124537017969097606555945841639529597616993192242252073418220166938571000967245188082022816461370898021878232351102791939 (-934440768477879489603/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161736638572269048588273237852954305181472387125764486223526879837856526206665913878175372542335206263269340436636153510901337109873032893122920927614622916332395079303885404759317841598264658580295878613546270262197793418540026626517710472675587 (-936200927308338371259/250000000000000000000:ℚ) true)))

private theorem packedTree12OK : packedTree12.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2938804498635064194667840615432334968296456422617595012801312975586373895760187904430726821019661117947035130972189157148870502434805359997127027852648439958421924842395194920644646417341348707185867338649254360022583499469127453281387475027460355 (-940942364687204724447/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2292510012796773297610919288283006011717420438665985479081030976665499983363821654420179099235338692565012296638044801454955271574666466191932513679924349279333117095795626584053874499248245828570993182867475257239767762250550525825068439996719233 (-941323408873697238957/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038658089560064754578236717635170835392830670731433948439353339026453520482543558088180700565887314373832370424722736776318700388373040556839953169927970904942378311533631118779671512927582937630298011958742090784802193651069151379347533830037763 (-941526340003961412459/250000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 378 33 4 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 378 33 4 :=
  .split 0 true packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 378 33 4 :=
  .split 0 false packedTree8 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 3053939905688757292046110369107889534255984296490862360528479317706969074418384979201912922658006086812850635763699504190956099363416320380882372631681083799573678351153235955333314168707523113800659428396124121641522396343100771517235513285423233 (-18788028972991588887/5000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 378 33 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3183144666914238578283776404003867815561866107206939609076214141463741221077329314106240718883444760902884673111810244954270016531121407410602773367819150277144657477886414060832579311538759661837541849419508490638649214008201350876859858722533506 (-465143194420835019/125000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2868653861169402200442250508072617162142425450892121102510353713001345983237919726602786763296114029801510197984163930596651066425717280083379987032822573471574723557911169203435777026193168797399202527694582401516986735862851067929201420604698753 (-1873867104234963381741/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2556496704194486051538100203850007392403307282162926729828548592447648223679193046456000759660590552445739506804595600179827121896719973148937153507281228680001957728359684098082142403419162269613063067126653900396754226335213319708155444106719362 (-940502178307517690259/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1757170062915827828168234156946283459634074560221056500195165309478347083698171904749678041762363515797598103628863683282733462864872195921524305528819767722398551179926940790437305679659446159327857116863593561764993560834773499394467318830088322 (-1873832554601536648623/500000000000000000000:ℚ) true))))

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 378 33 4 :=
  .split 0 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 2977062101209055335691543931523333004079789664386629055304081933942487970983180876596686330029343266562013828809926367918085889701999882278187815312203536350603803998971053286930509239817247082277642288801966792087117407213175720357025729365762177 (-905360170634099019/250000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 378 33 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2996655879291553762569636548481144916696822607353146415860092894618364057026719247316888154818576351820238074977304194936625443777401860831163113480409478401135415741592019686600645347432554917281313875642190962713012399014336291083843597498392705 (-469787751203358706107/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2852195326169995698952983734685401799788055497362787510154903272335913961584752711839170707644058676939526812982263452670892906647799472643163270112414745142750281231777263094095900553644905700387095265102493280322489631011939653698816597099208963 (-117125769364489801767/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2078537857623992909831091299650751420034480337568535719202556337964346820784029793351577862535654477790826643111354101074778153781244191290156728727533485740446882201595523719679755538418600265470714916575202702191069112237441101107707277592731777 (-939437072039321595189/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2983195710750843497263583183400788266820068264064698493846640839437129688675383639873001488581505260068499591701174723373774633461872533351535682927487561595200681640175327290365433504027241975085815371902260207116065585885403375804731216317616258 (-455657837938945377/125000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 378 33 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 378 33 4 :=
  .split 0 true packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 378 33 4 :=
  .split 1 true packedTree16 packedTree23

private theorem packedTree24OK : packedTree24.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 2599831478820487797241658533699933290880515780264262381390405263314298534546072753141078159764047175845784694185851814242930201785402919605592533441373282657736674800689054447457037312118320566830643079593843800466905221369074235910501357406187649 (-375165150019887363009/100000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 378 33 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3180733684805056413270578434396170432569833030655689418698024687720293386476009945131932074644773116347750192182677328996168121592298309006772714350265813859089338183561576021800932637874048310169198672941461860135505507468680596315231734131331203 (-1878662196191008169637/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2200156866836405941705845976772299612700625682816111356102372537976893212456708413299858782790163732484655468618554865896180273588623503719346166348721663520523430008899735738699273910338168117946772200841254857878951124946675269460229021341991041 (-1879644059349536475987/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2163991796588564469937892574535338659685136945061521705145519455604837532019724097466406005015418296429962226759466504688168462715219779359998201812494013565726692352058335273405100926306334066881668941907888747696158089265194936838552272102203650 (-935691085773236628699/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1360952321523497949553245713631908552709937822752394924205048243309696172078413738929795633262045739300648525802570608371656894001694998654147115720276223561181686398920396903170009052352422369478855209154550147816743092402965673582121119084736770 (-1880120448111846797013/500000000000000000000:ℚ) true))))

private theorem packedTree26OK : packedTree26.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 378 33 4 :=
  .leaf (decodeClippedLeaf 16 3259913048235219098318844115102163330563235959341663479113956531387389805765732839024425803917382551378105330273746820354547805819580816150183309959750690491996658629302127635477790191763196870030469493113881895586089622310136933579961202593501313 (-469332616279086678057/125000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 378 33 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 378 33 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2641352787943128632624121823326410801078415411152458856751252074220000529813431516429685412975558287961743496849058088246148804009025976581165063032948316308852745490220700118332318410274306881063231447797745897235348040196469845661576375482695939 (-23206297322158381587/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698854514592793628470860560114500096109372361277820016270103233091163785111228490116928968302888640331428235186961372469748206541765268162590161257329483506920988549629288956338915342815872970248365677131622882390187327086829863885311210640367875 (-233886850553229077763/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3177292129808954314663482988666858859441903679197270697548304238349735007475534207201264999820924181842863486420405319704183125225042592956391041683667784724568640519517290507062839405722932583623392564568320288610203012582375113709561255995457667 (-914875208418992413737/250000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2607395898396756489739600327974624026765143533866377283155356276653281351307283284927315232476990214447657100611994582727427737884775280241976616039090664297686467782924899575361003372971300441017398947994393696375526454507705547221856105524347139 (-470347220526251232363/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2068266198141043422885513699130754161738315920390078474801856130041163534494465302049195053017110806671797611839882540036832355174184720524556092842128330505714100573173983218841557514098209711793888353498349085110252149780462143905533195307860227 (-233818453190423193333/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1176823255649042167667102602924784562404499388902633745957199954421331867172193684430857365736319401641418179237848965995803712703450476214436843581127586911332508839789169045838671314786276469401843505155440881269025880798189027579608232021364995 (-939469062174553623429/250000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2187312604035071244955473139086282344709109335789768484751191995775331733421457342349380620731320058742248389338517611001601965590632378295916575562792235469036264571982367413692214234029779969998774207795932873775447094958037283953399283782308099 (-928597337420955905607/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3166770341643978333437643305434960920280792119049602896680293708699207027720580621265620353387275211544886227945501557389046013427392971827921057391547093736787074398373312359099280624725382575039682487713022519207465600413800495262465039206371587 (-93090056133438612711/25000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 378 33 4 :=
  .split 2 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 378 33 4 :=
  .split 1 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 378 33 4 :=
  .split 0 true packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 378 33 4 :=
  .split 0 false packedTree25 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3210290414139805765366189675182235951749099805383044638024526841969358881291717269717997570086543474365328292344728711015769582996990617199870236215964568853089215908215239991833934374696115046666109093470095477548258291762599862092494221334020225 (-462188401608411425457/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3256385746741019888273326807854459955735777550050918231188189527452228641718858873529121904672504299471528092943685248591317292164584357856261539307989397392739728100278534548946801356483910279711672370648035073924104059096827646556021986188869761 (-4688247874954712157/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2816831798141462337114692838794770362796092887213079997977971818847111434498720079610858470116254817989482105387701431578204031906896721871854002485075814321126113571685851345960502793450198562319229811837263108346936401460042736574462300005531777 (-233180561913955288629/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 844099077000673659478790582984037171866819352287475542785041395477479891167833352478536585425360987602771053269284818941560380869627773303817827145780116322887063835813494511369239916685191228151083724754191326628537657586694007110393022941614209 (-1874274299866907661699/500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 378 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2775476798675673407092626358814635259187529068394999813574419362896596716821483952212462907651064702141169716073615014848053178520062632716807070173272724069943640200885973931408868354617803361740906946603980765693484238799199947107308945210667266 (-927422379305262263643/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1420640818297039414428576258292859000137326710636707875048296018512596200820813686893400399120499778811556021377030539820546616814757260400490967497224832174352620726452249082407379876999009195456751124672772298485306631965152035945869737055326337 (-470554718270815502457/125000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 378 33 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1762186910274765617552285248764962817661471034718908352708467562740126545679762975945074755148260190562895585391266658529901436933187440001020252130456473894779101485760554192364121559251891779960056876482723725280210524598313569325661399536120068 (-1879077006546140645301/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955473842799497683029794631461533517330546876059491295621516455317805972931463441782085457285966012142994637768996833142482487994590376025499349011208769345380023202066735739168331287967641595471851392376966678093664970876727650242848519305789570 (-94073628509049802173/25000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 378 33 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 620343980918397078815444315554507232655171231498020486358208539386128806924160321699774430006352964884538486996393861736895439635992791046998370555864660773379248576055741032705903841633566139782885188100467257415051457321662179247692172344328464 (-117636435588126372633/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 613159560024008200942645718956627218820975703519051667230957205868277595287123705214758534248400819993147100100781892921308055186562258731306454690036372810992293239816510360680109490515260235644747926878030228487471000527022157517272423318679826 (-941439616223444904033/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 960208639287919600269509608998711920384636331973753313389671198883591873954958868956260755385940584043228106962792601807207391120753048087488084923325775878308043744321373405264588010902211769843661341040607486852848491454045204589571026141257858 (-937695824041555240491/250000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 378 33 4 :=
  .split 2 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 378 33 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 857526009656943389696201021429315688885438326293994217158715880517433493081018885071912503948260638808478747389928037432957280320842129496168893877118285828341512917424176006018211736434449716590943698880826571140667381537998814316195299305894146 (-376268922947563931757/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 453843738670181548374074042684449084128682630913222730333421640611208665207950729805959316146900798484530874433617780618225962667680072103894762112937599341511110774873690055783486804508436897618220907751333958953814378174752780357005529879671044 (-1876081692140909662023/500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 378 33 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 378 33 4 :=
  .split 1 false packedTree37 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2917628317377463311240522224995066630505425194445145579699210070063615873300420598561274573861135439349319414082495517209909041881041608418524270362859902314525548325119020999520667690269978069493346112592568611458731100036781874307975615427617027 (-18547602351205541553/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2043044694017988933493350434804120156934331526814564449594809330190667004423679090586584064945438390480445619781481551068233062471428245502554087765046962262519337247192976542341266947353322033839722906664841541831761202085499487037659102058189059 (-93954056017036396197/25000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 378 33 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2305256026572948025148774020690812061261974858644433602422467985651266316005883494095921878972619799714765858345423300466869991448822322234841764097864898670288530154790707873437358955612139090653111265238385265257170336157761742336411036635136259 (-467492951985206846547/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464961104618676327431698365856420088454381023422937366223082094830072087368684799188161426089478316886827752927199430646770556692045815463625072954321540246941281321114433804204252933972365212027986951469644120183104391947804851733240874404544771 (-46959508587521487603/12500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 825227111480534999175615903003239785938079444689300502827066544619928152797426213346248909596089484799500077412652986460984401525960984327969832986968485295246928776242220282860770028015013671914007774180222087662721729266957859836433976658702595 (-941516824547308741863/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 766913501979803672165680076987869862328967161860646978719143612322669103453826757184036220344892933316781079469005320607376430199118857396924256635151603680200246852475166511520713486930353536582174141420423362098455558046732465861361028424954115 (-470684820493533328299/125000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 378 33 4 :=
  .split 2 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 378 33 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2383116217116519012978633796264058559377176569457026336758843697861295590417517568003621600406186610755866672441239786697994310377397650069915493530739483270441438399833814661294797981841031090912787074831493157623001598451981863200590165048066178 (-185636169773688591/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 575665575337238592228085543137940514546939580336743015816773777293196186652389689408117396613368547667764121191047145495271903198263626995062965019512775859419835531495518338814479241802518081188167679015834607628140697880027851217472046694649986 (-469190568886694178519/125000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 378 33 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 378 33 4 :=
  .split 0 true packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 378 33 4 :=
  .split 0 false packedTree36 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 378 33 4 :=
  .split 1 true packedTree35 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 378 33 4 :=
  .split 2 true packedTree24 packedTree51

private theorem packedTree52OK : packedTree52.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 378 33 4 :=
  .split 1 false packedTree7 packedTree52

private theorem packedTree53OK : packedTree53.check model ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 378 33 4 :=
  .split 2 false packedTree6 packedTree53

private theorem packedTree54OK : packedTree54.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree53OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree54 from rfl]
  exact packedTree54OK

private theorem numeric310Collision110S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision110S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision110S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_110 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 110).1 (representativePattern 110).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 110 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision110S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]]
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
      (representativePattern 110).1 (representativePattern 110).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_110

#print axioms solution
