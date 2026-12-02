-- Prove2me | solution 1 for Hlawka310.positive_310_cyclic_tail_part_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:02:03.87845+00:00
-- url     : https://prove2.me/submissions/949aaef3-82a1-45a1-b354-b24e87b4024a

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

private def supportWords : Array ℕ := #[911787083669888785527765560460190995162073477643840509594420023019310534479984064373585494436176257110448902008532423964580555971961056281797505719804809856495834441637950052047885862817362127376557739334841328383177258692917490914511781101914685054932110133901125225124344010969929135386278665283941598090102170670253667083922008282663568149770403002773445829349719130916772534370728327322742799970775050407476422,
  960665136879402357482579082194355219488024281406394427987426224390623659971469041976677207112427532072335054578665966120978924872312454686957462967030938967744231633208879685577109024457710294548576103928654844406922549155713879010943552978462338741345162494978980090138539379560043930988211232141342612736297694770684861951517701185593236496244194661383639927488519820453769618482481610820881806534629266525556313,
  962001994369299585983548708750068884204416388924322924195316421515564217376044581241066151315692135121896359576579072155274661953973577633746926916915198960453426144608534575218334823295187057520647065133528275390198897121851492866515678819084506222457674217309932404702481130598637663250429350134575817034267603688539263980426352404054124530846585160218796515995083103870639748014953083688965456181567162447793420,
  442328462311433002924788076776232238506716755118121500071445586730069282748378768712817825757973529940093432105900581922858800000479875982680366430505187744655400367762751525068036295455980310389362142858402201833813955796725237149489909022570347314718466348796726306423968210206793861942468640882127738331846104073455788927458477066927055404480958866207128327050288835336946380361496273421984852209068863896551746,
  473923288533232305084485675176749628477790226950624116742352872041451828164471647462026266866254489089460653391115869737403229508524020156155468985890316030800426166335536005022855487360531963341160344895599430816175723097285912061740026655414465427629632192462982572757657039513386288974506479307671245831247703656219861310239252555040370407708352235763782400375365058493593658976413933994025709970429300440501451,
  986207641962658283478009550065873831515135292700683188344001026017205455446424938220069589247875786534354679018132464427353696984726517598268438211094725286123402675640092832622329495336380569573844059071687438457853936653079840810461825209658229361497234996825107210738734379528920456669696956564103223359917000132609276636943701626975261116587484855562699357885164813144864308842575454785341117057421359783784264,
  605300264416753029017781961558803993818640888104802445331932072770273232443518955395683428986925735508095248771843261505922194246224131893633270944205727030124053614280873086770599111325448825096412650622210494197979624695157079370865553274865917027314520777218736246608257510719102993473892167569387720824828011111138256567903704872177708630207102178877771443431187891417353743228589952369869669665744923745402236,
  926588490696851153836627343919162559631772927447121457567637583389594841461778807222136864375715562395863006067969145600663232884891401843971388178291981843603239601973075462233100438242755467404860015692630196685577869200924263251467326974625246198996287735885821299864026482853934287021756743809505271145240225177504266223458947006634475814467821957895825754047923960862854627175091617538856983094196190706194610,
  563719176106598868074830397475037158898634456263820504075731467001437761104444672068711699766834368769556294384606949553368039776657756715659051153139112818953821007930366560537254723551224493981816180883787873519670319571729303553186656609847192840649701785167351655357128686806141443202377512803341497595384048980635114424580090693865102248077210406391238674892917406456128068478747352049473290169257227894553800,
  1070880355551678904440431873468129965547855640736481347531338768954407902681972077537288842409116064355228229026448035139203128420188556545530279177720468910227568453343276773308955124503155081999120282470538900880575583360716978461861129846046434541642010510372271156114807027513783792610803033342237629472791659778295022731028753355097331478968657810804241637633740270279372154542912334174110783214099394571071004,
  543988851181459618544053149248117829948783576890014828103662593152993927708702945073407279063664988863886343498587994230347681292291892402541089064677517843649834106192277945850199738216194398143102874767051079548023666951209611616954815367101576587557738810563496503189680820434486245352856954963149528158646229988037632436885084089125347968200276820385809187770099958733132109734544238565256960093981755151988210,
  1077334441621831898798492047909764421506414221532799758231876631741715560759886805814891265689260623224441939381235058785911154804783463377426474469709635053806333733655943702743329186271434694740006499558572821139467079761847193707856095177980510050668935585700720973153691251972149573453999890100293093150390393442092677366366762480153369051530343087772822914706726960588042160408073786530247955469659543313866083,
  649410370448977760993320555513725011230008187057608954234139093193924435967034125365199657821093608832123022830036703540424736336592700864704561448109416736589323141240512330084690681570553408139058591737251203187239209853887595938969803390665601167662252806912348631150342781782567995797278801365553913263803241550420419588477361806685022296535116362746684749335369481455093065585137266544217765475559871676449179,
  943850100238279446799237903580523093822746530137984430686270361821384968442215461855274447737429619219525459200073844734889427026324276435452695913274114009936883295375156765234789056603228809789295468619485002995221595026354964121573858931222566294929742002958309244807415855698807231514795596708681030367173033489348948820413688402311137833805881932997236368060050630261729896912890130660624577864298953157332049,
  984681219635269470504063796641236941878296913594901502484005576809158767769561835426597808511757847120660869672894127966113536241898964658852336233125577925422319055650117724425688776547912460240897341763487394740362076100335154404565130947031464107836075886142390596071532711175194805399792005968500928913164690378823915782804189356946402764841284359852366940326427101458557449282299931115797725460264875280689006,
  885621883819143245111827156802208044783465116230670025420925748319225108551296108494083729323371775125584876529086498332614926326922374973260862578844938902373558748920835447325401715238357581943225145588621648708692172608705770353412991778305175438201625506929465078234935075738401069249737678696687080339221155014589527987669234975092814041733512158555041053891392975458921389260657016978391482610882459084711837,
  612376597661072901151879188048727517373811783913100830033788179727620751490613408140602589128905221917218604743989987594348384627949443230755578140858249770039890324141645108991418380236482058939885061337020579042035281069126624789770081142176372691706114752399852258193477926561864936961521293243062748168631692705745371434981646908828631380962428689557858475824564380196376185084656015611852897026497270679129923,
  1181502221362281434873020187000551452879223397992231489956277929263409946810865131460632502507904326536239828980931700328536394665337422889046719605891642621568955684816322870118640327877437354112543781948916855752261664669242226535194088869857226688075032631815288419121344803810791003858355464891696597750043853254754724976780779483531952018803152724122595839103620480435990087556644288579360176219287834220035354,
  900888663582264845906647505506655244528102236892328438019382614534057988165441720647991857709946652380635794988107156814090038203988458913758901767113342455378839994949896923791190558878085731501561890124771844841657060500136964784171387286529111637077399969468070380932819397735691700817607819773660214521530058864060400125503238303012669439996512655276451481463587085339071667402258473685542660271039587166551231,
  860469863764080499558415430262087421021267995667187758073429674963383066140344020791289111200547568734496990845273252161563613468250305125057530764763890914469787843012039583160780492010658068857421799596218828760970804731772490449966968291433688773364287342377983032396812512580800484213059262760493871131256773828695633268673690158403271121905086809091104726116547725904534258192240002237474755559173598688419287,
  8882036528440898136254384485665278762930408352709712276053496592793298497169963628977355057231072024276590061591992537857647390062857288535532500914702530740750540672086490312577918]

private def model : ClippedChartReplay 64 327 25 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10086960556369/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 327 25 4 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269586045047366216780563135463659846906515055719126077990952857374670237979861029614579492314446479805640515719299418247331710179063119524180582613671501226593675899146939578180201413736144684521870951657527917097440833730266348376241431516184832 (-1882900980177192279/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269727479884751101534509553474826491924611166307953104811139155480731416948038133462683724363431996876036781818991628261761891491559054537336088156996138896083838026147904141626004877524460974703940682540983184747602639369258204676390154919641344 (-1882982369062179957/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268710503496011410754931873982377437325880830445894251885794921217704952503489664813009944655258627188441410516353990441699337209367043461213277577225737504990694765165108170417976282565080007598281199390777453488339977715874369758939792520675584 (-470599179895632093/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267412819327806407498752737318235846302920979158815196188187793545190582656153724321431577864215677729411620717971856571411587888978769886070344195160218334027621965465178576431388574727150650245102770868096654866786645181655998082359350177726720 (-940824713941856313/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3267699517901489394214496270511483862594627616971821560164123092441457075814984521521442372455573193950069825219579341415447556059268440020140472331858665782378128319218244009306732164618010061010232454716372413906491364374091085761555615171928192 (-1881814587053061633/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265872638228468421622239117447522611541617783137623433595855487805548132149032272989258936549785615192695231296464898203133076552046980529736581011398629335948159889918640267579815808018074339624797354781488171669969468282884256173005417932206208 (-1880762471302753809/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3250211842596388739912337204366570514281560235201750822540228081938439719705916907037719877838641087399513574574231051378066855013733573841870416608304611204852033556106177225214255133479509093841055248848970415519618060955300738311131890235785344 (-1871743652881467381/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3249614794835332360946654269843876305377562572135579270042337825554846202041794983443038916138137266254363111529726451868430016418289287641530252267725060623361483169205337982698749206861038995878521663602106038771416564824436015386309347849162880 (-1871399833934751807/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268034767955261271132154253583580504359960635872700494090993878373735051884871893684594116610277534527483998500162537793172518917803088344662502478609997517462520224998940037268844412220481003396689201118801105892886586567354525637642783856914696 (-235250951093449233573/62500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250604760556233000408270576818766266472467510140539001683280781638036390169551224733554240480352807299194866988771995324597144023518043439371056385912595319135270105938832417466819571742168636686731962179270029582967058283823605252313561627001088 (-46799248439404844223/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250604760556233000408270576818766266472467510140539001683280781638036390169551224733554240480352807299194866988771995324597144023518043439371056385912595319795409235403710246845998130903629580740932353331315984198862146563788591984805503304265856 (-46799248359688943019/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3250841318787011843068693710490332594990402767728530891417342668499417079893900300955915421108660018283102315279431139942616805840888484799098813309848189652579289221710939623532051422218841564755882745931366938080725149621216081322939303562477833 (-93605307930370212999/25000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268979073405454565639772534418963488612610194522852427530026332375811483370841787769920366633813114959763553641171985447663233280505998700305970150166779516731424564814732249563213652024914512317463426154034970774857549474030396209493541879107714 (-117659464284920650143/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254540165371269283159951958267191946451578135420476616928987783385621337616666649810415668068061919203561196005147224796949909977535877752197997197518816452222972750415950482709675473757409473716709426372396344953730784612053568315977141202092300 (-234279532843883075067/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261011186862133891046322106227761349069491201699137267566339801675384490203050422642036608031912500068588962354600476836796300046842657256065158964813602950801763952673250300408821586824942829920614040644219074501615265084515134174384140050288770 (-1877962863538729893/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3254679412266418430551906030936105339241368715072929923123307427325824214785953921992506932503619280159175402787879695481756100236270981955217049886917184519122108566609105310733321838096139723643725075135619857938395225675211868218378356596310285 (-374863295646700803/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231180886607116538470303037762595461400318826815734471942548848163389825550235084362811001568721941632319143661509676750857905583218493709149894103280709504966291661437389214585763078975711333308090324133227276115151607573012284245740800675299458 (-930392017853911413/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266203251928454898655005644842238036981169411817871144214526192735833328527156603327932280989262801442227525890947159436952226254394508288494490987403773837964331786276350044543833924434616494685755868349112749254297186000354439338706725186208015 (-601904913384243/160000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251488558984834600107255027217145899760275444888615972584502233334396542066724179033421123717473665863584987422783010930287281594567667238096557335757551496525383876852597601761933548348846686829773743513769401520092316397875347297414423588536591 (-14979831572502501/4000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3267095229093509118794139242841535623144026283125583070372011748777871196475484924377064349144614882247382204319712403764130907718465405192753905660924997136128797741153970495224684716215050971949392650059017996953148009788405518203296259304751375 (-1881466535903897457/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249734272109565661195050948873828348341984052616482401363383569758312754454697926403742116709363306240763573052840295365402394859772267911386360461295905941388862077458566094480287618807597718677313446176342035858523371454869251806914701070074127 (-1871468610641449359/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3201768457272202700955931757429297456146621972317123934194735243007274796775759711447637408833096829766418480835557984986224064521241638687731146580828016026744913214465200148626600588195141360160066070861593722945480894860475522422511768900108559 (-1843845939172956213/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3075047088625136403451317454214332754597514458692300471267958977216475710054744440357086395952639436551818835601055951095203319053228083699242766993604329029895460393761044249745003066115649735105226996530217549945225535371825961900446234328334607 (-373502314863137967/100000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3070147556645126896896609287779702616753077655105953513914096087534989110907613279357082833641151474047226802229840198045587869374533774956032637897716030007396750463380353158928603121014195513172022055374802100634903643024097360064080917362016527 (-1882536231334216473/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2670096227892518472815194111280991881372791158334444638877175058851179191431854515154968290066452390037558033037609075130927564029195219714770478186202921907894211686643709308711798360358132261670053080365302293231516991748042221588199439087862029 (-1875064583663301927/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2331577310279594120958535107973052930167555967490056600685095927762511315894850427232775699298398497957691416664975300071874373505531972200963540458873895560284992783031902677936056826615900622419173202247088890652104520202062710479504018213298306 (-465521359898829112389/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2092485572626243481616609087234602206725330095773885891854344273001762314215135956109599258505690239603550577057961603800258046968684232761651857679282480991590110558697930470210721696735621598233847489097086572195540887316642999947243635394109570 (-916180467958509909/250000000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267579806204873657454035582113260131683623631996191337719858597416431297405436817953678784594966446261606914908351573707847177945408248881410330258025680782368780051911272017888855640771114652801168464465289801714940479130709696909448240085794944 (-940872790978568427/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231681404440484280111457056154246169994701074228089619650854885282292192287355897031331651473449171842213190099021869539058544090109451802046690336745955594250571926395956950488808504353149024290779087906212246084557094385769872291357413246664978 (-930536168486111193/250000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3212800244353569340514440299054183933506043586484777712197031897388290015276061418817414369686632472737191299825813345488995176443037709693556400510085052254820034682795583484208730721316897244909893068480794068061620164103279026193661957478486144 (-115637434678515063/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3132154647062251292257772268399709257923666606982751440868461224885070525882721800201272582429449302302150931327798768424802169965676625257538342706985418021404736035228771552774129970901248240091654742156701026662102733800976093953248518270255378 (-932474208596859627/250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3231648767635467177285145236844385387018433246736812269173420380873430269244392555547574996035846713229109504314686855435919445217088204249644471066318027785913198186992727166059095731784850776945817194385273965965445545145216356684692884168728848 (-465263368576408434537/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3095334548584104692674891871174475003516542152464823565430917358649899395279004703092146323390650637209313384499814906545538242038713850188760981473508439087003446306978587062503292610951902551393296724379257273006635478870649349499257789872857219 (-1869198655592714859/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2549663838732912075247827218771090351576487975854330944989114353216865389273134579965055794107692913490305175621422270997286034968458701135429060158469365605155707949367881731489722729705107159460311578612635342174780644235554583555915639433363728 (-184933769658997671/50000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3018743078021046136251352662144521462180555993715543777979912405416264886837119111868770583713477676029432007001021299290987923956727042274305582838464487327333651939357335998081503388029015673103706537038479086743526719542764269294861257174581522 (-940762849915997985093/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2666280326398646117558220864643655983373847905443029408819858628628494022382454200190929777292645700414488759077125989136393235311300289401209573923353111331477773952894843149953372540847299657844068020189729101758364993966768897344259176804548882 (-464774235131928099/125000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2886718189488289682464327187553032370320452061728615879563668760948356411162434613877210337517542296491096515047612004968966621901764210227463004443923195478702326964619722041602848263137329689720512336108600389381892877778046310430187316412580114 (-235121050697747979/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2328261093117285670171704920738214505640155214094797874462977429402713139069717062708016267014864090836465839981442453115316534367726134563729296859754099915530230489932980821056663444303684615712635514480205551005314178040556311079792094448877842 (-932847441531133893/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2156312770514230359612654223854012409568416711045535195017567221475756641862013349275859780247539005104069170382971728280916744529424992671059374224574710991250589017629404520179837311983427603905041667765165466462681017552504286496998950038307090 (-463928551794266673/125000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3009322475973955409851626710715945597719733699653783739909926674358701600818434749184677537058799655389901364072135974447591383930756085534792718718383799745327976348813062613674770476139403979528464798557474427840066332837639149279848952154194195 (-9408584636106473967/2500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2811304222552056000280067121913639100091704404333912093857947787606622411670091352538823228263270087005116381970215598954745198723661224868799810434685423882311066935887737045723986215069157121217100955340277980945142302406774827298332131408642322 (-1860700020041073147/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2821806579706224123882782134559409345361777396011705008587293904191913235005542991707227884257897339880469410491922720918264456888938987279447006519263114754022675294196699200926722276130902230403838495579196737165807307584414401101513446408487188 (-188008850833982319/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527571196194761368298790504717578339377841041554365991335629704670666270032958111844896213959320668556708055140341843542395979783289801313062205598816291353064943202116982819846645720365523385923216256729862973171341674765412428844160588416237845 (-468754832228243588469/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1966887477894872340618585785505225830621491580257305673980805299661634377294565816056821790983096270659117398751747360068060557614214910374832312459733104794731285839790910986054472069215588752999110947642415326015576173073713400199669298382143762 (-459600549266335449/125000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2631016818586606532465744309589181017513626887160990590017057152155211247733061041895426766236918914985046378507558335062008228822568746519803126599533154811449440205121402541355736353311823582877235685283724038331097353463817021143749197993271568 (-46282124401391133777/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2180423294873200279991902295764714321541966664882108898329726273290777469196255201974015208876486405899446020274292648888939613097145642741789980342751387429563868847178006505702713887274368475713513745546477219358484230834698356793766211013738770 (-929836707693535737/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1980559876832452624365670983508222276500966022516518614521424513636360802742571976930829314757838177579826447403646970953599700288124773309529905908892279634476863216234845103090184003589003180032768680699412740657646813496462588665376965209784600 (-935497588562937861/250000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤327) (j : Fin n) :
    Fin 327 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough327 : ∀ j : Fin 7,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
  by_cases h327 : j.val<327
  · let offset : Fin 7 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough327 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 327 25 4 :=
  .split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269586045047366216780563135463659846906515055719126077990952857374670237979861029614579492314446479805640515719299418247331710179063119524180582613671501226593675899146939578180201413736144684521870951657527917097440833730266348376241431516184832 (-1882900980177192279/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269727479884751101534509553474826491924611166307953104811139155480731416948038133462683724363431996876036781818991628261761891491559054537336088156996138896083838026147904141626004877524460974703940682540983184747602639369258204676390154919641344 (-1882982369062179957/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268710503496011410754931873982377437325880830445894251885794921217704952503489664813009944655258627188441410516353990441699337209367043461213277577225737504990694765165108170417976282565080007598281199390777453488339977715874369758939792520675584 (-470599179895632093/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267412819327806407498752737318235846302920979158815196188187793545190582656153724321431577864215677729411620717971856571411587888978769886070344195160218334027621965465178576431388574727150650245102770868096654866786645181655998082359350177726720 (-940824713941856313/250000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 327 25 4 :=
  .split 1 true
  (.split 2 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3267699517901489394214496270511483862594627616971821560164123092441457075814984521521442372455573193950069825219579341415447556059268440020140472331858665782378128319218244009306732164618010061010232454716372413906491364374091085761555615171928192 (-1881814587053061633/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265872638228468421622239117447522611541617783137623433595855487805548132149032272989258936549785615192695231296464898203133076552046980529736581011398629335948159889918640267579815808018074339624797354781488171669969468282884256173005417932206208 (-1880762471302753809/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3250211842596388739912337204366570514281560235201750822540228081938439719705916907037719877838641087399513574574231051378066855013733573841870416608304611204852033556106177225214255133479509093841055248848970415519618060955300738311131890235785344 (-1871743652881467381/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3249614794835332360946654269843876305377562572135579270042337825554846202041794983443038916138137266254363111529726451868430016418289287641530252267725060623361483169205337982698749206861038995878521663602106038771416564824436015386309347849162880 (-1871399833934751807/500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 327 25 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 327 25 4 :=
  .leaf (decodeClippedLeaf 16 3268034767955261271132154253583580504359960635872700494090993878373735051884871893684594116610277534527483998500162537793172518917803088344662502478609997517462520224998940037268844412220481003396689201118801105892886586567354525637642783856914696 (-235250951093449233573/62500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 327 25 4 :=
  .split 2 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 327 25 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250604760556233000408270576818766266472467510140539001683280781638036390169551224733554240480352807299194866988771995324597144023518043439371056385912595319135270105938832417466819571742168636686731962179270029582967058283823605252313561627001088 (-46799248439404844223/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250604760556233000408270576818766266472467510140539001683280781638036390169551224733554240480352807299194866988771995324597144023518043439371056385912595319795409235403710246845998130903629580740932353331315984198862146563788591984805503304265856 (-46799248359688943019/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3250841318787011843068693710490332594990402767728530891417342668499417079893900300955915421108660018283102315279431139942616805840888484799098813309848189652579289221710939623532051422218841564755882745931366938080725149621216081322939303562477833 (-93605307930370212999/25000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 327 25 4 :=
  .split 1 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 327 25 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268979073405454565639772534418963488612610194522852427530026332375811483370841787769920366633813114959763553641171985447663233280505998700305970150166779516731424564814732249563213652024914512317463426154034970774857549474030396209493541879107714 (-117659464284920650143/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254540165371269283159951958267191946451578135420476616928987783385621337616666649810415668068061919203561196005147224796949909977535877752197997197518816452222972750415950482709675473757409473716709426372396344953730784612053568315977141202092300 (-234279532843883075067/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261011186862133891046322106227761349069491201699137267566339801675384490203050422642036608031912500068588962354600476836796300046842657256065158964813602950801763952673250300408821586824942829920614040644219074501615265084515134174384140050288770 (-1877962863538729893/500000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 327 25 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 327 25 4 :=
  .leaf (decodeClippedLeaf 16 3254679412266418430551906030936105339241368715072929923123307427325824214785953921992506932503619280159175402787879695481756100236270981955217049886917184519122108566609105310733321838096139723643725075135619857938395225675211868218378356596310285 (-374863295646700803/100000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 327 25 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 327 25 4 :=
  .leaf (decodeClippedLeaf 16 3231180886607116538470303037762595461400318826815734471942548848163389825550235084362811001568721941632319143661509676750857905583218493709149894103280709504966291661437389214585763078975711333308090324133227276115151607573012284245740800675299458 (-930392017853911413/250000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 327 25 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 327 25 4 :=
  .leaf (decodeClippedLeaf 16 3266203251928454898655005644842238036981169411817871144214526192735833328527156603327932280989262801442227525890947159436952226254394508288494490987403773837964331786276350044543833924434616494685755868349112749254297186000354439338706725186208015 (-601904913384243/160000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 327 25 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 327 25 4 :=
  .leaf (decodeClippedLeaf 16 3251488558984834600107255027217145899760275444888615972584502233334396542066724179033421123717473665863584987422783010930287281594567667238096557335757551496525383876852597601761933548348846686829773743513769401520092316397875347297414423588536591 (-14979831572502501/4000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 327 25 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 327 25 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3267095229093509118794139242841535623144026283125583070372011748777871196475484924377064349144614882247382204319712403764130907718465405192753905660924997136128797741153970495224684716215050971949392650059017996953148009788405518203296259304751375 (-1881466535903897457/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249734272109565661195050948873828348341984052616482401363383569758312754454697926403742116709363306240763573052840295365402394859772267911386360461295905941388862077458566094480287618807597718677313446176342035858523371454869251806914701070074127 (-1871468610641449359/500000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 327 25 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3201768457272202700955931757429297456146621972317123934194735243007274796775759711447637408833096829766418480835557984986224064521241638687731146580828016026744913214465200148626600588195141360160066070861593722945480894860475522422511768900108559 (-1843845939172956213/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3075047088625136403451317454214332754597514458692300471267958977216475710054744440357086395952639436551818835601055951095203319053228083699242766993604329029895460393761044249745003066115649735105226996530217549945225535371825961900446234328334607 (-373502314863137967/100000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 327 25 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3070147556645126896896609287779702616753077655105953513914096087534989110907613279357082833641151474047226802229840198045587869374533774956032637897716030007396750463380353158928603121014195513172022055374802100634903643024097360064080917362016527 (-1882536231334216473/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2670096227892518472815194111280991881372791158334444638877175058851179191431854515154968290066452390037558033037609075130927564029195219714770478186202921907894211686643709308711798360358132261670053080365302293231516991748042221588199439087862029 (-1875064583663301927/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2331577310279594120958535107973052930167555967490056600685095927762511315894850427232775699298398497957691416664975300071874373505531972200963540458873895560284992783031902677936056826615900622419173202247088890652104520202062710479504018213298306 (-465521359898829112389/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2092485572626243481616609087234602206725330095773885891854344273001762314215135956109599258505690239603550577057961603800258046968684232761651857679282480991590110558697930470210721696735621598233847489097086572195540887316642999947243635394109570 (-916180467958509909/250000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 327 25 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 327 25 4 :=
  .split 2 false packedTree17 packedTree20

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 327 25 4 :=
  .split 1 false packedTree16 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 327 25 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267579806204873657454035582113260131683623631996191337719858597416431297405436817953678784594966446261606914908351573707847177945408248881410330258025680782368780051911272017888855640771114652801168464465289801714940479130709696909448240085794944 (-940872790978568427/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231681404440484280111457056154246169994701074228089619650854885282292192287355897031331651473449171842213190099021869539058544090109451802046690336745955594250571926395956950488808504353149024290779087906212246084557094385769872291357413246664978 (-930536168486111193/250000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3212800244353569340514440299054183933506043586484777712197031897388290015276061418817414369686632472737191299825813345488995176443037709693556400510085052254820034682795583484208730721316897244909893068480794068061620164103279026193661957478486144 (-115637434678515063/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3132154647062251292257772268399709257923666606982751440868461224885070525882721800201272582429449302302150931327798768424802169965676625257538342706985418021404736035228771552774129970901248240091654742156701026662102733800976093953248518270255378 (-932474208596859627/250000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 327 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3231648767635467177285145236844385387018433246736812269173420380873430269244392555547574996035846713229109504314686855435919445217088204249644471066318027785913198186992727166059095731784850776945817194385273965965445545145216356684692884168728848 (-465263368576408434537/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3095334548584104692674891871174475003516542152464823565430917358649899395279004703092146323390650637209313384499814906545538242038713850188760981473508439087003446306978587062503292610951902551393296724379257273006635478870649349499257789872857219 (-1869198655592714859/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2549663838732912075247827218771090351576487975854330944989114353216865389273134579965055794107692913490305175621422270997286034968458701135429060158469365605155707949367881731489722729705107159460311578612635342174780644235554583555915639433363728 (-184933769658997671/50000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 327 25 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3018743078021046136251352662144521462180555993715543777979912405416264886837119111868770583713477676029432007001021299290987923956727042274305582838464487327333651939357335998081503388029015673103706537038479086743526719542764269294861257174581522 (-940762849915997985093/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2666280326398646117558220864643655983373847905443029408819858628628494022382454200190929777292645700414488759077125989136393235311300289401209573923353111331477773952894843149953372540847299657844068020189729101758364993966768897344259176804548882 (-464774235131928099/125000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 327 25 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2886718189488289682464327187553032370320452061728615879563668760948356411162434613877210337517542296491096515047612004968966621901764210227463004443923195478702326964619722041602848263137329689720512336108600389381892877778046310430187316412580114 (-235121050697747979/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2328261093117285670171704920738214505640155214094797874462977429402713139069717062708016267014864090836465839981442453115316534367726134563729296859754099915530230489932980821056663444303684615712635514480205551005314178040556311079792094448877842 (-932847441531133893/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2156312770514230359612654223854012409568416711045535195017567221475756641862013349275859780247539005104069170382971728280916744529424992671059374224574710991250589017629404520179837311983427603905041667765165466462681017552504286496998950038307090 (-463928551794266673/125000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 327 25 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 327 25 4 :=
  .split 0 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 327 25 4 :=
  .split 2 false packedTree23 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 327 25 4 :=
  .leaf (decodeClippedLeaf 16 3009322475973955409851626710715945597719733699653783739909926674358701600818434749184677537058799655389901364072135974447591383930756085534792718718383799745327976348813062613674770476139403979528464798557474427840066332837639149279848952154194195 (-9408584636106473967/2500000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 327 25 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2811304222552056000280067121913639100091704404333912093857947787606622411670091352538823228263270087005116381970215598954745198723661224868799810434685423882311066935887737045723986215069157121217100955340277980945142302406774827298332131408642322 (-1860700020041073147/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2821806579706224123882782134559409345361777396011705008587293904191913235005542991707227884257897339880469410491922720918264456888938987279447006519263114754022675294196699200926722276130902230403838495579196737165807307584414401101513446408487188 (-188008850833982319/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527571196194761368298790504717578339377841041554365991335629704670666270032958111844896213959320668556708055140341843542395979783289801313062205598816291353064943202116982819846645720365523385923216256729862973171341674765412428844160588416237845 (-468754832228243588469/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1966887477894872340618585785505225830621491580257305673980805299661634377294565816056821790983096270659117398751747360068060557614214910374832312459733104794731285839790910986054472069215588752999110947642415326015576173073713400199669298382143762 (-459600549266335449/125000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 327 25 4 :=
  .split 0 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 327 25 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2631016818586606532465744309589181017513626887160990590017057152155211247733061041895426766236918914985046378507558335062008228822568746519803126599533154811449440205121402541355736353311823582877235685283724038331097353463817021143749197993271568 (-46282124401391133777/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2180423294873200279991902295764714321541966664882108898329726273290777469196255201974015208876486405899446020274292648888939613097145642741789980342751387429563868847178006505702713887274368475713513745546477219358484230834698356793766211013738770 (-929836707693535737/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1980559876832452624365670983508222276500966022516518614521424513636360802742571976930829314757838177579826447403646970953599700288124773309529905908892279634476863216234845103090184003589003180032768680699412740657646813496462588665376965209784600 (-935497588562937861/250000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 327 25 4 :=
  .split 2 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 327 25 4 :=
  .split 1 true packedTree29 packedTree34

private theorem packedTree35OK : packedTree35.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 327 25 4 :=
  .split 0 false packedTree22 packedTree35

private theorem packedTree36OK : packedTree36.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree35OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree36 from rfl]
  exact packedTree36OK

private theorem numeric310Positive1TailsG0S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Positive1TailsG0S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False := by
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
  apply numeric310Positive1TailsG0S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive1TailsG0S0Grouped4Support16 p K hL hU X ordered failure cut hEscape

#print axioms solution
