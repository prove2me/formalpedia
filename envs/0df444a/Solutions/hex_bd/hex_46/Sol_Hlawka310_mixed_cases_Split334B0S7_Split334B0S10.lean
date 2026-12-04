-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split334B0S7_Split334B0S10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T20:33:27.804174+00:00
-- url     : https://prove2.me/submissions/4a569f54-21d5-460b-8986-9a6d335197cb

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

































private theorem receiver310Coefficient22 (K : ℝ) (hk : (1781507017/1559300000 : ℝ)≤K) :
    (0:ℝ)≤(212163/1000000 : ℝ) ∧ (212163/1000000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (212163/1000000 : ℝ)≤(2*(1781507017/1559300000 : ℝ)-2)/(2*(1781507017/1559300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell22Anchor0 (p : ℝ) (hp : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (212163/1000000 : ℝ) (3/4 : ℝ) (8533667/10000000 : ℝ) (366437/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (212163/1000000 : ℝ)
  have h2 : (⟨(212163/1000000:ℚ), (212163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (212163/1000000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(343/160:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(20/43:ℚ), (160/343:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(63/43:ℚ), (503/343:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(107748618847/200000000000:ℚ), (5397126326571/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5387430942350,5397126326571)) (right:=powerIntervalFromScaled (3/4:ℚ) (5387430942350,5397126326571)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1143013511021/10000000000000:ℚ), (45802820513/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11143013511021/10000000000000:ℚ), (445802820513/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5859146571959/5000000000000:ℚ), (11723185911057/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11143013511021/10000000000000:ℚ) (11718293143918,11720013038174)) (right:=powerIntervalFromScaled (445802820513/400000000000:ℚ) (11721462617314,11723185911057)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(213252610593/250000000000:ℚ), (1365386563/1600000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2020286603381/5000000000000:ℚ), (4047844744929/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4040573206762,4047844744929)) (right:=powerIntervalFromScaled (3/4:ℚ) (4040573206762,4047844744929)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(428630066633/5000000000000:ℚ), (858802884619/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(146250369101/2000000000000:ℚ), (178924243/2441406250:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(1365386563/1600000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(178924243/2441406250 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell22Anchor1 (p : ℝ) (hp : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (212163/1000000 : ℝ) (1 : ℝ) (7543509/10000000 : ℝ) (800227/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (212163/1000000 : ℝ)
  have h2 : (⟨(212163/1000000:ℚ), (212163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (212163/1000000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(343/160:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(20/43:ℚ), (160/343:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(63/43:ℚ), (503/343:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2121629999999/10000000000000:ℚ), (2121630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12121629999999/10000000000000:ℚ), (12121630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13256431005113/10000000000000:ℚ), (1325989016099/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12121629999999/10000000000000:ℚ) (13256431005113,13259890160987)) (right:=powerIntervalFromScaled (12121630000001/10000000000000:ℚ) (13256431005116,13259890160990)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7541540599951/10000000000000:ℚ), (754350850251/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2121629999999/10000000000000:ℚ), (2121630000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(800017939153/5000000000000:ℚ), (1600453394419/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(754350850251/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(1600453394419/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell22Anchor2 (p : ℝ) (hp : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (212163/1000000 : ℝ) (4/3 : ℝ) (6152443/10000000 : ℝ) (1615267/5000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (212163/1000000 : ℝ)
  have h2 : (⟨(212163/1000000:ℚ), (212163/1000000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (212163/1000000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(343/160:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(20/43:ℚ), (160/343:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(63/43:ℚ), (503/343:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18528378612837/10000000000000:ℚ), (18561722845279/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18528378612837,18561722845279)) (right:=powerIntervalFromScaled (4/3:ℚ) (18528378612837,18561722845279)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(786207278327/2000000000000:ℚ), (3938110804023/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2786207278327/2000000000000:ℚ), (13938110804023/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8126854169807/5000000000000:ℚ), (203414101647/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2786207278327/2000000000000:ℚ) (16253708339614,16261017133301)) (right:=powerIntervalFromScaled (13938110804023/10000000000000:ℚ) (16265802696594,16273128131760)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(768137502439/1250000000000:ℚ), (6152442132623/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24704504817117/10000000000000:ℚ), (3093620474213/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24704504817117,24748963793704)) (right:=powerIntervalFromScaled (4/3:ℚ) (24704504817117,24748963793704)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(5241381855513/10000000000000:ℚ), (1312703601341/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(1610440787129/5000000000000:ℚ), (646106635563/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6152442132623/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(646106635563/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def supportWords_packet1 : Array ℕ := #[255532158083707044537009075855509586967225417313406834311479108429466400735001855356810342485287162868767587297680866363580120282264401721727373125046863533407136511159390379901195096475372715864918527353964860039201302097824153163130835465917175465094656555857867161933974433716696313343722782233590190726930962707948282665641994759433292972449446943239526044438524357587233376426589614712086657830396321232940844,
  318955640093963393967516145541926015448255269242432944486361154139614659877068844664057578202205409231913213313325908052644192565394961347585614506547908564617416977659652845376047980508188499425282103966137129293281474115525645228975773151677621102623956679896493773673919847737582158642794478824115393236921463531111085579579878207286221781742296092176236972003349635283332979461107836748002633801992463382553123,
  328874990507971815050765723050002607982748607244046866623378073873363842820973206421329171757602970995100591117988952368730405484256472774878113372938718833906377720541738722953108993102492458988584103707544153131817629133936678256964537021938969734711478188720998645784597424166239699061257756310914120014548153797344376085123441046697014488571982635827984317728630020254696355211192970647662651788000765006815949,
  235183500622941532781671541084881371524456657414724124691174234865406076520587457668804617999648710770079862881036009976982687020651312815839881089314604672087421482125513281095894622794108550191806368464847260168659606364211642592854056280094860208470802623893336606895469364043185616606377027482567568632247912594898881659073520299405541420519666566170914920104075697825569440760903091821084089441307431266747376,
  204177443013516380396488646387003685613031393927656665665509269820713681988134649607771924450588564085342070989561184878065644049951942212026827678878115374607868616210692272704519540178426413726306998210042744994290952311354526768538756496328850079308365066214993638948649867924863912062698143810997176273580431703201356847582032562475510091247834530952976991136897686844785316380031529441098654198981058962585495,
  318333093194022678690630698054971293281738432866454488778059265030373778914975124404797051798958184373155547628985578511488169598094388968530926151682924587558826442772555029408166882386960178198406660927393538216200130912667970758481049121460585638102760061589065220294829865863148194474584274105425548715044160126309492365015228855353387087340735346570848849653511470896452735325447296021214332812496574881686609,
  743699661333207018957828720126541138976032852576118336235884490481102402969110607046671089180987017943656969195129026436923956814534285480722902835344778602604845337306857413132354594133689577182654094645999308158932735014356946297258079811608519020396473454854810035774117315199623750130262447098791073185101892447831609354711856804400979422377883940278846166185479401970407857730777866648705656226368102581094026,
  526836625631545406305604781995903175945435615410065798420444455510986946856692275913362801075183520494418377585369268858972886900423400460229888654310138656591103403761766372031279761353465608490830539558857338000848043076049868811060521634236252512172621998961225402861750590636110743539248261035495594134051536452607655743611922752679187765676645457753216198498795625174600320007174873157365784687116260546108430,
  505490123467898627853888977051693890168621222921096977852802645583435038059126803972815356197004311617483930310480611151928673718827388352731523741201657632107121517152516703041183019894486453197495884330796570333771126037360945336317544066295072940017787995195742989666460818492473967322836170114163101745722606512484754052010948336176508504364832202406470990967883714922617691303566099759213711692416996199679408,
  78798187991593431103451661549830940171132316120808250734811409610366804157322423508150390109911066030478736235638274036519279043476262744244010531983087790856885240347672682577786792213016444286943148794218028379858090438544422825571821074649168667814256294491461372869316851743605126145672737910179151896254435554184693051042188451259775972189658982149452296729483361618222330945958079989403998326210034529583686,
  119667195318326261595829011963512452178910786848918833812320105208394880054103692349379687261190700547636775388282991471896784897622609863682285732856556342448550113306563313224071934297342665425668903553095694682378083645277552714309476845831762541003105839365831969424056485113244716540651987204370473724998502263915926660958823319389190886351564410566476658312047712343547783199828924279393037264332726511333382,
  479776232456154770649256655914619196234862400037387723930920555263467931909070483113496817718272432042746927183005257348165286895188379577290265100751968659274275660694034389497574881789527208572576516131010633296966543789131161478662098258331322310689316537987933555085631071529507681602035883387477697261725885798495426907501835721081005194406839523539986023091556471875439586159662448435352405443080598321873967,
  455883209418818692255038431685043584628175102498817834918590783053178686110843136453329643800902689397244446644285276323442637636819887800443186021341327527670101107751372222062675659993459829010883728488211530235236828852392285757280197832279778654854235633307748864031243857276325112912683903453946633571455671245843698395708888933154857213612596423481999574727398678033547497733739087741342371614253557845307924,
  654734649936628057173663167911401419456006481478053720665750582049333660259743553161629513668782515634879027044705760832255673198516105793303311103473273033550924101618275601655682974111065471352347817621919736425277803305004718800447462657296542437682669189448866764456505815621849261574436929359231709569622402513786317216973518483238574906829326472554611133086160713225065521634977214824029528345909381722982116,
  584141614192744600650564754869389848299897622041061545740379160563559214241599042171224880406203481137349908343961941100636153402899155493762992882511974493116623074688852698150386390247248484460116464374191907906348969151749528428438540324930217418017850923097319800536452634614180575690432595286388609684256541235757914648309074309890925178785963468555927420287831948275990999354399594675523565812719984402137391,
  687864524423397789663116321188999925460085165810062350430958067684452947433052636168670800343118935587373207445367740753769391456585137389726827454135869967420543304207617964909966323653006989080388871561396751744211472719655608708360129249936456154128324758366403494895941546504042363446602985040304932641771312945947145300657280683420247990311709601556923655612313662293318828605164135821360884823366290488674333,
  761862375297385838841433674363463808390083102305527014360747549062506601018024370131673030883190458137674867919621754387996716570941174409201115143084504974456235523568659488175421447572081218037715482012904104719004671041778458343061515812769923329429131288548445821267410195190178314483397584061310459850893064481713651868662002509919440855385364885542157036883782807488085024654163511633392136502757838585293485,
  447438883594200005323402740353228013353074966873329992445818375623916871770871513320480137087255158614997275331369274249081611339824691283900485356831079864172572445602545477329265002928120225302605939306109084224809871105654074972110624130377410201431559517682461930835209590688445022759322945382696455872999298441254808548863957589668546416133078070889912560763088088145851297647065633333659483186897574910785554,
  7944715671375017466837298664293448565646545814139529415801043722088187041268630246193084482841255277455328357416052363948518583243357130780894188944949146119524813725911093070541771792080832435803760564964991660864195203233385387602186041261903446504328216141282709858414563327564087718520326411556854902565286889769292093312168795673759306618975938126614501246259351242875411707708716081]

private def model_packet1 : ClippedChartReplay 128 303 28 7 where
  core := ⟨⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(921039987/250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(921039987/250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124608314743/125000000000:ℚ),(2246251281/78125000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987533852797/2000000000000:ℚ),(35904814659/1250000000000:ℚ),(35631781363/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(2282727117/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1987533852797/2000000000000:ℚ),(66935935951/1250000000000:ℚ),(4600660071/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10080742456029/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9734249764919/10000000000000:ℚ),(306295455513/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40545220431/2500000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43355084493/625000000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4745540880251/5000000000000:ℚ),(54946345993/250000000000:ℚ),(40197235597/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4745540880251/5000000000000:ℚ),(7595053269/62500000000:ℚ),(285858564767/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43355084493/625000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2667600787889/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43355084493/625000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226879173501/10000000000000:ℚ),(529990375611/1250000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7157803381533/10000000000000:ℚ),(797259323603/1250000000000:ℚ),(323562475611/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8226879173501/10000000000000:ℚ),(529990375611/1250000000000:ℚ),(171620074319/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1686741336009/2000000000000:ℚ),(504136937293/1250000000000:ℚ),(220148722339/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7157803381533/10000000000000:ℚ),(504136937293/1250000000000:ℚ),(1496052020851/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(616700544597/2500000000000:ℚ),(171620074319/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7157803381533/10000000000000:ℚ),(504136937293/1250000000000:ℚ),(1496052020851/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8226879173501/10000000000000:ℚ),(529990375611/1250000000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8757023369889/10000000000000:ℚ),(198727163257/625000000000:ℚ),(9425977711/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(286663631229/400000000000:ℚ),(165631606177/312500000000:ℚ),(8049426771/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7991100161181/10000000000000:ℚ),(2107585860841/5000000000000:ℚ),(285858564767/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2066053624047/2500000000000:ℚ),(504136937293/1250000000000:ℚ),(97410226549/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(14484744981/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(14484744981/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14484744981/10000000000000:ℚ),(14484744981/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(8001177769/625000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(126495148279/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(126495148279/312500000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩],![⟨(1131454127677/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8001177769/625000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(1131454127677/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131454127677/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-366437/5000000:ℚ),(1:ℚ),(-8533667/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-800227/5000000:ℚ),(1:ℚ),(-7543509/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1615267/5000000:ℚ),(1:ℚ),(-6152443/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3346982522071606777139217851636522309132002828570221647338602549946711826909865119576820402309893851517282461087952380676511786154319425084677201422863545337211332964428078953101032324657956251783365739213592526639199233895193381665772255137362050 (-15027538018401603408485763/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345748288228239604260948036818851159380101042537589319519065791320401505129175258586705042424454815394818464899847295844013108367448322912987694615320025742375836476528686217024992090595378748188978610027312704053469120618566831643185632954482816 (-15021996085891834210099173/3898250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3346890341981459224031793491558840651568259766593570125022319289966361195103270273167268333478856038165317857914504887042839100967243402019607905101822153208819995496551600101052041963941589606007527447859110764011064126390671633725578103640907906 (-7513562129312982922927737/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346316658317849049594954320127174102679141217269858499130779920946442085410435995312055160446544610816659145259541799798990516742016001667096740342871016565190700130890750230076953599030184410966274296992769679000346633273226515291506213367967873 (-1878068538258398172727539/487281250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3329237633319145106120677009697807583174928718428658168813049202832617043117173572957896831958028095826999486121508022526486326876456804393429021044771794126858696713708740267604661106177961697085295182001235200522979900687351728970980728817111170 (-2989573109531604764202939/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344452349204437074293895535504174981938677193052135673777210909578201970675765560150318961343506692987962266029472882662148281884501842411534102538752277297924411684751510659220096794462198777339115295932469053095938374777722255509813826182348930 (-15016177844440226036672097/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346809153696352502912892765593549315508671109199186841936106228376130681518395683145647802482695640801016106061601449377759105951447516999832637980707336125489886203677323706887304858242780608228147918922543225059347115390722795622363512756134018 (-15026759485163777245314531/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333021288711970531264310424390391820752940464258945573986244320653372510120404578386456044128533320093492479894835668775831468670085635333875520775200942862844689501000467096612850092698999737619401619419739572997517697960741033457296699044466818 (-233825841932771348632827/60910156250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340631733215985101118112681294605263322864879810351096430250582616288578462271838188022516425802753200028115428841867592389276226616230698174236567969142413732846021412179522798774399227464011527521976272272677177127773487824830958838203740123266 (-3749755935680636253974781/974562500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3338536544102835090230486838531770816447403342004271275079026448724306993747737883063679101555186715106829284015395311749755168552782583956687135926711632461496542259424395829717971304392968957068167381921312067061491406620046476460472689855045762 (-3747404161646120654246421/974562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336627434267452988697000304040007763391128614982534544652936761445272466745531533779988901989196400314627467528951694943350792189748559793811555707449910880598333857439886930322562862040566466632341085456011448248683936156737399351829129687425154 (-2996208966742708726582089/779650000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3343752650486818345941539811543247872999892907239696144590895724699294544108945442794859819340386653245358728653150748519449916975811572503095061866884612199902307589102655120129440226337597274846912474025258101450014066841415208403377045279039618 (-1876629549764986267747227/487281250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3317185119090920501383062330853905198464030378221765139460589189969425064169308192892791341820144377367415616203341109481938831986162269956320738931662341652285817692970427018252556918907502640432381408366436533245302660606469547726286722672283778 (-3723437868816264653854983/974562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3343892418320595178914780229445085859191314957571660888358785777834802197303938168506863342652853920195114529601327455619880238726610606332674046180297039948302519278679519516641729256142510085635362296191025467443297168371830440709360494361198722 (-3002732742398780436894183/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260574405869848980268291639005921678720262312932718127968130427938326311339678962169185186401319384953079341834001100726688533764670187847899074890150725555181940151836948119374710754356326571548543604247117636043403120178959940342431562229760130 (-7319788228758685106430819/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286521629594969170486674882608556642607941713326178583085291255147024454922153805021490279732375014051076822434575227802379577436765689242676789889377526060211671691759847631197192121899022068608506862510685537238262736696118970458125653744140418 (-2951215175646842694030627/779650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339474077350870431244242987863966145782551256451604950379178855063974783148035391768479771423957476465570861903100077347463465735793789404594910810762095367466680403978665501910993920305904298026661576681128924028220116487651885990016754325082242 (-2998765195188404104825827/779650000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317676129794335268091716408730531638275214331997057212967003854263692605367289938831044252457946885724359899679904789105021554736075726506311366745748962049521270280887192822662038705974965527930147175806585134404504523255044073291526529375289474 (-7447978060878755433991653/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281284373102707402568340746237790330231599777454061495235389135663855624456624428625598044601262991586958159175076663195162359036451945564554175575762749411535406425115493116785036157637017155718295260184065392245944718026610018152352277931835521 (-14868188215592832477663297/3898250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3344972402236338676635732728421395410587125410458771588960473578287560930097737638669039956772415320536936626014890640962710103796520419833685652653692084062968383189909207203490876446816121330906750727523111248249974088509958645415833716337709185 (-3003702517890597175882767/779650000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3338784745311940373689380390132053943505850896325347298322412354301152804954123524277002168900430886193987320725410617929859166640489351057553746529107496607268141601639172914729308822311202518802335488196844993087677125030375623642988270344515714 (-2998146255745968437127873/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295689602454620179027002567537497389571333465402003762021396740159271586920609791893887501400741354212640438035850203688261293849331752368109682157293424698224746056992795589987213074781821111413789504871413724453047112802152945766000946588553346 (-14797238806819765894658679/3898250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339736838794616042487988511243392503223652100102400897428665471064672007731080578797838633815296493098646346183760940578968301025145547846079443844523551620645259734766014610308793983675804821690195010449345339861497993930758798277995585381019777 (-7497502854709589753280477/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3208725696831109182905838100082172360276136855118272191112942616625520830986031501694487026968937872949846980937299984056723036014082421066555675744896183955736599132900908941834172363573578504305784053987929053181834847635254291452287313620246807 (-15003208165483014235039227/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3184733972526156215867927619313073872416458005382390198192218286528189827983565427213430146271861786486453214502960575023747690460070709996562840392863768683790508284224747116025365968287287687207811802495290117440344380498076398107917543245881626 (-29997994338378929596491039/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346446658552358189618213296175290615575392180804087077183305540372785463515289574098307476248618717052993413332007197285339945528200280422434949242784104968733244069463252816114037818640238508756122364315909289034399926157166919330240688298926352 (-7512566148493811894931957/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2988612873398136764837068334426723162143288200441433695284224586887587633555018203362631661206642540771635287966614105494802865886194676251009248204521575599941800897523213771268094854095350246486789207086700666967597330651174763241479154663432464 (-7510858967835092776327911/1949125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2604750572045962910794962933811532254795321430750396966585132103423584318944002325909866292256622872606810549242626440322378553405846050685530081126745503230483124056131383610249331422723508581278846361215893676816406967018946521785553458893168912 (-29954178104295826048367649/7796500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314885748082694796291630407351839200455177570686307729936390885045940571121975679654260545157432240053832828281225380968280737494088905708612001616416106211918614115937866625119314877091992873627463186577591755276983827100217861794956291898437762 (-1860428417767400052447801/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3155370433281440571334473387422747758988659010149254235260724508526359139022208419881268752064993726956876759634365989638024739424401561529749366989195261653817410586835506795774484396845877921409723455472367230131743024915228252964092958019952909 (-14902609254166128677906403/3898250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3016788333961888293856275694266230349983631529815223308265094421904344534360335116869373642661932399832554295416190165566656355346046875831141772332205818713152044104856074263925953982505338029540604463990621336914813061934327362280675207825129602 (-15025817277001789389620829/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2950836826491470036642809622302234499629873570703535811030689545332820741736755443149002968214358440428145107225396203925228055904945420232892354041431531195320895052536914192537699331371340588370534002321691948787650477430095023381211181706072194 (-29820791632305545778592839/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2972303404987008874465393133545829106238936466067270776807178564289635402912607842555533747515714356898537789465186006565378756020124515248683210022437933255937216389071214990326930298865711931604222947337066118237078129806382205787050705765015834 (-14908935644988230974688781/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2662054706674191081389116470061725626649056810442370853568877312360853926366060503235718035285517008038231236295907156977995845310780068528944660724881843866492220283554736562166343724070663804420837663566747078420130032872689338310890107647566096 (-15025171510643093479642551/3898250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3283192024309932587128233273842624781566688337117135179493967827427723091979221862713312933125566750348805243598912572733094806622353265654719375581456622017596509560260448367815456060053251939269127157688169214914374464903248428221058996889198861 (-1474112661324083237805189/389825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2304900459912701398398400557550582207337019048416806163015937269215299753791613110036010689753096931574468627399520779824505903907503270502189909159044410571446563093118051126369045764518790871166830127890464638968671331329167171066812400828948755 (-29910919575324858638136669/7796500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2736259002023347201503835079006634476384193159818275557132259693913433950306905370776102173758395433928213714536188402291114448910212936128853384907831648974137282129839403622615017648479964896651183841983380978065119261601955417669745649015070989 (-14980338443681736252925683/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2105295401384296270836169425056723736095645987787917838450012550113824141513140253107276358530968708030522366848296463155549226270430697232471981180472074391945166125555033785210693282015439217306597852965926390339475816646914921644081371876696339 (-30023036234290728256714443/7796500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2433917084152835750539975119097170801055960838479100396062974929098657162964140467810793804329838593293508338800779212691397847711533562168774356715825043607956408309755548752001538191703646286064249413782606276151940134090070136420556790041420052 (-1862521381495224683045163/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2288393842277969942165926000201778283267222206789029743597669260436540342310880758344150731577321431664220161609857531191168333342112721918428443741383150359745978031003930790281207393257311960799337098052683717076518747330944464509591584521330964 (-3701580699979308752345679/974562500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2066210730598245125719837616646797292104158495418648565747896240450258222022951881321539894532616885208715164584801239869743205656841695830369032140141989983684709567540925358801001325111856276912318381345141457163809282537814335834979567760375937 (-30039150776360872193177901/7796500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3005796398685531180412776017041813838739644582710878957556878194265358160698162552281954579331403548924629839656142482324007008125601225214377264754563150714053939675933504007594422400251436347548030559922483749508518174679483854427217408956309780 (-463657483745795961314553/121820312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2354070346246894569996927746853821127884894597567196751027158812083128220012973023306546297214756237057022594851246283507380123476827933694033124156024306382757348480839225136802725466042928853050030428239575253908861827763885688678432685752590612 (-3754739349446680394348739/974562500000000000000000:ℚ) true))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (503/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤303) (j : Fin n) :
    Fin 303 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough303 : ∀ j : Fin 47,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet1 offset
    rwa [atIndex] at valid
  by_cases h303 : j.val<303
  · let offset : Fin 47 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough303 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3346982522071606777139217851636522309132002828570221647338602549946711826909865119576820402309893851517282461087952380676511786154319425084677201422863545337211332964428078953101032324657956251783365739213592526639199233895193381665772255137362050 (-15027538018401603408485763/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345748288228239604260948036818851159380101042537589319519065791320401505129175258586705042424454815394818464899847295844013108367448322912987694615320025742375836476528686217024992090595378748188978610027312704053469120618566831643185632954482816 (-15021996085891834210099173/3898250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3346890341981459224031793491558840651568259766593570125022319289966361195103270273167268333478856038165317857914504887042839100967243402019607905101822153208819995496551600101052041963941589606007527447859110764011064126390671633725578103640907906 (-7513562129312982922927737/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346316658317849049594954320127174102679141217269858499130779920946442085410435995312055160446544610816659145259541799798990516742016001667096740342871016565190700130890750230076953599030184410966274296992769679000346633273226515291506213367967873 (-1878068538258398172727539/487281250000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3329237633319145106120677009697807583174928718428658168813049202832617043117173572957896831958028095826999486121508022526486326876456804393429021044771794126858696713708740267604661106177961697085295182001235200522979900687351728970980728817111170 (-2989573109531604764202939/779650000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3344452349204437074293895535504174981938677193052135673777210909578201970675765560150318961343506692987962266029472882662148281884501842411534102538752277297924411684751510659220096794462198777339115295932469053095938374777722255509813826182348930 (-15016177844440226036672097/3898250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3346809153696352502912892765593549315508671109199186841936106228376130681518395683145647802482695640801016106061601449377759105951447516999832637980707336125489886203677323706887304858242780608228147918922543225059347115390722795622363512756134018 (-15026759485163777245314531/3898250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3333021288711970531264310424390391820752940464258945573986244320653372510120404578386456044128533320093492479894835668775831468670085635333875520775200942862844689501000467096612850092698999737619401619419739572997517697960741033457296699044466818 (-233825841932771348632827/60910156250000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3340631733215985101118112681294605263322864879810351096430250582616288578462271838188022516425802753200028115428841867592389276226616230698174236567969142413732846021412179522798774399227464011527521976272272677177127773487824830958838203740123266 (-3749755935680636253974781/974562500000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 false packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3338536544102835090230486838531770816447403342004271275079026448724306993747737883063679101555186715106829284015395311749755168552782583956687135926711632461496542259424395829717971304392968957068167381921312067061491406620046476460472689855045762 (-3747404161646120654246421/974562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336627434267452988697000304040007763391128614982534544652936761445272466745531533779988901989196400314627467528951694943350792189748559793811555707449910880598333857439886930322562862040566466632341085456011448248683936156737399351829129687425154 (-2996208966742708726582089/779650000000000000000000:ℚ) true))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 false packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3343752650486818345941539811543247872999892907239696144590895724699294544108945442794859819340386653245358728653150748519449916975811572503095061866884612199902307589102655120129440226337597274846912474025258101450014066841415208403377045279039618 (-1876629549764986267747227/487281250000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 false packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3317185119090920501383062330853905198464030378221765139460589189969425064169308192892791341820144377367415616203341109481938831986162269956320738931662341652285817692970427018252556918907502640432381408366436533245302660606469547726286722672283778 (-3723437868816264653854983/974562500000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3343892418320595178914780229445085859191314957571660888358785777834802197303938168506863342652853920195114529601327455619880238726610606332674046180297039948302519278679519516641729256142510085635362296191025467443297168371830440709360494361198722 (-3002732742398780436894183/779650000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3260574405869848980268291639005921678720262312932718127968130427938326311339678962169185186401319384953079341834001100726688533764670187847899074890150725555181940151836948119374710754356326571548543604247117636043403120178959940342431562229760130 (-7319788228758685106430819/1949125000000000000000000:ℚ) true)

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 true packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3286521629594969170486674882608556642607941713326178583085291255147024454922153805021490279732375014051076822434575227802379577436765689242676789889377526060211671691759847631197192121899022068608506862510685537238262736696118970458125653744140418 (-2951215175646842694030627/779650000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3339474077350870431244242987863966145782551256451604950379178855063974783148035391768479771423957476465570861903100077347463465735793789404594910810762095367466680403978665501910993920305904298026661576681128924028220116487651885990016754325082242 (-2998765195188404104825827/779650000000000000000000:ℚ) true)

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 false packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3317676129794335268091716408730531638275214331997057212967003854263692605367289938831044252457946885724359899679904789105021554736075726506311366745748962049521270280887192822662038705974965527930147175806585134404504523255044073291526529375289474 (-7447978060878755433991653/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281284373102707402568340746237790330231599777454061495235389135663855624456624428625598044601262991586958159175076663195162359036451945564554175575762749411535406425115493116785036157637017155718295260184065392245944718026610018152352277931835521 (-14868188215592832477663297/3898250000000000000000000:ℚ) true))

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 false packedTree24_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 3344972402236338676635732728421395410587125410458771588960473578287560930097737638669039956772415320536936626014890640962710103796520419833685652653692084062968383189909207203490876446816121330906750727523111248249974088509958645415833716337709185 (-3003702517890597175882767/779650000000000000000000:ℚ) true)

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 true packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3338784745311940373689380390132053943505850896325347298322412354301152804954123524277002168900430886193987320725410617929859166640489351057553746529107496607268141601639172914729308822311202518802335488196844993087677125030375623642988270344515714 (-2998146255745968437127873/779650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295689602454620179027002567537497389571333465402003762021396740159271586920609791893887501400741354212640438035850203688261293849331752368109682157293424698224746056992795589987213074781821111413789504871413724453047112802152945766000946588553346 (-14797238806819765894658679/3898250000000000000000000:ℚ) true))

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339736838794616042487988511243392503223652100102400897428665471064672007731080578797838633815296493098646346183760940578968301025145547846079443844523551620645259734766014610308793983675804821690195010449345339861497993930758798277995585381019777 (-7497502854709589753280477/1949125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3208725696831109182905838100082172360276136855118272191112942616625520830986031501694487026968937872949846980937299984056723036014082421066555675744896183955736599132900908941834172363573578504305784053987929053181834847635254291452287313620246807 (-15003208165483014235039227/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3184733972526156215867927619313073872416458005382390198192218286528189827983565427213430146271861786486453214502960575023747690460070709996562840392863768683790508284224747116025365968287287687207811802495290117440344380498076398107917543245881626 (-29997994338378929596491039/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346446658552358189618213296175290615575392180804087077183305540372785463515289574098307476248618717052993413332007197285339945528200280422434949242784104968733244069463252816114037818640238508756122364315909289034399926157166919330240688298926352 (-7512566148493811894931957/1949125000000000000000000:ℚ) true))

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree31_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 2988612873398136764837068334426723162143288200441433695284224586887587633555018203362631661206642540771635287966614105494802865886194676251009248204521575599941800897523213771268094854095350246486789207086700666967597330651174763241479154663432464 (-7510858967835092776327911/1949125000000000000000000:ℚ) true)

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 true packedTree30_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 303 28 7 :=
  .leaf (decodeClippedLeaf 16 2604750572045962910794962933811532254795321430750396966585132103423584318944002325909866292256622872606810549242626440322378553405846050685530081126745503230483124056131383610249331422723508581278846361215893676816406967018946521785553458893168912 (-29954178104295826048367649/7796500000000000000000000:ℚ) true)

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true packedTree32_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 false packedTree29_packet1 packedTree34_packet1

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet1,packedTree34OK_packet1⟩

private def packedTree36_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3314885748082694796291630407351839200455177570686307729936390885045940571121975679654260545157432240053832828281225380968280737494088905708612001616416106211918614115937866625119314877091992873627463186577591755276983827100217861794956291898437762 (-1860428417767400052447801/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3155370433281440571334473387422747758988659010149254235260724508526359139022208419881268752064993726956876759634365989638024739424401561529749366989195261653817410586835506795774484396845877921409723455472367230131743024915228252964092958019952909 (-14902609254166128677906403/3898250000000000000000000:ℚ) true))

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3016788333961888293856275694266230349983631529815223308265094421904344534360335116869373642661932399832554295416190165566656355346046875831141772332205818713152044104856074263925953982505338029540604463990621336914813061934327362280675207825129602 (-15025817277001789389620829/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2950836826491470036642809622302234499629873570703535811030689545332820741736755443149002968214358440428145107225396203925228055904945420232892354041431531195320895052536914192537699331371340588370534002321691948787650477430095023381211181706072194 (-29820791632305545778592839/7796500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2972303404987008874465393133545829106238936466067270776807178564289635402912607842555533747515714356898537789465186006565378756020124515248683210022437933255937216389071214990326930298865711931604222947337066118237078129806382205787050705765015834 (-14908935644988230974688781/3898250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2662054706674191081389116470061725626649056810442370853568877312360853926366060503235718035285517008038231236295907156977995845310780068528944660724881843866492220283554736562166343724070663804420837663566747078420130032872689338310890107647566096 (-15025171510643093479642551/3898250000000000000000000:ℚ) true))

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree38_packet1 : ClippedChartTree 303 28 7 :=
  .split 0 false packedTree36_packet1 packedTree37_packet1

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet1,packedTree37OK_packet1⟩

private def packedTree39_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3283192024309932587128233273842624781566688337117135179493967827427723091979221862713312933125566750348805243598912572733094806622353265654719375581456622017596509560260448367815456060053251939269127157688169214914374464903248428221058996889198861 (-1474112661324083237805189/389825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2304900459912701398398400557550582207337019048416806163015937269215299753791613110036010689753096931574468627399520779824505903907503270502189909159044410571446563093118051126369045764518790871166830127890464638968671331329167171066812400828948755 (-29910919575324858638136669/7796500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2736259002023347201503835079006634476384193159818275557132259693913433950306905370776102173758395433928213714536188402291114448910212936128853384907831648974137282129839403622615017648479964896651183841983380978065119261601955417669745649015070989 (-14980338443681736252925683/3898250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2105295401384296270836169425056723736095645987787917838450012550113824141513140253107276358530968708030522366848296463155549226270430697232471981180472074391945166125555033785210693282015439217306597852965926390339475816646914921644081371876696339 (-30023036234290728256714443/7796500000000000000000000:ℚ) true)))

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true packedTree38_packet1 packedTree39_packet1

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK_packet1,packedTree39OK_packet1⟩

private def packedTree41_packet1 : ClippedChartTree 303 28 7 :=
  .split 2 false packedTree35_packet1 packedTree40_packet1

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet1,packedTree40OK_packet1⟩

private def packedTree42_packet1 : ClippedChartTree 303 28 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2433917084152835750539975119097170801055960838479100396062974929098657162964140467810793804329838593293508338800779212691397847711533562168774356715825043607956408309755548752001538191703646286064249413782606276151940134090070136420556790041420052 (-1862521381495224683045163/487281250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2288393842277969942165926000201778283267222206789029743597669260436540342310880758344150731577321431664220161609857531191168333342112721918428443741383150359745978031003930790281207393257311960799337098052683717076518747330944464509591584521330964 (-3701580699979308752345679/974562500000000000000000:ℚ) true))

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 303 28 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2066210730598245125719837616646797292104158495418648565747896240450258222022951881321539894532616885208715164584801239869743205656841695830369032140141989983684709567540925358801001325111856276912318381345141457163809282537814335834979567760375937 (-30039150776360872193177901/7796500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3005796398685531180412776017041813838739644582710878957556878194265358160698162552281954579331403548924629839656142482324007008125601225214377264754563150714053939675933504007594422400251436347548030559922483749508518174679483854427217408956309780 (-463657483745795961314553/121820312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2354070346246894569996927746853821127884894597567196751027158812083128220012973023306546297214756237057022594851246283507380123476827933694033124156024306382757348480839225136802725466042928853050030428239575253908861827763885688678432685752590612 (-3754739349446680394348739/974562500000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 303 28 7 :=
  .split 2 false packedTree42_packet1 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet1,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 303 28 7 :=
  .split 0 true packedTree41_packet1 packedTree44

private theorem packedTree45OK : packedTree45.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK_packet1,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 303 28 7 :=
  .split 1 false packedTree28_packet1 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree45OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree46 from rfl]
  exact packedTree46OK

private theorem numeric310Clipped334B0S7Grouped4Support16 (p : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(503/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (503/160:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1



private def receiverPerm_packet1 : Equiv.Perm (Fin 3) where
  toFun := ![0,1,2]
  invFun := ![0,1,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped334B0S7Grouped4Support16 (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ))
    (hk : (1781507017/1559300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model_packet1.core.parameters p (pairOrbitRow P) model_packet1.core.orders model_packet1.core.signs)
    (hMinority : (-1:ℝ)*P 0 2<0)
    (hReceiver : 0≤(-1:ℝ)*P 1 2)
    (hOrder : (-1:ℝ)*P 1 2≤(-1:ℝ)*P 2 2)
    (hActive : 0<(-1:ℝ)*P 1 2+(-1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(503/160:ℚ), (63/20:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model_packet1.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model_packet1.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((18467844417/7796500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient22 (1781507017/1559300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (212163/1000000 : ℝ) t a b) :
      (receiver310Rule a b 1 2 0).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 1 2 0).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm_packet1 2 (by norm_num : |(-1:ℝ)|=1)
      (show (-1:ℝ)*P 0 2= -(-((-1:ℝ)*P 0 2)) by ring)
      (show (-1:ℝ)*P 1 2=(-1:ℝ)*P 1 2 from rfl)
      (show (-1:ℝ)*P 2 2=(-1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped334B0S7Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-366437/5000000:ℚ),(1:ℚ),(-8533667/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-366437/5000000:ℚ),(1:ℚ),(-8533667/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8533667/10000000:ℚ) (366437/5000000:ℚ) 1 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell22Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-800227/5000000:ℚ),(1:ℚ),(-7543509/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-800227/5000000:ℚ),(1:ℚ),(-7543509/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (7543509/10000000:ℚ) (800227/5000000:ℚ) 1 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell22Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1615267/5000000:ℚ),(1:ℚ),(-6152443/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1615267/5000000:ℚ),(1:ℚ),(-6152443/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6152443/10000000:ℚ) (1615267/5000000:ℚ) 1 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell22Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (-1:ℚ)*coordForm 2 2 k)-(fun k => (-1:ℚ)*coordForm 1 2 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (-1:ℝ)) P 1 2 2 hOrder (-1) (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet1 : ChartParameters := ⟨(1781507017/1559300000:ℚ),(18467844417/7796500000:ℚ),(877/1250:ℚ),(2466802178389/10000000000000:ℚ),(171620074319/1000000000000:ℚ)⟩

private theorem physical310Clipped334B0S7Grouped4Support16Ordered (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ))
    (hk : (1781507017/1559300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ_packet1.k:ℝ) (θ_packet1.A:ℝ) (θ_packet1.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,false]])
    (hMinority : (-1:ℝ)*P 0 2<0)
    (hReceiver : 0≤(-1:ℝ)*P 1 2)
    (hOrder : (-1:ℝ)*P 1 2≤(-1:ℝ)*P 2 2)
    (hActive : 0<(-1:ℝ)*P 1 2+(-1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ_packet1.k:ℝ) := by
    change (1:ℝ)<(((1781507017/1559300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ_packet1.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ_packet1.A:ℝ)<3 := by
    change ((((18467844417/7796500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ_packet1.firstTail:ℝ)=(12466802178389/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)=(12466802178389/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ_packet1.firstTail:ℝ)+(θ_packet1.secondTail:ℝ)=(14183002921579/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2466802178389/10000000000000:ℚ):ℚ):ℝ)+(((171620074319/1000000000000:ℚ):ℚ):ℝ)=(14183002921579/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (503/160 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12466802178389/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(503/160:ℚ)) ⟨12466802178389, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14183002921579/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(503/160:ℚ)) ⟨14183002921579, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped334B0S7Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false









private theorem receiver310Coefficient25 (K : ℝ) (hk : (81904297/71300000 : ℝ)≤K) :
    (0:ℝ)≤(109521/500000 : ℝ) ∧ (109521/500000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (109521/500000 : ℝ)≤(2*(81904297/71300000 : ℝ)-2)/(2*(81904297/71300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell25Anchor0 (p : ℝ) (hp : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (109521/500000 : ℝ) (3/4 : ℝ) (8503117/10000000 : ℝ) (46867/625000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (109521/500000 : ℝ)
  have h2 : (⟨(109521/500000:ℚ), (109521/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (109521/500000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(173/80:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/347:ℚ), (80/173:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(507/347:ℚ), (253/173:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(2679224582593/5000000000000:ℚ), (5368092392921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5358449165186,5368092392921)) (right:=powerIntervalFromScaled (3/4:ℚ) (5358449165186,5368092392921)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(29343135551/250000000000:ℚ), (1175837693931/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(279343135551/250000000000:ℚ), (11175837693931/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(1176039352699/1000000000000:ℚ), (2941346209347/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (279343135551/250000000000:ℚ) (11760393526990,11762132981361)) (right:=powerIntervalFromScaled (11175837693931/10000000000000:ℚ) (11763641938871,11765384837388)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(1699901896659/2000000000000:ℚ), (8503116819221/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4018836873889/10000000000000:ℚ), (4026069294691/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4018836873889,4026069294691)) (right:=powerIntervalFromScaled (3/4:ℚ) (4018836873889,4026069294691)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(88029406653/1000000000000:ℚ), (55117391903/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(46762923541/625000000000:ℚ), (187467848849/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8503116819221/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(187467848849/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell25Anchor1 (p : ℝ) (hp : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (109521/500000 : ℝ) (1 : ℝ) (1497437/2000000 : ℝ) (205001/1250000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (109521/500000 : ℝ)
  have h2 : (⟨(109521/500000:ℚ), (109521/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (109521/500000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(173/80:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(160/347:ℚ), (80/173:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(507/347:ℚ), (253/173:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2190419999999/10000000000000:ℚ), (2190420000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12190419999999/10000000000000:ℚ), (12190420000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13356155154723/10000000000000:ℚ), (13359680986507/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12190419999999/10000000000000:ℚ) (13356155154723,13359680986504)) (right:=powerIntervalFromScaled (12190420000001/10000000000000:ℚ) (13356155154726,13359680986507)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(1871302168461/2500000000000:ℚ), (7487184660673/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2190419999999/10000000000000:ℚ), (2190420000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(327915015667/2000000000000:ℚ), (410001975611/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(7487184660673/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(410001975611/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell25Anchor2 (p : ℝ) (hp : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (109521/500000 : ℝ) (4/3 : ℝ) (1516343/2500000 : ℝ) (165293/500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (109521/500000 : ℝ)
  have h2 : (⟨(109521/500000:ℚ), (109521/500000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (109521/500000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(173/80:ℚ), (347/160:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(160/347:ℚ), (80/173:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(507/347:ℚ), (253/173:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(18628591440021/10000000000000:ℚ), (4665529004627/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18628591440021,18662116018508)) (right:=powerIntervalFromScaled (4/3:ℚ) (18628591440021,18662116018508)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(816088785241/2000000000000:ℚ), (4087787216927/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(2816088785241/2000000000000:ℚ), (14087787216927/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(8243518585619/5000000000000:ℚ), (4126784824593/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2816088785241/2000000000000:ℚ) (16487037171238,16494557526003)) (right:=powerIntervalFromScaled (14087787216927/10000000000000:ℚ) (16499601742863,16507139298372)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(6057984862941/10000000000000:ℚ), (6065371173813/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24838121920029/10000000000000:ℚ), (2488282135801/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24838121920029,24882821358010)) (right:=powerIntervalFromScaled (4/3:ℚ) (24838121920029,24882821358010)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2720295950803/5000000000000:ℚ), (2725191477951/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(411987792317/1250000000000:ℚ), (3305859566697/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6065371173813/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(3305859566697/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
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

private def gridExponents310SharedP507D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229116207313, 10229116207316), (10459863540573, 10459863540576), (10692228633602, 10692228633605),
  (10926198428321, 10926198428324), (11161760163211, 11161760163214), (11398901362357, 11398901362360), (11637609825054, 11637609825057),
  (11877873615934, 11877873615937), (12119681055579, 12119681055582), (12363020711586, 12363020711589), (12607881390066, 12607881390069),
  (12854252127547, 12854252127550), (13102122183248, 13102122183251), (13351481031714, 13351481031717), (13602318355787, 13602318355790),
  (13854624039890, 13854624039893), (14108388163613, 14108388163616), (14363600995572, 14363600995575), (14620252987546, 14620252987549),
  (14878334768851, 14878334768854), (15137837140965, 15137837140968), (15398751072367, 15398751072370), (15661067693594, 15661067693597),
  (15924778292500, 15924778292503), (16189874309702, 16189874309705), (16456347334213, 16456347334216), (16724189099244, 16724189099247),
  (16993391478170, 16993391478173), (17263946480652, 17263946480655), (17535846248906, 17535846248909), (17809083054115, 17809083054118),
  (18083649292974, 18083649292977), (18359537484358, 18359537484361), (18636740266123, 18636740266126), (18915250392011, 18915250392014),
  (19195060728673, 19195060728676), (19476164252794, 19476164252797), (19758554048323, 19758554048326), (20042223303793, 20042223303796),
  (20327165309740, 20327165309743), (20613373456209, 20613373456212), (20900841230336, 20900841230339), (21189562214024, 21189562214027),
  (21479530081685, 21479530081688), (21770738598062, 21770738598065), (22063181616122, 22063181616125), (22356853075011, 22356853075014),
  (22651746998084, 22651746998087), (22947857490986, 22947857490989), (23245178739806, 23245178739809), (23543705009275, 23543705009278),
  (23843430641032, 23843430641035), (24144350051933, 24144350051936), (24446457732418, 24446457732421), (24749748244923, 24749748244926),
  (25054216222341, 25054216222344), (25359856366531, 25359856366534), (25666663446863, 25666663446866), (25974632298817, 25974632298820),
  (26283757822609, 26283757822612), (26594034981866, 26594034981869), (26905458802339, 26905458802342), (27218024370642, 27218024370645),
  (27531726833038, 27531726833041)
]

private def supportGrid310SharedP507D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP507D160N64[i.val]!⟩

private theorem supportGridValid310SharedP507D160N64 : supportGrid310SharedP507D160N64.Valid (507/347:ℚ) (507/347:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[853617588416120409720647662948076508435738438716906974276956162623253208502019804254750784469431983496595340127524420122811968778536707488434927600541114728167910432277751408177808141275775959262121884940271748228566080861197997831492313126020341174934582299797696231752230239258029582844463933832524766504996038798972302657288490860285324793760405274506037217976982553560998217653617874968470400386025415782798742,
  253119934077250461714341177969692442307851871716497331391016848064252976479745296614985539333191164369106155173606425593368904381034594187657681314980994894007681364876775883931566007623533393971242160896654413128555444662777721937565910880478429041034877754929093773631183873556319306051123935973298420408546321567779942772945985523105473590057187365917717188794574028336152522000292646955988562732811333381811543,
  227217435430166534908908344819549527572311154371871509809673229631606778133622060315242942331758051762629426454472545323602582805252967950786399926100252960539240420652018970110889989023228626261518849820750456254377544811784962455159149619341296074138001585339085743894032506732106306766964193834672032195901344763315436969606018411243533580736288037575996592474302090105456455359552917911246721420852555182273051,
  220460148574923318237955267540387165704634087974224526259176277078385735608940237349188994834225747478392977070765392926259847808893187795636785038668649750933927086803946020379006169148194212452190957475287433326342889686850515367119910531673894423291026002974070859030364263890656728349298807968966488749617398390219901179948796945823755140657882520140134722922384521959102404313177288587211374120870282224012472,
  794132309168769009041311669370578334424158811853356721417187660619196979249164444059084099944042835209610723094183822817323404964186471235658661285848654669310635614670242288513992391003358599181854358768487198091926033106060616088519198790288103669666898880868412668852803987305298604588745301643104732723869028943037369770700086138601056297991118422903342778513824809956562931357402525310889900657035034847264961,
  211168340214732751855654097375871290165064598648660004834880911518239428308147675607003219373062516271070197215149249967062535551843344538451881110815882974154649721357731381169611740759494362970119966783512546744393529607430737545571758560855658528093245236887584718825566598018449717828897550670392177369004496888422949178697110597457638597202445663517080874835537051679830215731506467362866389646413243210412888,
  211868225167753643274440481288315772786294805508601348798521116483332018452541889611327809348922208380743332143349420027224513781792690244158959785620546426932351276168397354080996260028098021392292520470502732315487842831299785314449203298134729433690500915506048160739692703242538128967437028705587224428475886495586173041767286251641313230212954982141399522029236264122993582618380771353473743334513034784415028,
  393647681302855457763807120817019803882662833146115725500643151383922487990375965312753518057470935833168504829670730717736406099218906908323256204517672408757907864681171766303384534051850226456031252707149457981623493605700726326734907409655357792634078038748964916053897477566197029583987931735517570352193382171518305890434894129273261582270407081939440785231093970554003010956729436598928479547342196725080858,
  953812181536847142841311620886888454044451279987093158112573613707872648483804306251408087485852117383276595746302898711184667722050508319154153187865085710905394648047988495102504653566031491686441866887963512941644100166720765834470695650030619011998548862609618948519607203380279180078154361020392859416336609308577202191239317504674967003122545716681583228348334305099695914238743514449531447810901601918805507,
  606903908866489488291939959276696730124632708731201626321112171812221742328443247513032725877697815033635078210152947379386061085389171017641713186243910953847756046680090100360413270782311569145926255750496040362866075948856598159791051953019622725351142291249101633695033526499967591051567059440106633459338241988320599212479404991689631173312549181140617377478104648267729457792952251062578539286986785917426293,
  623679957919959296422899309000487861005949095393547340896338935631262387098652051445541665888372368568582845019675270125696162946101945318474888965187527216241600000127287204024261094319689880373351650190181613143771598642079400128140767643001213361705899118307288795092651756476813396982864862244062395529406952134768105273053093777195382628015508256660556822541841700484920280944191975256257169770230366760215954,
  97487741840575731840007794482727784696307874737369070686068411876612314132865603786265664069977555428831624256053675367615359419628157436396640265963649127389193781846711365289294569678638679195557390883031326556052989021809892085796951138094656986756052482794121583560312090923024023468967867707162748720274524710308268517315634191078793947759837759807500130894014793372958652078801517391811918058829579778961205,
  723248704490995446669331911066063883103374294368415792127255202657173036181351756632922794012038744978902761738188311683912473168809073505310814117999858813067268092859395447372970522784799613928630319637670204705073332799869293392719693712101554361171535605481661374440609804234920218645115028010256024345231762836056642609902339424606897567881846065003534635504224068757489652348141790670777367956091560489867553,
  577806145517091754317846477853500789514081060020961074206304699629550084587715155943483001761842808168324083677661417393421014355196387111875154557867415100739644648839165939398181773848550168440829780155411534140898598133007525251847039497998887002370950932994558886817114094138217587750188553566446657716158277148419520121043355798349723001062092513948396089227069566652367823306066501581375618887268214720793945,
  160767437449257289015331085161688066221261158379120118374960917711545429224973172123808731498995028283521393883628262351768061113414392396289935245161059812357274998195359934834495602370896327796807212806844836077602779393547373700868499636531118244342873135381780140355016134748450724141213486388623343725211054802657964425469904783181257888027798045059331098381240412086794315533248596829810803365063140223959192,
  685369642182665086761273677835442495784661724119341666419812230478819062170399297005989563630944105250980033292380162663459296792778791018555970596608922540411948404083173295129817355995490014993914307984788284408690425517311167086134849364573828665399276615154013931690244967823568908341014976340754259109028507201761436122114400815010261338333655694594077727153198253914665926841105862077469744545252643603657214,
  613957890073845812945666860340332089575725540537113684674959565683563510793409800406332001132853813412070296144943497809711598776754799629562242721677944215518171867035736226630502660079991431367587948829795830975144738102622108122781896539444555641568441076565379519907149436204444303051154382918602274585922262282436126623526675108993304376461254911557497299406347831163371238027286613893284983849324333634801283,
  694816111941870835506650325486435349907207514387097027294654894239093201838713159589330546435776995121756758152619550332350239535467533486925797003954229360165979109845839244241848050167100785974939415510675603913134416334955838017399627514198863121001575693341784389336133323212369856739862721957766236563975642698183187261736342886345048432616660853542113734696410861536983960890147395784907146885444830806527437,
  91648937902226164441961062105061360002034801096067178188440690307190694333911707749393995275556835936087586671627226628670080978984792087216502803530419546]

private def model_packet0 : ClippedChartReplay 64 294 28 7 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP507D160N64 (by decide) (507/347:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996953125297/1000000000000:ℚ),(17435832749/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(17419356917/625000000000:ℚ),(17289663093/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(174631219/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17419356917/625000000000:ℚ),(-6509265807/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(65019307881/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10078219690627/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(389523801693/400000000000:ℚ),(301179541641/2500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(170227062803/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9498183521349/10000000000000:ℚ),(541091062617/2500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9498183521349/10000000000000:ℚ),(298781629801/2500000000000:ℚ),(281254539477/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(170227062803/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2131651171981/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(170227062803/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8230392260561/10000000000000:ℚ),(1055030932523/2500000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(358143201631/500000000000:ℚ),(3177590092987/5000000000000:ℚ),(158900867149/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8230392260561/10000000000000:ℚ),(1055030932523/2500000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(358143201631/500000000000:ℚ),(1004018014083/2500000000000:ℚ),(1487355799119/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(612628997663/2500000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(358143201631/500000000000:ℚ),(1004018014083/2500000000000:ℚ),(1487355799119/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8230392260561/10000000000000:ℚ),(1055030932523/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8763063704829/10000000000000:ℚ),(788695210389/2500000000000:ℚ),(36547194821/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(286601974881/400000000000:ℚ),(1321366654657/2500000000000:ℚ),(31200734747/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7997730857851/10000000000000:ℚ),(20980159231/50000000000:ℚ),(281254539477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434443934321/10000000000000:ℚ),(1004018014083/2500000000000:ℚ),(107887948709/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(402606929469/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(402606929469/1000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩],![⟨(3490138491/31250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(3490138491/31250000000:ℚ),(3490138491/31250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3490138491/31250000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-46867/625000:ℚ),(1:ℚ),(-8503117/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-205001/1250000:ℚ),(1:ℚ),(-1497437/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-165293/500000:ℚ),(1:ℚ),(-1516343/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379092814417905094998860236222631460154153302285013121460874197805827447293535139707780988621579646579032639973064968119001417307818118469795334338217597785326155072370013709673042696185086995851727126436696577232157461318644972252345066842316930 (-1387472420544290210257839/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378323648534299592450642410063755075073596559545768750903103011603660321423344182983137217535496216498726117723770720828751848725564045179215006447867023003621388933740436015924918419229875082264439973760961309305857436726024125125622705886724224 (-1387156606591477340451111/356500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378374830754458280958245859557428256760790283697138023451021826843206492637411046667781761533960380320232631402390123668249155192078185510589479600665029462970600087171983392921550787411845768408712614897223535427354086780801822700849643949072514 (-1387177609886715922071579/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377995092541891852143379509433396649321681522136106998615472153433449026169639489954958427973437040882981576948334279674556750680584685492544373972190879059485689055984525281634943183156700134497669514757041867622469252041089332379856096466821250 (-1387021694119186109221773/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3359810766010143905520881071476943892906359918092876286840390588047929187000135069705827463887204901094559594141499557818158417594860497158689569893478635670546667038055101360504437896604268053492738994313565381650298719616021246496282095711346818 (-1379555136018262492625229/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377120280304615673932073856474326501377298188520389925426993456827328224018851475119554493420475995259553588892829657018995432466036982093574990769804746471523127263442190838823565081607365581460661153957641940222458622145009953035722805301473410 (-1386662483626412107260477/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379439551168414634329510109059820537808549984552069245313552239732756655089588327250539046746890604310570142354937225513666346937821190391970464880388204040973317562304669540139561793262080227308909024997184731280233608915588143362919527909412994 (-346903698813196067850699/89125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333998882140466197499897750244801452298888327240585906793102005409098070373309201348571738027567610417762032972598394786780116385972063014373372687527038464145450719672066140010071518399069999505628457395320442775725606944882683518210045999317122 (-684478309330817713530429/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373438468413479608124542646290070841171004435687875608851598444131229480370583223345104181508607028603099264642284607710045671929645526190339197855332443740813607050523159209561376347530678349200203247578937121826586767792786572269580326701400193 (-277030141917550607284413/71300000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378500715573810357629986950401979854027351655155364124027959154566618069225517604787720277184335305861943648919223393469019989012698364842071838569397481362075231136342538525929735462713221517382348534032479610004066349584319567652631897368739970 (-693614641210600368997269/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3365054013296623335241322520692283382113073714879581136149845736771227829382994015841360477148138308960764360000170391309426459411156631465331392857998015784134599154211667766794331721753769416282331315187380145350820114442976863699523098331713666 (-55268321793235704057819/14260000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3374098159044500988958065361841996726342877254219067812901021482417455048126840594381365725815706711376833087410303976777048720247759410311202522789916543517740207148273293056405524128641675075925478490179069608530976023935195513697561708032557186 (-34635539686720146427599/8912500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3349880816219948313169414018894154083933735623171271965769805000076961494750481970159168300845746508391570108468775018422014898201840487311939758369874882460670934135531171518741066697891065106026643873276293830631149776858363807159620283411656834 (-137547783746733409641447/35650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3378748968876778501013267946463766352720259016151443935492394370673017695814075708359111988328621843149139118098175329551014837432481791778611390005727997623573934103414482286663425632727434398328973627237339706056243251094153977217858344204673154 (-1387331246121271658936103/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3296945559438756741530392822634770923677388052640050951656867286113775492678889308508329635346973051241999933944047679467717940043613425367617663604766029065121135342247129804943666339590653526671903402698357065102965250924023643478387946602897538 (-676871191382077344521313/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3322950034319047347907053358544295381459365300234776289610095777755791640641293119564286664368086290908948819302388907259187663403187022746991109289438953046146538642245518292544843249549545197430122259408402109017983571504501265649054059031408770 (-682209962409826705344279/178250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368554330169914677108809622465083992521151867975593794807216546698325287850212240819367558439637315335919066619269854975755453703419780763993299826489803046010295998782660696172556557122358778954137863918443471066594129290071482225808858845016194 (-276629052105613056763461/71300000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3323290702134545855458226621454174305735816462287758330378007655557200066472715743822316742438381853060126473787556882052783520227095875129714493774715953952903721047368526397616358924458934839971602708958734143090170604864300027562758120560357506 (-1364559784077941691632583/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337279701523031631550004344952557472289848860079006427221105532853607070687154721150329004596416313596030167190961387458371960965625956615037783762906237792195115801306588842619479279484509330546880622099892014875973430886571377264939507305033858 (-1370303727717970408326651/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2991861290398066929897248782534735199428213628430181819679903563922300156278840606402812283032840562415205836801105853128437611802090231907355528488297693438964280433486942763078527514833824946259851919827380907839404558385959890413330991601758484 (-1380574803339285442593003/356500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3378230817270867163310763073076850743398358627597433876884444633087329535003396945308011915232578665738439149093311692771486538760671359023089862574254101390491480686240230814947207097920130591009801341439822713212965028665818834894832806314049666 (-138711848248076358685503/35650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344335554764136543282822300253191627548050439758980704737992329014628754215318606142484610628334453491115306263840792655153853969531610448804590687598146256120052513091606283890980247564552661001462409624412223929323049921148736379643510484779138 (-68660046237773044918017/17825000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3359053816137355212743183482371236287916773254528087367634529637163516235261551155507539339931010069847021021512934784530411096763452012629749050371869429621052320151935147827561559062833345051096404393747876563246126677128263666068754432746402071 (-1379244343404058973642841/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3228012537874243418072916875667675358026509923821914072610094907454676975181058617702614668704059676397867771258179973752818538920484180213416548300069740204534400583749658669993668644124735215235886971560256349247688635480519927939728042354851970 (-30474665305970836446303/7843000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289054120639032144861577313225101302218787292159791698231585056676963546998294766651826302649313733892135177597119084108381932462488811201742669841038735242808954930247329892531760173934875876128299984920451819460056692265291600810709421320384794 (-15230041768502966879037147/3921500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367729501993953609986094754260608510843148756027526102168281787345951052945760049362853178870838094301021754925207152633555027640755340678979712734293863032826982298598900706313502670850508392363243810023974667768594707556980699091269242037547281 (-1525359837440359173111687/392150000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3079347254667196067310008868840965935282747707735809606365925068562405672477697846929633504408534152797080171913643779108629655998655852658501127737299291956123516783226163414256118555023151502780172014522327971310479521789210078434129456620450065 (-15211525051031767912699413/3921500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2720874772708644266213771624375627033075654812755776599221093432282365428531220086258371992980619291980724635060816748968686278264538024416587013745481456468899436148356511348136535682419482443378000542827346394561452083619518862429958150547124497 (-7629886312831593158525691/1960750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3334099683764900727445423009929480619190343781038210328472475703670369535648345629018721013976109832312454139816830281243457624161720271697443426597734991177884537264970527190131530645517550827568620109076913513816564067153606704944287088188645506 (-342249505134033110171403/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303550227734524463430222619289907360602527754567892370953383301586230182831675674233900270330992411032005059995094035283002781383963870076163662299932619575368522014369697107245959935625757642479360890202784920024506790267967102271019475345252482 (-15230886423069565346806701/3921500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3064496232084740948627750172361438233579928241678963108579382378806646392264670373223217588894749218338600961860500213446498541753943138395961111372388923470521806257918067381801906382503210812772754358821484304631878000555305939858440481465782402 (-3052355585035753495394853/784300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2663788077863562903821292350403351237120248612704293841939935408150433691722981814877083439581767231130728541216763050361137359865802614051865174886774152988643787614314453829709173367279444494989968971119918618416033070235161039602936724120744209 (-15223549464345994521874257/3921500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317117996148757992366756449206275595255685422022900081572886257777545822082728411523688335300423911508914058637065431151879158502559385653604211582339069512544552008367053204680237570908727072764680397455673645401248418325586665823446097758322818 (-170253156725600897624811/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2656917288069901960932427203946195689711367357547574222083214717751486662997737450171177600694928327804639656982860349813638257882026638966645173286834461353704577502001416529333728353713090203805231479015453241506489683718564030231628915306995841 (-1894075107535592061867261/490187500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2755658261622310749170564708130539438204532243800975768633602843927471959563515900675685540611139150045335232395994503859678145547944843922788405779309555972657802172360780057366840729100830545924744252722358333013780126372219643215785296708579598 (-15229757530631759166734559/3921500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2263412933660058677573193749769912516529275321333615667624587655844282196213399042230979803261347498735672494226658973321126735727603171828389432133678907477484578024386447408458483053206810732558437345474949934580194285664643997970911799461253251 (-15190388841084202303227999/3921500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2494385217676396866578939113673179713798513393507979001233610366697030424109506692156598799303939616824364578918450101111290864009800547907519257720331419949832818772266071162010278246037816335852109505696789130874615698166463016453605354874155284 (-171773193781036036859127/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2604390316938067742866272333770800863019053687575975606102110746675611874030989465717055874270944989913075126646041955382737812857350084829772021898655240751797421150937396358748692728199475609879035345021888418547409383915381375846313423938597140 (-1365046973476287830776923/356500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2332590692191803594076210290502392720390937686359953650140983900772717785297181476342538617818837600943354010660723150323246497260346356738176742734424692672437614411135427447656111209588055393633798106053904770619542542058620010099331794762657921 (-15248163046716972703939317/3921500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1951819718796416653622717130454361913704481329074905037078544615678176478512760353949199639184703082319877659753335481544134748705236756578452568021036783419632227689500136135700043267165750678910018591397746714640386278903671196811647472885379348 (-1907937668053573303378977/490187500000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤294) (j : Fin n) :
    Fin 294 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough294 : ∀ j : Fin 38,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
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
    have valid := supportThrough256_packet0 offset
    rwa [atIndex] at valid
  by_cases h294 : j.val<294
  · let offset : Fin 38 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough294 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379092814417905094998860236222631460154153302285013121460874197805827447293535139707780988621579646579032639973064968119001417307818118469795334338217597785326155072370013709673042696185086995851727126436696577232157461318644972252345066842316930 (-1387472420544290210257839/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378323648534299592450642410063755075073596559545768750903103011603660321423344182983137217535496216498726117723770720828751848725564045179215006447867023003621388933740436015924918419229875082264439973760961309305857436726024125125622705886724224 (-1387156606591477340451111/356500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3378374830754458280958245859557428256760790283697138023451021826843206492637411046667781761533960380320232631402390123668249155192078185510589479600665029462970600087171983392921550787411845768408712614897223535427354086780801822700849643949072514 (-1387177609886715922071579/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377995092541891852143379509433396649321681522136106998615472153433449026169639489954958427973437040882981576948334279674556750680584685492544373972190879059485689055984525281634943183156700134497669514757041867622469252041089332379856096466821250 (-1387021694119186109221773/356500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3359810766010143905520881071476943892906359918092876286840390588047929187000135069705827463887204901094559594141499557818158417594860497158689569893478635670546667038055101360504437896604268053492738994313565381650298719616021246496282095711346818 (-1379555136018262492625229/356500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 true packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3377120280304615673932073856474326501377298188520389925426993456827328224018851475119554493420475995259553588892829657018995432466036982093574990769804746471523127263442190838823565081607365581460661153957641940222458622145009953035722805301473410 (-1386662483626412107260477/356500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3379439551168414634329510109059820537808549984552069245313552239732756655089588327250539046746890604310570142354937225513666346937821190391970464880388204040973317562304669540139561793262080227308909024997184731280233608915588143362919527909412994 (-346903698813196067850699/89125000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3333998882140466197499897750244801452298888327240585906793102005409098070373309201348571738027567610417762032972598394786780116385972063014373372687527038464145450719672066140010071518399069999505628457395320442775725606944882683518210045999317122 (-684478309330817713530429/178250000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3373438468413479608124542646290070841171004435687875608851598444131229480370583223345104181508607028603099264642284607710045671929645526190339197855332443740813607050523159209561376347530678349200203247578937121826586767792786572269580326701400193 (-277030141917550607284413/71300000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 false packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3378500715573810357629986950401979854027351655155364124027959154566618069225517604787720277184335305861943648919223393469019989012698364842071838569397481362075231136342538525929735462713221517382348534032479610004066349584319567652631897368739970 (-693614641210600368997269/178250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3365054013296623335241322520692283382113073714879581136149845736771227829382994015841360477148138308960764360000170391309426459411156631465331392857998015784134599154211667766794331721753769416282331315187380145350820114442976863699523098331713666 (-55268321793235704057819/14260000000000000000000:ℚ) true))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 false packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3374098159044500988958065361841996726342877254219067812901021482417455048126840594381365725815706711376833087410303976777048720247759410311202522789916543517740207148273293056405524128641675075925478490179069608530976023935195513697561708032557186 (-34635539686720146427599/8912500000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 false packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3349880816219948313169414018894154083933735623171271965769805000076961494750481970159168300845746508391570108468775018422014898201840487311939758369874882460670934135531171518741066697891065106026643873276293830631149776858363807159620283411656834 (-137547783746733409641447/35650000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3378748968876778501013267946463766352720259016151443935492394370673017695814075708359111988328621843149139118098175329551014837432481791778611390005727997623573934103414482286663425632727434398328973627237339706056243251094153977217858344204673154 (-1387331246121271658936103/356500000000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3296945559438756741530392822634770923677388052640050951656867286113775492678889308508329635346973051241999933944047679467717940043613425367617663604766029065121135342247129804943666339590653526671903402698357065102965250924023643478387946602897538 (-676871191382077344521313/178250000000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3322950034319047347907053358544295381459365300234776289610095777755791640641293119564286664368086290908948819302388907259187663403187022746991109289438953046146538642245518292544843249549545197430122259408402109017983571504501265649054059031408770 (-682209962409826705344279/178250000000000000000000:ℚ) true)

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3368554330169914677108809622465083992521151867975593794807216546698325287850212240819367558439637315335919066619269854975755453703419780763993299826489803046010295998782660696172556557122358778954137863918443471066594129290071482225808858845016194 (-276629052105613056763461/71300000000000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 false packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3323290702134545855458226621454174305735816462287758330378007655557200066472715743822316742438381853060126473787556882052783520227095875129714493774715953952903721047368526397616358924458934839971602708958734143090170604864300027562758120560357506 (-1364559784077941691632583/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337279701523031631550004344952557472289848860079006427221105532853607070687154721150329004596416313596030167190961387458371960965625956615037783762906237792195115801306588842619479279484509330546880622099892014875973430886571377264939507305033858 (-1370303727717970408326651/356500000000000000000000:ℚ) true))

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 false packedTree24_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree25OK_packet0⟩

private def packedTree27_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 2991861290398066929897248782534735199428213628430181819679903563922300156278840606402812283032840562415205836801105853128437611802090231907355528488297693438964280433486942763078527514833824946259851919827380907839404558385959890413330991601758484 (-1380574803339285442593003/356500000000000000000000:ℚ) true)

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 true packedTree26_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3378230817270867163310763073076850743398358627597433876884444633087329535003396945308011915232578665738439149093311692771486538760671359023089862574254101390491480686240230814947207097920130591009801341439822713212965028665818834894832806314049666 (-138711848248076358685503/35650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344335554764136543282822300253191627548050439758980704737992329014628754215318606142484610628334453491115306263840792655153853969531610448804590687598146256120052513091606283890980247564552661001462409624412223929323049921148736379643510484779138 (-68660046237773044918017/17825000000000000000000:ℚ) true))

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree30_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3359053816137355212743183482371236287916773254528087367634529637163516235261551155507539339931010069847021021512934784530411096763452012629749050371869429621052320151935147827561559062833345051096404393747876563246126677128263666068754432746402071 (-1379244343404058973642841/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3228012537874243418072916875667675358026509923821914072610094907454676975181058617702614668704059676397867771258179973752818538920484180213416548300069740204534400583749658669993668644124735215235886971560256349247688635480519927939728042354851970 (-30474665305970836446303/7843000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289054120639032144861577313225101302218787292159791698231585056676963546998294766651826302649313733892135177597119084108381932462488811201742669841038735242808954930247329892531760173934875876128299984920451819460056692265291600810709421320384794 (-15230041768502966879037147/3921500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3367729501993953609986094754260608510843148756027526102168281787345951052945760049362853178870838094301021754925207152633555027640755340678979712734293863032826982298598900706313502670850508392363243810023974667768594707556980699091269242037547281 (-1525359837440359173111687/392150000000000000000000:ℚ) true))

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree31_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 3079347254667196067310008868840965935282747707735809606365925068562405672477697846929633504408534152797080171913643779108629655998655852658501127737299291956123516783226163414256118555023151502780172014522327971310479521789210078434129456620450065 (-15211525051031767912699413/3921500000000000000000000:ℚ) true)

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 true packedTree30_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 294 28 7 :=
  .leaf (decodeClippedLeaf 16 2720874772708644266213771624375627033075654812755776599221093432282365428531220086258371992980619291980724635060816748968686278264538024416587013745481456468899436148356511348136535682419482443378000542827346394561452083619518862429958150547124497 (-7629886312831593158525691/1960750000000000000000000:ℚ) true)

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true packedTree32_packet0 packedTree33_packet0

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet0,packedTree33OK_packet0⟩

private def packedTree35_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 false packedTree29_packet0 packedTree34_packet0

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK_packet0,packedTree34OK_packet0⟩

private def packedTree36_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3334099683764900727445423009929480619190343781038210328472475703670369535648345629018721013976109832312454139816830281243457624161720271697443426597734991177884537264970527190131530645517550827568620109076913513816564067153606704944287088188645506 (-342249505134033110171403/89125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303550227734524463430222619289907360602527754567892370953383301586230182831675674233900270330992411032005059995094035283002781383963870076163662299932619575368522014369697107245959935625757642479360890202784920024506790267967102271019475345252482 (-15230886423069565346806701/3921500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3064496232084740948627750172361438233579928241678963108579382378806646392264670373223217588894749218338600961860500213446498541753943138395961111372388923470521806257918067381801906382503210812772754358821484304631878000555305939858440481465782402 (-3052355585035753495394853/784300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2663788077863562903821292350403351237120248612704293841939935408150433691722981814877083439581767231130728541216763050361137359865802614051865174886774152988643787614314453829709173367279444494989968971119918618416033070235161039602936724120744209 (-15223549464345994521874257/3921500000000000000000000:ℚ) true)))

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3317117996148757992366756449206275595255685422022900081572886257777545822082728411523688335300423911508914058637065431151879158502559385653604211582339069512544552008367053204680237570908727072764680397455673645401248418325586665823446097758322818 (-170253156725600897624811/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2656917288069901960932427203946195689711367357547574222083214717751486662997737450171177600694928327804639656982860349813638257882026638966645173286834461353704577502001416529333728353713090203805231479015453241506489683718564030231628915306995841 (-1894075107535592061867261/490187500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2755658261622310749170564708130539438204532243800975768633602843927471959563515900675685540611139150045335232395994503859678145547944843922788405779309555972657802172360780057366840729100830545924744252722358333013780126372219643215785296708579598 (-15229757530631759166734559/3921500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2263412933660058677573193749769912516529275321333615667624587655844282196213399042230979803261347498735672494226658973321126735727603171828389432133678907477484578024386447408458483053206810732558437345474949934580194285664643997970911799461253251 (-15190388841084202303227999/3921500000000000000000000:ℚ) true)))

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 true packedTree36_packet0 packedTree37_packet0

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree37OK_packet0⟩

private def packedTree39_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 false packedTree35_packet0 packedTree38_packet0

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet0,packedTree38OK_packet0⟩

private def packedTree40_packet0 : ClippedChartTree 294 28 7 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2494385217676396866578939113673179713798513393507979001233610366697030424109506692156598799303939616824364578918450101111290864009800547907519257720331419949832818772266071162010278246037816335852109505696789130874615698166463016453605354874155284 (-171773193781036036859127/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2604390316938067742866272333770800863019053687575975606102110746675611874030989465717055874270944989913075126646041955382737812857350084829772021898655240751797421150937396358748692728199475609879035345021888418547409383915381375846313423938597140 (-1365046973476287830776923/356500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2332590692191803594076210290502392720390937686359953650140983900772717785297181476342538617818837600943354010660723150323246497260346356738176742734424692672437614411135427447656111209588055393633798106053904770619542542058620010099331794762657921 (-15248163046716972703939317/3921500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1951819718796416653622717130454361913704481329074905037078544615678176478512760353949199639184703082319877659753335481544134748705236756578452568021036783419632227689500136135700043267165750678910018591397746714640386278903671196811647472885379348 (-1907937668053573303378977/490187500000000000000000:ℚ) true)))

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41_packet0 : ClippedChartTree 294 28 7 :=
  .split 0 true packedTree39_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 294 28 7 :=
  .split 1 false packedTree28_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet0,packedTree41OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree42_packet0 from rfl]
  exact packedTree42OK_packet0

private theorem numeric310Clipped334B0S10Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (253/80:ℚ) (507/160:ℚ) (507/347:ℚ) supportGrid310SharedP507D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP507D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0



private def receiverPerm_packet0 : Equiv.Perm (Fin 3) where
  toFun := ![0,1,2]
  invFun := ![0,1,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped334B0S10Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ))
    (hk : (81904297/71300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model_packet0.core.parameters p (pairOrbitRow P) model_packet0.core.orders model_packet0.core.signs)
    (hMinority : (-1:ℝ)*P 0 2<0)
    (hReceiver : 0≤(-1:ℝ)*P 1 2)
    (hOrder : (-1:ℝ)*P 1 2≤(-1:ℝ)*P 2 2)
    (hActive : 0<(-1:ℝ)*P 1 2+(-1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(253/80:ℚ), (507/160:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model_packet0.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model_packet0.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient25 (81904297/71300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (109521/500000 : ℝ) t a b) :
      (receiver310Rule a b 1 2 0).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 1 2 0).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm_packet0 2 (by norm_num : |(-1:ℝ)|=1)
      (show (-1:ℝ)*P 0 2= -(-((-1:ℝ)*P 0 2)) by ring)
      (show (-1:ℝ)*P 1 2=(-1:ℝ)*P 1 2 from rfl)
      (show (-1:ℝ)*P 2 2=(-1:ℝ)*P 2 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped334B0S10Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-46867/625000:ℚ),(1:ℚ),(-8503117/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-46867/625000:ℚ),(1:ℚ),(-8503117/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (8503117/10000000:ℚ) (46867/625000:ℚ) 1 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell25Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-205001/1250000:ℚ),(1:ℚ),(-1497437/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-205001/1250000:ℚ),(1:ℚ),(-1497437/2000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1497437/2000000:ℚ) (205001/1250000:ℚ) 1 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell25Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-165293/500000:ℚ),(1:ℚ),(-1516343/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-165293/500000:ℚ),(1:ℚ),(-1516343/2500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1516343/2500000:ℚ) (165293/500000:ℚ) 1 2 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell25Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (-1:ℚ)*coordForm 2 2 k)-(fun k => (-1:ℚ)*coordForm 1 2 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (-1:ℝ)) P 1 2 2 hOrder (-1) (by norm_num)


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ_packet0 : ChartParameters := ⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩

private theorem physical310Clipped334B0S10Grouped4Support16Ordered (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ))
    (hk : (81904297/71300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ_packet0.k:ℝ) (θ_packet0.A:ℝ) (θ_packet0.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,false]])
    (hMinority : (-1:ℝ)*P 0 2<0)
    (hReceiver : 0≤(-1:ℝ)*P 1 2)
    (hOrder : (-1:ℝ)*P 1 2≤(-1:ℝ)*P 2 2)
    (hActive : 0<(-1:ℝ)*P 1 2+(-1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ_packet0.k:ℝ) := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ_packet0.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ_packet0.A:ℝ)<3 := by
    change ((((9222434667/3921500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ_packet0.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ_packet0.firstTail:ℝ)+(θ_packet0.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped334B0S10Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (503/160 : ℝ)≤p) (hU : p≤(63/20 : ℝ))
    (hk : (1781507017/1559300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((1781507017/1559300000:ℚ):ℝ) ((18467844417/7796500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,false]])
    (hMinority : (-1:ℝ)*P 0 2<0)
    (hReceiver : 0≤(-1:ℝ)*P 1 2)
    (hOrder : (-1:ℝ)*P 1 2≤(-1:ℝ)*P 2 2)
    (hActive : 0<(-1:ℝ)*P 1 2+(-1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ))
    (hk : (81904297/71300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,false]])
    (hMinority : (-1:ℝ)*P 0 2<0)
    (hReceiver : 0≤(-1:ℝ)*P 1 2)
    (hOrder : (-1:ℝ)*P 1 2≤(-1:ℝ)*P 2 2)
    (hActive : 0<(-1:ℝ)*P 1 2+(-1:ℝ)*P 2 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Clipped334B0S7Grouped4Support16Ordered, @HlawkaSchatten.MiddlePrimal.physical310Clipped334B0S10Grouped4Support16Ordered⟩

#print axioms solution
