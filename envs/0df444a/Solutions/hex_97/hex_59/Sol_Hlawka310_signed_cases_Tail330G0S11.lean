-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T23:05:09.082804+00:00
-- url     : https://prove2.me/submissions/9b534c6a-26c6-4911-a94f-9cc0574ce621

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

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl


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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def weakerSmallRow310Rule (r : ℚ) (i : Fin 3) : Row 16 :=
  asRow ((fun j => r*pairNormForm i j)-rowForm i)

private theorem weakerSmallRow310Rule.sound {p : ℝ} {X : Matrix3} (r : ℚ) (i : Fin 3)
    (hr : r≤19/500)
    (cut : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound) :
    (weakerSmallRow310Rule r i).eval (chartPoint p X)≤(weakerSmallRow310Rule r i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at cut
  simp only [weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero]
  have cast : (r:ℝ)≤((19/500:ℚ):ℝ) := by exact_mod_cast hr
  have scale : (r:ℝ)≤19/500 := by simpa [Rat.cast_div,Rat.cast_ofNat] using cast
  have H := mul_le_mul_of_nonneg_right scale (lpNorm_nonneg p (pair X i))
  exact sub_nonpos.mpr (H.trans (sub_nonpos.mp cut))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP20281D6400N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114350750553, 10114350750556), (10229110939180, 10229110939183), (10344278865434, 10344278865437),
  (10459852848881, 10459852848884), (10575831228714, 10575831228717), (10692212363377, 10692212363380), (10808994630199, 10808994630202),
  (10926176425040, 10926176425043), (11043756161943, 11043756161946), (11161732272796, 11161732272799), (11280103207005, 11280103207008),
  (11398867431171, 11398867431174), (11518023428780, 11518023428783), (11637569699898, 11637569699901), (11757504760872, 11757504760875),
  (11877827144043, 11877827144046), (11998535397463, 11998535397466), (12119628084618, 12119628084621), (12241103784159, 12241103784162),
  (12362961089645, 12362961089648), (12485198609278, 12485198609281), (12607814965660, 12607814965663), (12730808795546, 12730808795549),
  (12854178749608, 12854178749611), (12977923492197, 12977923492200), (13102041701122, 13102041701125), (13226532067424, 13226532067427),
  (13351393295159, 13351393295162), (13476624101189, 13476624101192), (13602223214969, 13602223214972), (13728189378351, 13728189378354),
  (13854521345380, 13854521345383), (13981217882102, 13981217882105), (14108277766379, 14108277766382), (14235699787694, 14235699787697),
  (14363482746981, 14363482746984), (14491625456437, 14491625456440), (14620126739356, 14620126739359), (14748985429956, 14748985429959),
  (14878200373213, 14878200373216), (15007770424696, 15007770424699), (15137694450413, 15137694450416), (15267971326649, 15267971326652),
  (15398599939818, 15398599939821), (15529579186310, 15529579186313), (15660907972346, 15660907972349), (15792585213833, 15792585213836),
  (15924609836225, 15924609836228), (16056980774384, 16056980774387), (16189696972445, 16189696972448), (16322757383685, 16322757383688),
  (16456160970390, 16456160970393), (16589906703730, 16589906703733), (16723993563635, 16723993563638), (16858420538670, 16858420538673),
  (16993186625919, 16993186625922), (17128290830861, 17128290830864), (17263732167261, 17263732167264), (17399509657055, 17399509657058),
  (17535622330236, 17535622330239), (17672069224748, 17672069224751), (17808849386379, 17808849386382), (17945961868654, 17945961868657),
  (18083405732734, 18083405732737), (18221180047315, 18221180047318), (18359283888527, 18359283888530), (18497716339837, 18497716339840),
  (18636476491955, 18636476491958), (18775563442739, 18775563442742), (18914976297103, 18914976297106), (19054714166925, 19054714166928),
  (19194776170961, 19194776170964), (19335161434753, 19335161434756), (19475869090548, 19475869090551), (19616898277213, 19616898277216),
  (19758248140147, 19758248140150), (19899917831206, 19899917831209), (20041906508621, 20041906508624), (20184213336915, 20184213336918),
  (20326837486834, 20326837486837), (20469778135262, 20469778135265), (20613034465154, 20613034465157), (20756605665456, 20756605665459),
  (20900490931040, 20900490931043), (21044689462625, 21044689462628), (21189200466714, 21189200466717), (21334023155520, 21334023155523),
  (21479156746904, 21479156746907), (21624600464303, 21624600464306), (21770353536669, 21770353536672), (21916415198401, 21916415198404),
  (22062784689285, 22062784689288), (22209461254430, 22209461254433), (22356444144209, 22356444144212), (22503732614193, 22503732614196),
  (22651325925100, 22651325925103), (22799223342730, 22799223342733), (22947424137910, 22947424137913), (23095927586438, 23095927586441),
  (23244732969027, 23244732969030), (23393839571250, 23393839571253), (23543246683484, 23543246683487), (23692953600862, 23692953600865),
  (23842959623215, 23842959623218), (23993264055024, 23993264055027), (24143866205370, 24143866205373), (24294765387880, 24294765387883),
  (24445960920682, 24445960920685), (24597452126354, 24597452126357), (24749238331877, 24749238331880), (24901318868588, 24901318868591),
  (25053693072136, 25053693072139), (25206360282430, 25206360282433), (25359319843602, 25359319843605), (25512571103957, 25512571103960),
  (25666113415931, 25666113415934), (25819946136049, 25819946136052), (25974068624881, 25974068624884), (26128480247002, 26128480247005),
  (26283180370949, 26283180370952), (26438168369181, 26438168369184), (26593443618039, 26593443618042), (26749005497708, 26749005497711),
  (26904853392175, 26904853392178), (27060986689194, 27060986689197), (27217404780246, 27217404780249), (27374107060501, 27374107060504),
  (27531092928784, 27531092928787)
]

private def supportGrid310SharedP20281D6400N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP20281D6400N128[i.val]!⟩

private theorem supportGridValid310SharedP20281D6400N128 : supportGrid310SharedP20281D6400N128.Valid (20281/13881:ℚ) (20281/13881:ℚ) := by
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

private def supportWords : Array ℕ := #[447930181628076887033038751671669287334663799262961799588648812106355360731982277665409616645461909609123825317218340336504600583961515652166184775910279239115114861978296831750606492738772598757217309572334390947146584087252823723529752246449732734672445416521695293290238847415829883508860673120860555976936093921253215539724098495638419820936058268015393680871373760175966526104919162752559494649731379351787839,
  1044309027435245630939953903862460776950254084171220720790516014915284335861071226985519494777003653734566956544911869374976829894306277041704769725681583164796233780171963281814503209602972114148747358235499481822046227844609772772730051807772965456551878284063113912466283531431274194938986665944031376093574167773440675133275765070835655989840798435102696783185756785543798262513953877085536789832760532827653833,
  394878216362921946644501861372198535837985048205774833518881640863187076336929242683147148360272009394945376028628394294455738824250355478587525932953461581578316602056578923195596085865973788627215045633977527054536308284811956459294101534110625249833996522623538571800927081749614408945895642677692879774049724632202701813739033521335763225831489832579152122077132793682351206707037385297198249721778009186923387,
  1052123538396046906089554215567469451328984329240019715558165319793632384009254513459338712240135509090274616617051196195224414402366876279625759071038623935458923660542494795502032105535914122516848851270809552826360920047526719598978795812704135748362638361410044550190625659768260221016021169501285510455019727622177503882989712450253428666310333283001875500835312455377589906787018304129151945952685340577281749,
  939297588230918210548235691067223678508628965705433877790467070259211887778277323521109987509774522498249518029014551325454524432881513174002360718685824836232117297039592791862257050012494464681583487795702115428491600751264747366956019611224486231431704638150718186202746447786512146054166517711255395588082627492170979907029236180756477692411894151317738713405210603906298145432408759357979290807907099377971492,
  1039245126758888593444915826794898460801809777609422837767994670204696051499041117752579260150946291496026201607357923030809989764676438252372717372292363843396456844706217463614347289331269463134788979506311438047832881492439946234560346490686051290237916243530627641323355553062529876647917178329551324097809066717646404889424032389794303759933241289484456041096260912541078166774222374076877340348787651611212057,
  886708223801330872287501060997367730171239206496460207148093024347222127134120331330309868731024361910273392385488997361744871475733360962611598403545193674165404238580915855246494805389909427639136906089273749782413834317099398968901070771235110745821408465634122506290861942468041473938741259719141465327547683688135368336175102700987764441726363908129733174516207292786719478801756782637522558882377159773222927,
  693860617432646571699472583721696996933743423806254172366953794447514176907008270076511711541958263589820642380657146946979198168176058378220718402558643776539911656296855627704566487142156038626359204460794102215525724805182690065336422692285378068414373189860631591008489449409471967600701685711147379145869061283172589838080920615301822170685915187805170048072061878903900343533515214268422045125863170593784643,
  990657113745161576777177708696558618296735305762827325324002305166641418527720669127002224016805287020242136580324171453445560663203739497038601151116777466736219546338352112414635918414612828461546606885507036781596421344200644859491629151880853794044333079715017174642325239467050997648969873441136358618567645685537584491441150726896194822494283584162097630467613533479835168475812426992519916665500473623948256,
  745722555030670480909392261493985928036410432681660708135288374008567132458398511484862737845869582126294680570175680789135330396524876188034941978408697628520652361595750471380700313596064901237092897772071221229771467399357871440314749036603993771224350712019019093132292439531720045128316915586487929444750017717772072237293225584796809273691880867371668192317778443518357598717273308375716788365545913298044898,
  387153484350076729052541271235355283561381545321076238158902713773780920435951631568373618066370154318213076946014073833025686200866917734081252323544686473001272024880191105134472895284460298382838583348046451802900954027709360442332663525207581421900161414277493969428360716654800192578077738984579946248224001156260380323446595820914194772551705409130478259738982488424010537526759511703962787604317024346041625,
  872215459466175576867260503409594840265179698857699373894387169067506145641018286264111013200944306583219170225080138292798423510040987784463928506478024515297100120436401608958908160713240313462221471767130929503424885646044369277298241812150071751689064482222253460663342759679730993106827156956610439376396689029453439238891523512304634917552474261855685703143348640564687654503064200940370890501365161184029556,
  677643725530062225342634100095912723298899889361266958528820853582746839002979576655785925385872592681125248308533456683208100692778409035534533179762574696884737316028735931781197655769715506491609348394679002964734357203467725921624790848493879160472829274011354599490157593102191983758778326057813446113705850588717257880967458665772893218484947810544820740185101647075997357823493049297528614967233054993665892,
  487813417738141209786796578233996823028790721783091048942858635621599842763954013824075307179864470187513482806472291008047039293159993350853918660899343610095116616833467048900913151094230437116777977438878413016419956726407721728590283455438003358858234268301826684901493836466324270009521150767266952582503517617552192090796270675687429719563008418862046337930085056677658117650184783013459704149997383663895902,
  745979206017081320345546038603199186847917743142825491956854656695310248217886537001119181905196522136821469712494936163247122987694263826361196242042945544428258105443068602907059059379527944311066958303440863458768886276581219637216026430827809642431719794450452935589097087761558740708142748523486198581654535828192065394694788272350688290459844167751203792018080379634938094137807837614059743119872697224614592,
  713747676842607007719526218375535372891235817777631969976823747374800022540080886634939783511860539072822627997162051973449955122014773646691062699593916358788480143359968897971188953715435656234424727534946209604282139148217562130128484283604773582414885239173210429516457583262344593407512165096805341933795762014941552327950085697303528229600988234264577994127128202289276175684235958447921531512656076216519486,
  564669898614215067017632848623793035771018167240822693547748468624462285807186797178143318340954390185366336301789291650675446579887546665901001779785489669541681502905129927198242340956605574221805825520478743453450790045748244245916552238099883274607657471255956204552815596347824589220088816892611316349731491061391192097549339934770946456191265267558497845218078506692954722922821908780990166506698222284341110,
  641672096971968311169489690345489414448190901757263404899297779051670911094304208382849163420374087368505668129815944207124492737305013792572159232444618418936360620831949123075096897186530715888555731071716245418104142533046504416583598146531518907919413630151153986458046413376001955264744381645505990132074068769966661868933995641072762660031591485206332485605087375774855706190580830024406189413183280807417826,
  584987549014741100367818009192072109528974328216640370979143128550546065915723499786169378373371903123936218616419806615106255455091071914116392520039615075963817053284355030068791701612798246276958958066221327089394685630745781847433525066930275046351646669711905795883256442286935067485795072543149633124005177388129449795272808697641331450872288158059490360625922463778262769306362931235446396389240655145199512,
  1167630154407370896214325049802323722201648116495018990136744515344651830652364562481891831949317863472690877303587828039666206489647185587148957495067271434033864749598250839129689283671136397578978821514605373751794255217534735799680794874069220864631861997227361706922901880625176204756952397445663783327000278821700409780694812576073454930372440831682765758831602472584391856884552698740866442568606771427135563,
  863076261133941272821993717967361098696621187829444777888758558526711898538074041467317028763541183449844382405061158071633967957582831651972258064948142166038675611578016683309452372361110641759996757583686192707101501610765850807767958257086349069597951885187484420907146807954755949609493451199004012751150378332751916594134347551417533302366060003817704064390962382888299660865075696014260015721782017317171239,
  407274533974435929381946429620397082717238316599385380080279420908879136990341364111717313008249830317943230983751233904570440037965644423664663631343773402735590459938645335653616656642519199865068830924573606478249781393392760337984117003723431081490907181891749232139712425948591954045029762994721595821380691840925700905241761133577338877402397318807854820573721157877164780040197080372515251104475164026333469,
  619503178965985636337294578383925018078165557997763153930951815977553541912533944344082538902684614224573905212489301475889991660928324396844269292199307223582118821029711045093309207679809195946744728450473914606695105340732102251572861196292864741044658535301760819102828297957668126950575993301172108880266216211632518074595947488982788684622946734605171364470337773094312410761332176880722103846169599534586003,
  689195589198727226058746956351734372234976535249119562989916158259707897247194046215637225778747531137360675431710281565526824161480029263180785574686742026797858902595023760217747498090925324193480670235078163263836095606089913255122100734000158411908017404565812344735533537523108405933142144048355090047829762350101587598832515048230641322717099867157523255175879669413720125568525617784411262494857983922035985,
  877353767543466346926655076913529780990112563332462017631719717232523128153149463626769835192268493102334644945530388208475605789332132046325000242963569275570081386592688616312512257308648876636886747144662839197231153770593423744369551547604296575726976851574360199229078041227994264966912914864177042906612946542408886102246619634008499532310978061462415070496835614653341340364272593549505535823246104558550820,
  707129760688856853468106541757429153008476944464953067555392761480681913151262353587760312153967648370127280144132098431595319301916252448374835712659779830113570741480883492881384029361956596604118347827148144915841951795669898182700475914631377893408864813533108185091987986706860853600784552704196938247522324755860313502858379108065678446537561776945766260201476643408559444017958293391959292313281684624956945,
  1103445581391598378488052588440448612517366206233448467965544392848010086517547335778485988040493253183978956509092114068141191410107140024252439160941440243965684932807212351759211144084715822238329359963528060743227302536127781142509348421776362414696273574684683311151748726987708117088530333293445682682007575130448981940246388250146942205408917948836233576622269439676635630885665351833623326586840608852999528,
  623499829097626920176944327888988531045017410536958703703690421154579824861527177824008802099882133845030461277308394762659871809441978957705181279030110744061101933603797924696056761196902877894183807632253442203815449204484112946753753139592943977591672936880527214146954181052682383446631745724346007099376048400477047948602974277387303805787848648899680639063905867375603631169317642945889721027245966721259177,
  581192352524600400824974919298168875735874264939649186326308318281193567285319076441412571401649488203215623792589448340596374160136031213461968675665982219368733933180894837661626328571871081382477335432237399973765555284431467514518722876419716619817022554620656443125634627276468374027734962017212960373035214415958515904734585332155283550220526711027630556196900943191911909528682466769096793224121810799775891,
  912615144614650700311022364528982163426944755074003774370487042501020327568063642949909207740188782913080279054828327486500184047890695995466586299423340431777076114295737348171924541628065900775028519913252157636353332264589334252890923868310962315855089817925287332674209814159308759146836092759746009493844993596290821358098130688733332846651908571718639636189476948627031596000549503222098102925860404868081114,
  417581076125962546836570419095230077518545901500245577843215453964626491544638610793878142450575269827859437806345216423241372162661440331544425445698907982961431839428651040677220949309077591340984888437993097374242385495749203468261222246856978419989776954601837894131085089593311594014150986723188242835891552988346421037684670454187161487566446893028817096583410591449422409642059145344014518692729371518575928,
  696996613944135843855414592595725728561292784667245894443160926880937725263341066314459659180872054188506335705488422639408553971188241722236793408212971207301517994085734618166247256393244864286280133016075750512878124016160401678581699189695036367823011116706440746161910158261217072034884893651939588915883058584160535943430905037332986926521712091199517694591700606428104203830588226182853849400585231063221709,
  660908487740855824089085185996796227104679722506703324341618699907503438528163283963129820291282514241082168532826381653855625315386063427677344140023367167685683668903811746153879195102901952770947072653658576397149655079955462808834482009573968567177732018009417349509785217109580738306554226528026108068829122121253604854307606104957464778228764211434208437266425728334253898859477150526685795632440165835728363,
  451593914213377454550806864363295895628609404707539317507778596359050617164645577882780948967558388005926772576386936297107887188699318364576980728934598174460367877946084595532843738696864896453913526860491570395156923751445345541435353873583267639451650534043006581269421494740053194825457336880347022078249948947398843101780473664477191287612342954911987681760426466950949600206367555921025717042288087520028565,
  1037801325526068609868967203986490404221412896927216789989149423235917214724169878186715291123150776114984806123079872519356373022828176028064705102862989937915231091301320083070087033992686760479793318791337644495221833041616029210788144055317525219149262540539759971402197519592362001874329088000541993947786856602879740391091424647984417343609958927656387625283289197967096679582120664193001643137563929250109490,
  1054552173311802254152810115656344707110739960630775046179687726485426996312750880566714378115391224314338983518812339474961835145032019800924661195910856870718084501632975348090113058358076111154951148732038575331542939154437350402444965793268847369249443172616989247657998824328111146162642308754902284963560582784240676518327076101675636981185355365215616466056476939597579815640477311763442727946607131197224916,
  582743111152430014388453248131375718703501456382490640103552493015299229417759483720666454321458168009384497448116409385539528655429046702443192727654069752674653690827080177982933570140464387371478763782224442362192563875795355616931993633684816081711937580294172071181472118304810898871548256033846415392669583389957237211583770785561914690759712791183073251813178538599472850770775537594844885481275548623903610,
  1034834817600399794400325027814069933464664030856021352111709418317223927279208947775089370440345228419456131097447837139177082865917649951504907342291919028795086772364098217661920893194408556053304977136572655313768346901680878208016433283700221587488883289055142915568273040544676146025432320234529453076060314120152944796307242305713049940639380496540849556852271885991315493849409879838057439427050288723492760,
  1034176047048434940503290490064470351584545849491342146913599160616759990884465498369261904799287412953440073556784789749194384046773962781781364218853488377696602018775549189340991722845128382320352427204922582116929532033915131777146356406040698419752137979171911861896314646785958908664221202605327863079651594639317348695188466335898287404047589151033024841961174769718881974332340666091297397655590958848317680,
  796058764047638217246624681888236137755634709766516344859079429603904188870371072334728674464978131241961833375335926521168540591255628356711940485123342462479507051561344973937805091724208458458015783744157144640790491592957780471247804722037092143857153468237173459427350665017748504173814898052158613256043815702925428305224145423817701268634347959303607630685154508932024718478937881999130018617700263304908899,
  1098995730777505936458053940719061495629032204411819778107103568368218263866653036008207604821348359695565470303346153712058994057545513991165258020395536943032772473395597162170782747557467058191267831011299179253835402370749636945580318412536280093602314303128958555793333921861679707358545704893179946428952180072929648088491760337065699554378109290467424359439245301668396321983033501113115590791128467381009067,
  768550490091833143344230367402436933662183643596276544231591162365736237945680665178900559822810662768278878675787085034866132839984496107731621209286198265271982678254456828128760029496909865990729054461805975931092862079193469656725279293983146693108657326244930019767015359928664404479894789699625586669238351365063815035132332714301605290085764437569705935680771026746363101267505819405036823115426514922609314,
  824190243081363644007686572374842180455721208524135772389979795047042745132351784547476837613290389179354772369240477394026407909753485694063879798356784989530436368176543331946934926250595164315220936193350449156417206036126442418820876855400572310640147975694096296750539309998857731289785425416337107949294673151420382454324326576845515099645661452068414002558987240488637518262806127526956757318082500815477819,
  1087626686862168386195679265494913695746597413541598700548658860850302915639453607564085687525217064597883731707768089271632281624851060363051300306075502459742813058684939133526387751548533597880876155284333752245441842114997455333079607928121985410608229433612835912517127851954704360446375292300139207340094090698690508729107983798292371410904580832166878924905114902265090305773001804370020978743475501881266688,
  857640601342127066726070924449634665167755994428462607707679082894163161388256375972851469580172124142939662229036513922933446967959039358585144822830985256917999517916896101540890764391842174685265404632800541327290805582543076041571779738362634065683478240756230591213108282837015500941600457775458329011223205264843881474468255394303359398546689663384185392239558363258084031384566976467628244646017938963346887,
  517621983743939202244325835273138629810570785071337093388517904926003057418908252718263201712684875610601155200282008292962288928638254517750205351147599946877320614603811006834534351518663409022935343517612839578545510953163593427426879219228891810982624161872899805297931931180645671137276105757663113893121227882109584754567400197884840428661687865372770599201739353380708077951715950391203937004777988320938481,
  1086320732700753276797768253954192757530351281353245144468188100311282533636955154842579390497586851560257256687924236783262270940195501159487375993175936055499052869775624900299736441626051341722888016458030920421659956753979026621948362165656822954879129788303187740585096320787487759839578547686822247544992552564727394201552923286108909472965732865709062573625090798578866200521520696060726431264777587675878432,
  1094876979818263323235921335257120554273983981627037285933641881591911163295178300784526137350766301830368020756300071217152870275588536125500043200198558026986545926990479293384553439708928564399657678757427041243100206010925059861037695219562174501156069627303432099002896160909002338966587749583111622246333880217454907340957243127229549368359332176148934014710611319397884957266338585416510819914955835195020384,
  393211901916054987747386878437734443538787209209217322598299204043293702563664008176423148940964268527491540919067898591552671936903507413013264978523686826128843661039254520294395359801044368001525985026334160152400691317456879089814920300210846923471032788716855649949826656602782350]

private def model : ClippedChartReplay 128 779 30 4 where
  core := ⟨⟨(180209840917/156869300000:ℚ),(1844463958317/784346500000:ℚ),(877/1250:ℚ),(612588552699/2500000000000:ℚ),(21287524837/125000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP20281D6400N128 (by decide) (20281/13881:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012387/10000000000000:ℚ),(1570483/100000000:ℚ),(1570483/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1947626653041/2000000000000:ℚ),(12045153/100000000:ℚ),(24333/1562500:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(3403909/50000000:ℚ),(1570483/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1947626653041/2000000000000:ℚ),(6753293/100000000:ℚ),(12045153/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(3403909/50000000:ℚ),(3403909/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(21099633/50000000:ℚ),(3177447/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(1570483/100000000:ℚ),(3403909/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1947626653041/2000000000000:ℚ),(12045153/100000000:ℚ),(6753293/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(3177447/50000000:ℚ),(21099633/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(36339/156250:ℚ),(21099633/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3581345337843/5000000000000:ℚ),(14874937/50000000:ℚ),(1606361/4000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454370519759/2500000000000:ℚ),(3160511/6250000:ℚ),(1119867/3125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3321116562843/5000000000000:ℚ),(1606361/4000000:ℚ),(1606361/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(12251771/50000000:ℚ),(3403909/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003041/2000000000000:ℚ),(3403909/50000000:ℚ),(12251771/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000002699/2500000000000:ℚ),(12251771/50000000:ℚ),(12251771/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547695263623/625000000000:ℚ),(15772667/50000000:ℚ),(3177447/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1791258604507/2500000000000:ℚ),(26426599/50000000:ℚ),(1364291/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3153169837843/5000000000000:ℚ),(3160511/6250000:ℚ),(814331/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(130285317643/250000000000:ℚ),(45612897/100000000:ℚ),(45612897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1646085523041/2000000000000:ℚ),(21099633/50000000:ℚ),(1461433/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(799779726397/1000000000000:ℚ),(10489603/25000000:ℚ),(2249671/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547695263623/625000000000:ℚ),(15772667/50000000:ℚ),(1461433/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3582517211167/5000000000000:ℚ),(26426599/50000000:ℚ),(1247637/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(852914091397/1000000000000:ℚ),(31331539/100000000:ℚ),(2249671/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487325736167/5000000000000:ℚ),(26292643/50000000:ℚ),(9666691/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3581345337843/5000000000000:ℚ),(1606361/4000000:ℚ),(14874937/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454370519759/2500000000000:ℚ),(1119867/3125000:ℚ),(3160511/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1920787054507/2500000000000:ℚ),(14874937/50000000:ℚ),(14874937/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3153169837843/5000000000000:ℚ),(814331/3125000:ℚ),(3160511/6250000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(62350852459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(62350852459/5000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62350852459/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(1116699175773/10000000000000:ℚ),(1116699175773/10000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩],![⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(805170426561/2000000000000:ℚ),(805170426561/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3372036570472829234586818036110148975759811908327248298376455285082921486563422946684102404817301932772429443516856020333523455834289443412776873464513548844438488066551578205663952488474757751251501226524917374166799488656471712011769408017912064 (-3046245719597685110652648471/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366307157212171375647817363600048313674408859980123448196003877996730172785022153340009896629520882134035678128689804943730197198895776345151624288771925556639647027063007382970907902508688494690044314650723520631929938447575100802573131128492288 (-608213986822570494492962547/156869300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372006694642538008955759689924853461029229964979025577507742234236910403846785113071726908974017098284645447802328681599852273687053906267188726117434519609068329055446416627832941627555027239760389564628674943880861764180199878785291487864148224 (-3046218742402598205849348471/784346500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3372019301357325321148057970165485540594097868758792018468999832326072651127161986989831176247149915849918901996331584897747673220858695642957898379057267501863165933716604358845353092381414562721429718442643941723547249090553544779343696577060992 (-3046230159941323963051848471/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366579295551213716273116530734921561845918769446512614292406259251428866753967699838529390690180642292078826437378852920031208035436790448889872191398785873797187828796481619040947160617671280693467296955698133088571138544694535348326972790919425 (-3041315707637625773104926999/784346500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3371973536898893260173247696195843969030827164693360171403280993700155245899758678866590696498677257959396635718859624599521888725916831237830644501848481457660633582689790122967742326311977181836680234640609160067371338097828479169189349509386368 (-609237765451620907303317453/156869300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3355661672170079137965988466631516037104592888195293066817774924095054779878674860454714975842485139783363666540691527648230944082570122596018037776518430032353869269742785403381766495178634106647785990125601552669186507495524341199798501153689858 (-303145294350729490862712453/78434650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377889237812770083979140689575830370200525275703910120715579147819437337395521846674024043868078715578827129047863721132662328316653521751223555979882663111478906904978047612360526961764472052893690966820613923367389580796192022083461998016712962 (-610306594146712144985247453/156869300000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3372248410165729924256669257150138964286239658925158881276974336539383695865112623058714235878549328841448746373840457328253231947579247146106454518806750255646029172476475106975289622686714911043300066507291015927705055180538604275508365041705090 (-3046437128709187820529259677/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366008034252221717290240674038204132062896607487224880609611549316906055113329212324194926038333598976151823275118919075648443843437157692907282134318264756118265023563194848660784209439473288079036169464599973327889383552185813710485087587049602 (-608159930072996961209487453/156869300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367433686994288791266275435177994421893174005090689894180714407432525098771272186624496824358949598572654870053085050881876163371212972315690266887730343796819604607228413120098087893783864836523309178398581917480949147238026866693186850383712515 (-380260947889576346464316967/98043312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3362559707053961652591175494248067551666829813526245238996541405335849175354256743235784043588926133180055820334660408982152424373232331129566697134698124213262882008066329704113663746356313354005956828722282597140162444182176877582212209412231298 (-607536910350029944523757453/156869300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3347099160230319639173722383357944188600202915680315525116498174923690963143573180167481012538778845682922807225051562422490185015597077031928391714987472088265849249984064661653296001777621990521106783483544103014674589035483755819803482764857603 (-7559294269186192810749/1960866250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3361381500159989854151311491944090224572858716230009555846746276116084754320828290611536180064844071135583749312148719762515767385143412947775391948560387106275271310304875525246897578354024846684572280756537646050247289846607872781704403514200194 (-607324027828174081367187453/156869300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3375503885884063875719809093543659022829624723219667827553136667016120099477319625930929209039824284582487386488665161247395009551057685242972621535645148226745324163677593835543863650110835245880176173220811155701438405712340266685895521033244932 (-609875614805932237676487453/156869300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3371701632982234438333443902059476389548075604038127206740126463193556135872666241365434884052065167183560209827297036791671529409706233304441449960242801623381057402488472196105130113246300658827503664418562075135893785894495896109201670906302724 (-30459432019677745355157/7843465000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3335743245134880156286819405967964479024611005500931327892701051989641536470865110546425229578114900938079822856510837275824414552348153492907524592776136178239504800555731785582315678166243415512823499255049382766213208927403038140685511474270337 (-602691790657259142108717453/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084199172856646031502479708969923724950135941346827260595857824213134576378432862763289716235498385381866535509544421113127326008294087965111932456000747931263231494035921144451468306338096711465153889557122341577247161071266345825901064071663879 (-610645024415477297235166707/156869300000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3300613618550125555129879143585487926999490182208746074789679683595827989429407078424363393132823005318116446080190903253921603724291618191161791342289143560489958948223763701172073791485625591978114316936889645471760969609619720067832008676298882 (-7454308349395451328753/1960866250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290878708182091183811605259511924344555865512778183267198106640871780483610016618792982521655302286675666884439693106041005295006248115282359982311657522826536541069661429766531116698749295232874031349408160475954760194548267502078072089345790081 (-594585804700616550270267453/156869300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313843662452106222984519208984469610797342806374076361587903059517230575444653733603012460246710143852599379116979169168330267364256874664980161912129361169330373745833853621610415824003150390450738642598536498737847127518954399684196050978484353 (-11974700664841562333037/3137386000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2499478877435970114023896130680802442351856185234094112191584277661030392599648827687920146650205887175297682487223860746070262921422576747492774463645713219407359749412136348871146699960334170388476307714455977583048623024972843128853348119838849 (-86783013701381310379799007/22409900000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3355631379588885997914224583084376981695238011970008329621402348302101216032099308409498307879217354816813475522614180324239616285330600066395896473292394524505263977950086470052043936472100959857568136290041727724829435964328244321128395587965188 (-606285121498983772258522359/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280176805486632857242822402399954199825311020559114375901197672940903041640179524712396790855273233614419420892404431730498195924057907032734038632521593940959216714558903326258865883101444604517825549134041518704655999426923564364017557034205313 (-59782612588336678663353/15686930000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305495881414631130119119904170308278622363698116283519634602744710137525866326382192824114772857454978962537842784653008086931830608175028108302805137258527406100085676190928983217447018146284697834954834721687307591783205707890671782468413018372 (-597226797121810631917827453/156869300000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3360188238139680515428608752519271924299074518693637918896663580364340576225726321712556597474912812329245318265546144922067604282838995890736411908376332900292398246503164572372124922981433906058927880470911561869955119380929082518060649853497604 (-607108429423412460262693629/156869300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294549450127391787348223848535468541662376108537123566232157423031185255059954399113528048542462512914436347025893758717564739006421478043053660373413984241412374029053156822963504673650780609292784854768870303829837553360325054956450956288942209 (-2976245117879373134337639933/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2760152503350071874159012400296199405590090716429732745479520660936357757104069134559963966653128607915689594778905881918556570298114868883333448239477739403724496761820474502559951417038463221134887819352741023502956797841907085897391853947040007 (-762811082412214100204285001/196086625000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290462868922634993834328965654464655677101751482377484325279549993295401947665010707209556939120140279615322685351751095866242917881802549744633746742090244948943044929763084925529896579954383290105350975442021527434774660644094881427410454589569 (-297255330029953516189422453/78434650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2457327284667834032820806721174446954183622100904391544089018532257364799029338821757356008966550836655081556070368146191863392016297883067122470647434454931988042461243576545564617105896292819937078773714275528074755060512255416608015904055410817 (-379451923574729625275495403/98043312500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3340608577493989540387687839328665586038861021508376633921207727415591626751139018472644366524269217060616739086122766786821249483385727191819037010256747783037872037992002334073203426190952108572910334448704898512345433717406894199629372735869188 (-603570831799499913191577453/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257873052569659970729804153638645403295535981504085931437067455997708901780347653766844717076993235631478792832887210621944532404841083921400566389178566308346659212137951083716635635989316388325054378900586424941487865007027446489756580224999553 (-58862243696961845705421/15686930000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3282831665014311637435431988993213190483360008593240982038704413001552082307754113120917501462077439383702712179805585719815550867620921586760815892118480749648435322895558134439033238727006322478429466739417530951625375895105547905891286642262145 (-3707074247152074181059/980433125000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3376415867092417539974289902883504907094836517992423084494272233072549627973872861168191730403713487887871084119165517743245556126901084583060013000113216212455214169314945424553008539921246981106859392230773147168723144640524025466396670642180225 (-3050202056815407071097885453/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214681510019308011918986647512472826781068753421131484888528429261017721872100509603211017236097286742826224749270472040995454015394219775048356783159678775791375761436903649648600373435372851928664791749002815996989249961049160862351209737220225 (-1516527346788030926806386813/392173250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3377971884726033826068413617249986980815236988693979589511550779539123881796372655171912684724523019237160306825106893957716639392165194015960565890389625466896558267613133906133509335021272966306778290643989460123217134137032106643878010293309701 (-610321519256044131138082359/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3288762811758495252192651899890723799131874654697099249159908439054659212410923748938274966520035700665683947550564119882196002498293971046499657488471495006530192647929925528706395915898033319412358176685919067297793730907483465242271091817173253 (-29710175023745482102443/7843465000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3376014015035110901992647514480452208747176523195808159203069115454722964432692585176673213860975505293078444210932561867110393169139609968633582714148230215742156218049788178488748039705966974935434451006025802744364736830332759464436862193488144 (-190614939448398575232665391/49021656250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343875383627473317969212738890739724813776942822497090194672323085948547215458287739039020540792739496195405236730228870389244082125349412922886812950212276637986671964339508456366892692288569499641285898435355030391633636903037682554265045401729 (-755201356739967372219085431/196086625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1292040944958959631676440086399761980667185979983177308575663139923014781223604454269681865335758659661585675991616139889995951661013352224276079650471661322827136085144535060706996294380494806705980567416383067292739171420954187094166542917554449 (-1520131138375719689424676839/392173250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2921531085387482679821877569944111414539586549713649178011217789554952012122945425003389132415050684160344459257269492513832621032966978250018542331946878101436992608759313647370858472709268511733993533065014470825477129974338136060160732133576965 (-43393709412513419233633221/11204950000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3373853578358858190912512942210622472730898139854815919162666176588521411175565871509612160208348460455881658995041714280253698881044340898288429387780142377042214159143217059064859239632464022501108371078037558176462324361757782580476503964442892 (-761971805893346356089836349/196086625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302882488601706696853376111546345501805788498189050529729496549765246886628802742246978981485718471822271112008560411920214817285806927505790522520056444381275908984588429951186225866723504001016692719993401883306243536621206119945214224387457153 (-3053044033794040342415252037/784346500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1822722192787420167440574116795228217555653858615721673003217141023338591580437924588177745397018194377571035300522075969435525656958103227829348264739838412754250779370490481382103234997928377826986787691209051805872857968087357547948408865702162 (-380051796996594395362007709/98043312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1513519695520349031800701455247788181951221655888213888637185315485364488985890936647393271083530876583372118598813128566203854671240660564618955880599474623920875412524477332784462969455154091050569116285222298743037766994017701429432869973717267 (-758958786138810522042464961/196086625000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3333816423386160024208624788837841403269312486047466599924869025447985449185584823856059188845260680064401335465344943804385080013729956675203860165873621155579554156843165824853553149710868977178008546961710573861133012232031840687608801456132364 (-602343657194713999661785533/156869300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2865816438699692708175440421231008077497392961934716525057379120817172905233037950913418378069557639644698367509194491557686382917789342065253883906192876949841494536202884578624277762182411967600450087671515156623837752513904099593069164160594049 (-596042658338155991754477453/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2846151161790561091708072488890038294273402372356524616439767729556292121664859361114991008541852644133069863039210206456559545169503885199632475260879597455102864314863417086916184659271442664761157776288265663279636150011764902533799513575780481 (-85011905513122790645703/21884667968750000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2636559397208486324271440787837396409115539919684322655709309964024628226998168095457635416081643295569466395490606609260461638308977760190382152841311091250221147519551697638399166070914691711295958412805366480183160461966955144327531665947611397 (-303119411937392986831576953/78434650000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3348638742250236800745569199559783587674986264261818547057246868942717252664530257162963021395065630893249955364798822971815116152422303006727403659998652240188249487954016751155175700241434694087677501493723087188808543389971794600525497260597509 (-3025108498857830176638568497/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2580732826856563031647541276436767060515965454512951100614066813338439920505304744415758520243048932296734352459204064998125490173795171109496724211814378121082576522320455526215644452387879882005268413092197610782346451692569182350918457909715205 (-305324663437938169202247219/78434650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360045657237315337423833994356424779558833253064286138323651850931748546536271266427489472800969934153111855588105137760983408454006004275213016955395220506922065910539436768660026900667566323228003392922608388054790462655482213781369304102080773 (-1517706687057277496846497119/392173250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345460808246615799489439593726940595243022622392875663121807126059567054650392149017825955638150667450466961836774453813452208978894955070466723362236711665120913130258954209483910715167610708909830583655337150416628401650997114756408109282033932 (-1511118848976097035316531353/392173250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2749211177261382857328123377515061128335121462364588316929094600950714320166097923895279355050437513933871415043472641588282796947437876733381072293141895074737809002472396316292463596526850841959468479683344554891607469504861925796266890593071370 (-606534640586584597600015461/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2055200744798442630025175343410375920412461111238292538126039199239894162507353892931712094495629812482466111508514235802757707651646358737966783098925682160890955295178789159780451465971438712461207283286645253001068175385924593492423433246781707 (-3040213685634034213156402899/784346500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3284274091980187151546552491753246041787279599563032365263751784368379785761350476125602918464542021069207288908491035704130427913225784948902246260007063687640245803593800785452926388710412891974025582172793730444640993453262495402421848838029580 (-1483481277808556454378623739/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3372771510688603785257761022359493050667328114330249220384431355903038129516124998047680399133480685383585772269890002684976635072134206266731769892385531629555771155139583957759863107458579532593318999201614864488836231789142901031553732007903500 (-609381945478709835217301121/156869300000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3344966854239955271510687569235413893231128698359069579142461742512003069256846163498094570689146974500453926245116459933056975230729480214023453637898602844457181527009744394359513489658810926409472811492659497559561879402068937285783846559056003 (-302179144233389984579367453/78434650000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3342792768971659996550906040398075445399317302945456616445672122652346097874231503167562215680971953468120880774889040657959815212751498953780902679455900619005497358242383085080738722737932628539213240861418155542772958558065092811511109023441027 (-120793094858951269176086211/31373860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378261031711265876596484926752565543943162063023598505323459497250356537245017321553029055636414882341806263395191817750705318375996335840314869126282415539470426805193195520143261196404642794057341754874944406595068386897508354621902518854410517 (-3051868807795623449272302369/784346500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2927547874442039275274773843858027242511537295660042123826807216735894034068473375521965144900036536247834945914452861600463520460029571443602992897215135319513258352433332023041497042189159118830590939984009942906147928548466346910799911698026774 (-3039877944960726011389341009/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1862104163248224603691310831508854471495062037264919576726477107412829417333937195011265906390954571170992618747958441749972019662173023877745004800595912415175884981777366712242428527820524248234728405222552275750552841897611153075655741058044183 (-762274735696675103329761357/196086625000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2413086076829862763066412742363845007644596869085381604441827568889748601896809385730121627983826525566948584661268089716675224942006304577531940834272208251157088496690748687715719482690853356237787448267780688551119771355951905289585962304549142 (-190559292154207513398551499/49021656250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1790793369412035992559994937406458490723856233383961352779438146905434476101295101677662942573895362215992668940258108968106333188442626476446160371944768048661526995038412953883585958806712129983402340061117539262958860151206517642822422439420183 (-3026664916868287904696450133/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115763231656837544981092744132390972817393506603171071715731570213546968612938573540732199322264340414648257694486351036248934470504619276946252301158945815427974562775131512316295586196470481242244202996955547357038730762199647112975004408647959 (-754338791511939921712375869/196086625000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2747223952678796433604088227626743810137305628627740155592966157410634195850159378727885143704107876084531030080421368047042230958658659269380661602774259646406143644963126675101898348345478910239165216341259352762894045777039805780172877765558552 (-98239566148482795809969331/25301500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1907277460525573544904553003132221740277386712972712866330604683453304290670616996296686026719123404996657529166584197815629866159659161612313558706342156619585443218682707105823583226384687135097146670977152427260498650342326631784235463822266648 (-152373409185418410078995751/39217325000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1572408134749670152268861726401165077299153414973682105516298706110392714079828868205149884376214251194394493843675339538485607219252821883089561506976592486191916881180740430960483348727499387090111929963713245140237206234181112784812230691508505 (-3046775348097532883544016341/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 873753951172857289131886217654140998712138078360125775638626923856749215363285720159095981579887168958333547530755714740965485542261928213980648277214211616973571859312264712613371212516126331698107302427634369991865848034537288486975525409272089 (-1516528911540961918384673403/392173250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3083620696557662052087011842582938483406867037035739767072316896404678977632010693046065406207507087793491383979269637519580747125076855319720986047873598584468984574743558681742554131097359516809647856612684130547991230934147448094332636722917507 (-602590204807441125679707453/156869300000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2925280463018614509990486920664651782656044936558903117312876552445575051195343983713862001572905113393237212329608658281398721215577709161990404816245927328260707349300893787682113734455479425518495069487763936006070857536997666147529496694231171 (-603358892688373681809/156869300000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2687399621158116244161005558688141843816673257084580956035840189254299219899250503479664373869767415688109278538436313600377096369027711230835467089541955890881085092202464732865875061822364993459576239989219031641620669530481762701905729896218755 (-1516323504282500305812721101/392173250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2215298442938387960631625826159376339187213858193553530481097369706273010573224956899007116226176284989993348320274113352981019245555514497103267776821349115324582286244387886645298767281968596780844322921854909926386973277748533435109109712015636 (-3391932073740627332314233/875386718750000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2385395349659063672679364364316565958349802464608420507734119693754100467104418899791983252586441700878017866227755527041009248152037377944662980858568851655577693877831445529240297789181062709255357900848469424404104978415069648024654901290193176 (-120048362578062784353543789/31373860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598245492518235989696610295968686710556519024083946155796688777837572572010941400412596176400946335225034716798345794870539802685989526380849809470786966377618977146631681305053192017373311057768053934469712567065493321243929765098373852864434457 (-757806983075123080799820207/196086625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1606743538302834091634931147779476187209312683779986165677731146710519295121764226493491285409186460543428986553537333061958419287267100757188122837759553818374592930298729164728956966838697398312756213395770098930309424754041483794774079064494357 (-1479341050732304608875928899/392173250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2886223245698236484275417903546297871319655154961155159069298691820756104453076967373826736222471359166584337479806200991847877908969494318510405912320387125717733848977186594450412093765479572174379342533857359638037696617271743535891541444866309 (-610583432707985235076625073/156869300000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2642268363628012537499955589979581718153631298225798825668232892828597987598351956714579126538908815309023645028043888480913951779905992444263169588392572846025117960501014271391843502294442100932948206159346408656212699851984758503736383561335056 (-122108071769698794858428967/31373860000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2148615485541000567287057955459475648220349237191770121997142243816706737432551299710759164038067142559543803602024476817679410414278177096839973561862288721667164480589010865368054566956833973452704418491290556363075591878066569583057758932119824 (-762721101292421367993104379/196086625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2572689326071450651425451076253991878940827358618324893716597761769148150720320531937807880143018274574758955351736776575914055887893253520630936684860442422126958815869689558068385064481681282214793326298818450938394097517825132229245816458936592 (-1514054116852743087450919767/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2081279948324857395421546572633993680421831191086915475047859981398153621867115864390335702528510467905762193672546934060205017701153570535216362463163858679101768510775877267549707363195016249629556883608010671381913232358474757670342615153312016 (-15184293246758002777294581/3921732500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1881877092124743560246664787499617340751852996684379634596704996843437428986558529282339464294319967413789235047757256583632877131008248321871293737855157607817099725880571055316874657331753493265436527662509715095679616858188774134986764202782993 (-3043540819167938532990857433/784346500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2135827484111442835019477905419265333888561667148032912350514619118308553117512303796367768474618525519718590290862447094581697403976438708652831889349752626162143059044531013170707591172862681540274336934357053530661410340779658582337690217324817 (-758569834718718634835987823/196086625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1409217441649329707392849774299147114902034456145716821355963640679049037522789847697629422488248446833627057171641316758419234749108474362224125466194283154459237384268338588301432889003287836912995001948486481731059388103299570456165146897932561 (-1514905418237271826251703467/392173250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2120535278605300088735798001942801487751495234246747120086666560305858770122366407804063984132182053999436178823023721721257948006809233319387110128486230764798886877876061280957474974549110259710668650281493547523545039737491125393372261539627281 (-1517136832602005554642082187/392173250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2491859264412110317583538191226047224533922030286866802125022376354505317625789253266902851365217889702475173297419010057480656797979651120498449480322243587932220153701468779518204912144148613740748968280626923215782919974779107023420513589383429 (-189832765762807718559711327/49021656250000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2661481153245237643785492028508215930856188085446056253696224014949407419142109448474583265399974851125863409055474261022870897504929517155105187521508662074634422846093625080241579724845454294840568642514139835361900183616975618746675560038756628 (-3052824553898327334431093727/784346500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2226956241968503767173108208256117130171047806009778672784026076573476532150654195864510050835662703921947516127398865073423406341971209484681943505096314375762104643354045940183595312991716696699800646638253788954273993730947657287795287884693633 (-187983331097514553074623421/49021656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563076326691649227427689864463413816728995468931527365007343900931948535721520620767461234878250368322856463237232306790950009510383323330402859648775790514851533955649050447536904632501482774723406494481705058973069311058553730464964335797035287 (-94591890306677616863182803/24510828125000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2711432473567715411407559052889356049720080221286856792957049054513751613088429276812326700997902915045693620434703076816220260073066472035833811397341013684316089857744215991664690528438605637552750261891998776682161247898042513161451370480193816 (-43444993299536351318482137/11204950000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1908916932527326180760467677120752841678283892393640103908547620542504638999142908309643227580323319681154055039754216463543333203033512512330648055004890154383540638489287896413877087093609070161594421716460841172461065547579573152901888908927257 (-189797941488847748868726933/49021656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1554808718108956882381532641566614177016945285012926176370242217906718225735682573316994697758979208647948931071963811323858740261172115494145398991568486558803445478691418850633437968846711897816963882611111281295752598559856865258470894929314073 (-216578586022939195765339947/56024750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1441617375872556178127902665748942134987279995943471017917253131294106031286707407717603937138006812505279871131870174685625434605038813054726652387095763545643197675194660429147121754153921675764176790013344438973546737551573902045850453223133445 (-3017565294071072454980873733/784346500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3358823144513067803793411021646505326795650901835749428679864824266261493221198895955022203657155326142991827860610042523574684870800798735140036846388641924279384446976512623611097115295602500304121743150214434966897647452412825128781259409514780 (-7585772416591430485203/1960866250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1999563796106954406240336151936138960555416479861669158983617844480087551045650098684126802498677089846819990626338121371698940970946854037899502258421643430918731036417008881446941863214413088702429348457908914371240407268376158397553379785240705 (-75281381874339197467564659/19608662500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3361675674202977752828726159884802740513874998907583849006993355300764674801868592611080526685931474156815367147515863572106596805716862045199665029044308835855752915259842688190506065613168069982799607716389309405029823303942694308774417826197633 (-3796107440653302425859/980433125000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2306171003178410078200424837192303407349074169410789377284260422735171405374769514800401015347700727333749550181744531223948596315605110907980910317665756094900622641449006436687336976097600299822107730354733822333038727268083524256508540568727836 (-1512759034507859317471805991/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1891207728070852639723542049078159577752477306020679180598548305070633327138708375336884574509536786107292735907301732154201270500884354826535181810037506810678140038978743869457742828037333626310778469888496333475817053125703705874639852610109569 (-1500467219344772616264026211/392173250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2055116587163159113526844330057664971139936512815611431916639249046388350785936715077695735066348173418326500898884693257091473884468718736129576231884423466239387976091062137006422033370478707954783344173883372738106935662792728709316787892601106 (-605877787633784315640678027/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1540610822330815733192236455421068579743327444339884919545062838280452496660580971210183802833805144698477335935431333426722253921989816670889321715409816269097044870012857846640305506800856571890987106199107603705961338259925189041785756517175571 (-302890540731199568460681531/78434650000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1797146346209893899331972189007746614554365376598304724721622844829018444553069240416713927091131964907116512218431898611408488399177325285913148169743573842878072446072115932543774088373417193952103097459457225522479761041313878481734501585113362 (-95402534470955249341879689/24510828125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2562350830162584478327400362567585074764063574721630864646122293849568790943782269842187772094301724623577618273420552989014443642305072002506661111001952690517704054360659778601950933965132020546810817872863369100467766615842167505966112662036755 (-3030106589740361841712226319/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1165376020012190385897655275609666391482098538251742191920470853996261718621264379310250641008817370279640762233654995117863855118209453642270113243270116569229113146017713521856111106913397202232762968658394133588761478364579676087414773874213139 (-605050952709054996258563541/156869300000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2239960302693844910716473884124517352711919612037811715557761715270655013233493119518941947526475117851439262466048875859858138140624162261204667556175425836398616599447465192886051026704532895613383985927064196093571237705672505796289916353683740 (-607081184121927539350503483/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1540753377186249782538063198927586716771535724552591801875054362043845763942004753018581265675792786948319345080933970427402737660596642809959928958130238089343387234476812272726004740224784711922920731964265673629173759268284378722858378966741276 (-1517763960460321821963738849/392173250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1079120773250692211482287463472796490748733695202015837941463971016971345629657726754995972858826905050051366017820384314033045704766684599347112751531852397668004135560241240360829237052401847494588720584145634056168022109410376713533346366943362 (-5399232154624222989958323/1400618750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2325392674799235426134025003438417104229722224422610152302070812113278508230608664522081562549704365206959261844520694128535613854274593685783829045937637110339207129448867546719106820737809256012141246138675697600154983114834506317445062278189340 (-189762019199844332036434113/49021656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1644486349325061552874672645944721751119601994012124944806565810638379113782952564008664582132116048315913320912022957567002556756734471107583751591383938873749604015386775721677802141496030536295353593255979168115867126744666184953736301781000476 (-3033395395779416082131754039/784346500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 984398789116113285418268670014149628962823018675580256601479417830905680338226330273232483350108741635491180631416372474885640034606509008955441947358688542631945960428541428244061280899193712406279959710148010905852283112830613421678552145694849 (-37922421848841478404331089/9804331250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1027864397478429169642653222108760099338961510510597208650853877883558528657170701206449507961698382034377059402100947549972372341673717916653902158616371722684239113632035550375631517830576017505440400800294115687645079349306493053608847676756242 (-3050854066940103612407932821/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 898990822985424604113376587940608146218145042052584437938933097973316111673940170317239642982643779647131844894905973951269249947041320716557961937478949135390434475685124879949659149371919708051911275423903707861912215637603860779834723773456659 (-605991289057034216024403237/156869300000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1182497735931423292804961258261403498559312860375439997750023971230311829928912295762000658153225750144621328690411381290881204012178685766436190927147130385494086926495579432785293408011873174841399426753530028918112908175818050217920479375110418 (-3047142110882253294259547073/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1198164887014758802352143329430489730230735032998238986159206541376354569277508410628831274908649332181072950710876472925563296195299027174094356176278713825532154828685462556634137210589295281302606258345990295738054573232479366009836221624254738 (-1515125353744701109626190839/392173250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 785390101128548814527512993421361552792862307266147891563246232782793136335215385850791957287658758941605299378088268736255864725584336543623071020895581434587243901467051610180516971335118366349209197007193518909044393698214594205651677817409811 (-304986608555030921993757489/78434650000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2890985640584539181734774068093945370272425748551402673405115319588099207097455487536706449773892050098959995969228396060031959245504825746515548813685687205785437736225467662056763944337949385943976788831882887694939073931234011866452009335886090 (-3038476844735728689776642709/784346500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3342391932744677484889671370594675633381854406068189505067073878571562529376188348189337321744011978156349542282966213171314066527536663226884672896462340065110220155892796389130699748516635561610295700635655024780665078974719879066195888955388033 (-377433162591500707813389771/98043312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2793385236110260337536712054633261617319701480956752107308312390291823796622011551149178156494363335583680999294752414394586517150899380933523491679017415876503937194107762286467667651921171434927616656533747412622819786897672901402398302386516234 (-121562790291132999640285623/31373860000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2550065638696355895031841127794504604196759194666977735523703210228773669629084488700601050616749565568173006933944080646943819417433020029217391040033078584120149939038277065282028893994518950384310877107377392447018217437639444195003591713898763 (-23501567071411526934883917/6127707031250000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2318249486197218949939088444096694419530460729591123774280061148180496326120581376487369421677493539226826402375005567968677440412183334714269052873421915679317491263366981781925425245845790648334349226074026507932883785838867520891797029716304146 (-605370476275653458185613613/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2267788739990841703133187263982736257638079669175514900463041458319952603390121271041700174555953342741622546239009983484949649833570901480013180409133972444810288009353585064373462185801518746440882121496252492310058955141761575137484785586430227 (-43337417785317043757070357/11204950000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2035946592654188733122421569483607551313590624748543349219857074310864284559090989694718062913668215832880359049606114294954514023875872184281884687682835412347915125118804089541176246688828986654180439511433109748583162025711565971552247708172572 (-3043582449966546455574930609/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1402744648967131683770248829113464453576692186591586380081480887030360581853838701919741223569831858502205814311920681759941159161679214478832142874767973429058930092575093184208192773226022100577586793884034501526352984136799000230232423560839298 (-14907323439417320066931/3921732500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1508599768793069825032768452504844856315679858590456828068194415904323992192067415122375505444398754483389396115953839534455556697424982921988557050541375250955766916240253306781877858742208904694397948109787276493269329649820671035992377936269579 (-377637530942406932440408761/98043312500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2670542047169991738782490519820720690621008428248749749366778978754441481360026436004544520656903862295330261714390392473411298467372491140949288923870446854883195227915610248183464790352129708904672271634003662782183658877870204058171120999792924 (-47292102019778146032778917/12255414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705976824905226512705966073837554201441440304511915576457518741152785662624314518275772496802637857565109878124187884579072151110002108543503238114234787677754072309068945971999690304581298846265352797691759634285595065335102729879471711793008924 (-758034346087898467312775601/196086625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1531941205409228392295960786876749725883559105659315726586267834974857636441012519592019159586633964301201549844393862952602873794338650069403428892462112976399943685113825576267035502490370128281557941105478054176942968087989747879119004991881345 (-15151140539545644525241089/3921732500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1445766052961719475668043990145742149845281608572523091917933500587957863859598745053627018510446738088968748546285564480091033029307614305819246608609385618520134855319785159901997259362752212908278149659808741331002294488932497823229945227960594 (-1524285067316639880284847537/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1083574954797993338856524055492795190247650969304437144492503049078227587537979192243096299837975673498251316585178462533481620674261495961110895096192038480325543095057084795798571217305042022546451845307169212671876710606397773202090383784935699 (-380415970625327577010414251/98043312500000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2837007907468787938409126236180946873844813254862966724968783098567911932726742649282597214050764725159702037169678402247297420801778028442487731663579929571316101770046138062488924890564869782129287630407182449121542143905935369264991063693578524 (-3019307395396256459236723227/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2756778696422485653343744328442790113552144893265428120141574842361393163001050671723504950244050387500850799236521704948979609795775307941409090983848788000087431771807880437641733458599171982811995788235962360194888322298262831144242199851200641 (-3000197940407526192584174259/784346500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2363898765098577199309476468896360403236665391746695245125736345746465550579764717643432262249134014244673260512471447552795740643289571932987078360056113845016199215729995076111238342854267052878500619304744423965339903667831923853390441573503242 (-3021065388167879266249153239/784346500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2120313957829377572785852806697966403162056989039350127906187551194119853085373198375373329010091349188650864006836374763510217735535647527794052260305639842005152179528922668815440541769550911562402302752401099201135822608345452680694615235997825 (-761796922450176063464841801/196086625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1084897539832595878218105290637031164769882254063673919442049069596680144570773203341385054159822940159997198863087614158930742686540447267713367206613370876388672441311182484047780697211056070259613335126682269462620680847940379071808796700430611 (-152395349437246506661249797/39217325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2084105545487722382555227685719151421755352583647543087146233142535549223347933812841988773400401534329499458945491641553764850784344607598681854907728967275807973681087090213757133833569895609887784391072956231419263480555695671454062134994116737 (-431142725471962445946878211/112049500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2358744077378784266685547172150197756937179690442353629663016763452189293531025936353718412188920168322097182729255817127733048479421558782074829502908143090559566586453359189470052984024972181029002577573315046314828959597128154133918781677465729 (-759802327800535109455222119/196086625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1990454975828464216104066458747477168676352933743057004514222804200861797837032399872508051947160292827057920657552664131533917841992940794580283428553772636163714695499237655781223453372274106855396776542033663719372333440438566701009704099266834 (-1513059585393965233407664827/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2134308609401972469401130418348051494418849198481707786188130698543852027383847330826764722079480417293238044187366604490850915889674844136000775423382304728690731958775201162365904334353779586452778005556371287573407990068732239771574582662500627 (-302777218623706372726057719/78434650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1346653441792402817031882560049084731329319003407847804194722940246739530746166621484284401841346609509258866189252303644676292024164226894959103050598607480086988861228511309644017982925945141945425893463550502063016183619575849003683553092337793 (-2954380718953833515822692311/784346500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2088929280897419859182500937120280017762113460344337452419363785857223966895220243395039535912595404683886281110543297393954376069000072978964741242720070003847462003040344729454629637544586907512967115095114408214482589319192068082238794368675969 (-761002460095434254828002881/196086625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1297264761234630642671063401456893665882165174518333387655093182149663292625916034153307128537031985942215047088963581209157207306042064725537983381750205107873170125535274587720938658949480519910444016541754268672162197120467141162968542202568978 (-3042662309344439801750775993/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1151673667103524057223405945035956387756380922810517648166202420498770953832705552757163903187868246036403341812393916761559518042990989623249053889618509334707711068983713744847245245979561909194442139203241188204524499609690518823885909856043283 (-379251674902642192890945561/98043312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1346653441792402817031882560049084731329319003407847804194722940246739530746166621484284401841346609509258866189252303644676299024637398126875679880380513145129414107648494936961839995262406951693530258951829291618433914002687974297167345053368449 (-2954380699310492751210752523/784346500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2252891093401218886005202863207903011594435567542303521930594498689962672900974146193591833720516626218753191107718889564814930564874508282610477729218683221194595323337494534796504944181469901546192628985912189392529413554667917344820778719113500 (-1522797074190763318407003153/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986950934243985678209131602641566939814439523404355335562993258340009813235535692825599137516273139270064560333177758859327790581716166863357402071943620240222541213136139910209302588129823162778367976205389905540836450636787293870273983792578689 (-53911614675054720649349937/14006187500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2054648810322533896010994683308994774473553913547459333666022412018232890166098049807131229786656975702858768570794987990175912713737074163999644662798552523716723062529274549735214824336802957398843103024063736320666841728584637919812245410463873 (-1490696187986260895962200813/392173250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2152074283605674313927122507597877765250752649018440576353129663976497532351840479189929653081088396597628355535878728409798312377507773890421715984455678796871635178287549243776718787084916907397406316156975016973670496159066915606841475995164946 (-94731381296090402362465287/24510828125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1712198967966769974722777046331869054709983843887012020110488543594435450033142061506055377576791748601565249154402325476230915360969145880042268974954537769712312830757220241327187297278616643230947947368072487925067764832088930949994313733411091 (-94624740920290580578257459/24510828125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 732510194076536882696614200134141095214911242604317925309133537423715856342480125753293904135229773350823086261850296146399828431306250740003930822954627300190210490880386508581950598289784639749213672026585584616285460322421349130703258511409419 (-1519634166250401268976080029/392173250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 350922831710955359708764379132679565421938997284708963028684917198588497229965842951916532387372304170212381373140234850118319970026125907744249698818196737758123083333261669976420441793718424210054900685719275254781673275995479279486128717942913 (-149827076320669077849413151/39217325000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (50603/16000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤779) (j : Fin n) :
    Fin 779 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem supportThrough779 : ∀ j : Fin 11,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP20281D6400N128 (20281/13881:ℚ) := by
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
  by_cases h576 : j.val<576
  · let offset : Fin 64 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h640 : j.val<640
  · let offset : Fin 64 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 64 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h779 : j.val<779
  · let offset : Fin 11 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough779 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 779 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3372036570472829234586818036110148975759811908327248298376455285082921486563422946684102404817301932772429443516856020333523455834289443412776873464513548844438488066551578205663952488474757751251501226524917374166799488656471712011769408017912064 (-3046245719597685110652648471/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366307157212171375647817363600048313674408859980123448196003877996730172785022153340009896629520882134035678128689804943730197198895776345151624288771925556639647027063007382970907902508688494690044314650723520631929938447575100802573131128492288 (-608213986822570494492962547/156869300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3372006694642538008955759689924853461029229964979025577507742234236910403846785113071726908974017098284645447802328681599852273687053906267188726117434519609068329055446416627832941627555027239760389564628674943880861764180199878785291487864148224 (-3046218742402598205849348471/784346500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 779 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3372019301357325321148057970165485540594097868758792018468999832326072651127161986989831176247149915849918901996331584897747673220858695642957898379057267501863165933716604358845353092381414562721429718442643941723547249090553544779343696577060992 (-3046230159941323963051848471/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366579295551213716273116530734921561845918769446512614292406259251428866753967699838529390690180642292078826437378852920031208035436790448889872191398785873797187828796481619040947160617671280693467296955698133088571138544694535348326972790919425 (-3041315707637625773104926999/784346500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3371973536898893260173247696195843969030827164693360171403280993700155245899758678866590696498677257959396635718859624599521888725916831237830644501848481457660633582689790122967742326311977181836680234640609160067371338097828479169189349509386368 (-609237765451620907303317453/156869300000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 3355661672170079137965988466631516037104592888195293066817774924095054779878674860454714975842485139783363666540691527648230944082570122596018037776518430032353869269742785403381766495178634106647785990125601552669186507495524341199798501153689858 (-303145294350729490862712453/78434650000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 3377889237812770083979140689575830370200525275703910120715579147819437337395521846674024043868078715578827129047863721132662328316653521751223555979882663111478906904978047612360526961764472052893690966820613923367389580796192022083461998016712962 (-610306594146712144985247453/156869300000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 779 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3372248410165729924256669257150138964286239658925158881276974336539383695865112623058714235878549328841448746373840457328253231947579247146106454518806750255646029172476475106975289622686714911043300066507291015927705055180538604275508365041705090 (-3046437128709187820529259677/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366008034252221717290240674038204132062896607487224880609611549316906055113329212324194926038333598976151823275118919075648443843437157692907282134318264756118265023563194848660784209439473288079036169464599973327889383552185813710485087587049602 (-608159930072996961209487453/156869300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3367433686994288791266275435177994421893174005090689894180714407432525098771272186624496824358949598572654870053085050881876163371212972315690266887730343796819604607228413120098087893783864836523309178398581917480949147238026866693186850383712515 (-380260947889576346464316967/98043312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3362559707053961652591175494248067551666829813526245238996541405335849175354256743235784043588926133180055820334660408982152424373232331129566697134698124213262882008066329704113663746356313354005956828722282597140162444182176877582212209412231298 (-607536910350029944523757453/156869300000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 3347099160230319639173722383357944188600202915680315525116498174923690963143573180167481012538778845682922807225051562422490185015597077031928391714987472088265849249984064661653296001777621990521106783483544103014674589035483755819803482764857603 (-7559294269186192810749/1960866250000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 3361381500159989854151311491944090224572858716230009555846746276116084754320828290611536180064844071135583749312148719762515767385143412947775391948560387106275271310304875525246897578354024846684572280756537646050247289846607872781704403514200194 (-607324027828174081367187453/156869300000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 3375503885884063875719809093543659022829624723219667827553136667016120099477319625930929209039824284582487386488665161247395009551057685242972621535645148226745324163677593835543863650110835245880176173220811155701438405712340266685895521033244932 (-609875614805932237676487453/156869300000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3371701632982234438333443902059476389548075604038127206740126463193556135872666241365434884052065167183560209827297036791671529409706233304441449960242801623381057402488472196105130113246300658827503664418562075135893785894495896109201670906302724 (-30459432019677745355157/7843465000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3335743245134880156286819405967964479024611005500931327892701051989641536470865110546425229578114900938079822856510837275824414552348153492907524592776136178239504800555731785582315678166243415512823499255049382766213208927403038140685511474270337 (-602691790657259142108717453/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084199172856646031502479708969923724950135941346827260595857824213134576378432862763289716235498385381866535509544421113127326008294087965111932456000747931263231494035921144451468306338096711465153889557122341577247161071266345825901064071663879 (-610645024415477297235166707/156869300000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 779 30 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 779 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3300613618550125555129879143585487926999490182208746074789679683595827989429407078424363393132823005318116446080190903253921603724291618191161791342289143560489958948223763701172073791485625591978114316936889645471760969609619720067832008676298882 (-7454308349395451328753/1960866250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290878708182091183811605259511924344555865512778183267198106640871780483610016618792982521655302286675666884439693106041005295006248115282359982311657522826536541069661429766531116698749295232874031349408160475954760194548267502078072089345790081 (-594585804700616550270267453/156869300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313843662452106222984519208984469610797342806374076361587903059517230575444653733603012460246710143852599379116979169168330267364256874664980161912129361169330373745833853621610415824003150390450738642598536498737847127518954399684196050978484353 (-11974700664841562333037/3137386000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2499478877435970114023896130680802442351856185234094112191584277661030392599648827687920146650205887175297682487223860746070262921422576747492774463645713219407359749412136348871146699960334170388476307714455977583048623024972843128853348119838849 (-86783013701381310379799007/22409900000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3355631379588885997914224583084376981695238011970008329621402348302101216032099308409498307879217354816813475522614180324239616285330600066395896473292394524505263977950086470052043936472100959857568136290041727724829435964328244321128395587965188 (-606285121498983772258522359/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280176805486632857242822402399954199825311020559114375901197672940903041640179524712396790855273233614419420892404431730498195924057907032734038632521593940959216714558903326258865883101444604517825549134041518704655999426923564364017557034205313 (-59782612588336678663353/15686930000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3305495881414631130119119904170308278622363698116283519634602744710137525866326382192824114772857454978962537842784653008086931830608175028108302805137258527406100085676190928983217447018146284697834954834721687307591783205707890671782468413018372 (-597226797121810631917827453/156869300000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3360188238139680515428608752519271924299074518693637918896663580364340576225726321712556597474912812329245318265546144922067604282838995890736411908376332900292398246503164572372124922981433906058927880470911561869955119380929082518060649853497604 (-607108429423412460262693629/156869300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294549450127391787348223848535468541662376108537123566232157423031185255059954399113528048542462512914436347025893758717564739006421478043053660373413984241412374029053156822963504673650780609292784854768870303829837553360325054956450956288942209 (-2976245117879373134337639933/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2760152503350071874159012400296199405590090716429732745479520660936357757104069134559963966653128607915689594778905881918556570298114868883333448239477739403724496761820474502559951417038463221134887819352741023502956797841907085897391853947040007 (-762811082412214100204285001/196086625000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3290462868922634993834328965654464655677101751482377484325279549993295401947665010707209556939120140279615322685351751095866242917881802549744633746742090244948943044929763084925529896579954383290105350975442021527434774660644094881427410454589569 (-297255330029953516189422453/78434650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2457327284667834032820806721174446954183622100904391544089018532257364799029338821757356008966550836655081556070368146191863392016297883067122470647434454931988042461243576545564617105896292819937078773714275528074755060512255416608015904055410817 (-379451923574729625275495403/98043312500000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 779 30 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 779 30 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3340608577493989540387687839328665586038861021508376633921207727415591626751139018472644366524269217060616739086122766786821249483385727191819037010256747783037872037992002334073203426190952108572910334448704898512345433717406894199629372735869188 (-603570831799499913191577453/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257873052569659970729804153638645403295535981504085931437067455997708901780347653766844717076993235631478792832887210621944532404841083921400566389178566308346659212137951083716635635989316388325054378900586424941487865007027446489756580224999553 (-58862243696961845705421/15686930000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3282831665014311637435431988993213190483360008593240982038704413001552082307754113120917501462077439383702712179805585719815550867620921586760815892118480749648435322895558134439033238727006322478429466739417530951625375895105547905891286642262145 (-3707074247152074181059/980433125000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3376415867092417539974289902883504907094836517992423084494272233072549627973872861168191730403713487887871084119165517743245556126901084583060013000113216212455214169314945424553008539921246981106859392230773147168723144640524025466396670642180225 (-3050202056815407071097885453/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214681510019308011918986647512472826781068753421131484888528429261017721872100509603211017236097286742826224749270472040995454015394219775048356783159678775791375761436903649648600373435372851928664791749002815996989249961049160862351209737220225 (-1516527346788030926806386813/392173250000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 779 30 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3377971884726033826068413617249986980815236988693979589511550779539123881796372655171912684724523019237160306825106893957716639392165194015960565890389625466896558267613133906133509335021272966306778290643989460123217134137032106643878010293309701 (-610321519256044131138082359/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3288762811758495252192651899890723799131874654697099249159908439054659212410923748938274966520035700665683947550564119882196002498293971046499657488471495006530192647929925528706395915898033319412358176685919067297793730907483465242271091817173253 (-29710175023745482102443/7843465000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3376014015035110901992647514480452208747176523195808159203069115454722964432692585176673213860975505293078444210932561867110393169139609968633582714148230215742156218049788178488748039705966974935434451006025802744364736830332759464436862193488144 (-190614939448398575232665391/49021656250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343875383627473317969212738890739724813776942822497090194672323085948547215458287739039020540792739496195405236730228870389244082125349412922886812950212276637986671964339508456366892692288569499641285898435355030391633636903037682554265045401729 (-755201356739967372219085431/196086625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1292040944958959631676440086399761980667185979983177308575663139923014781223604454269681865335758659661585675991616139889995951661013352224276079650471661322827136085144535060706996294380494806705980567416383067292739171420954187094166542917554449 (-1520131138375719689424676839/392173250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2921531085387482679821877569944111414539586549713649178011217789554952012122945425003389132415050684160344459257269492513832621032966978250018542331946878101436992608759313647370858472709268511733993533065014470825477129974338136060160732133576965 (-43393709412513419233633221/11204950000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3373853578358858190912512942210622472730898139854815919162666176588521411175565871509612160208348460455881658995041714280253698881044340898288429387780142377042214159143217059064859239632464022501108371078037558176462324361757782580476503964442892 (-761971805893346356089836349/196086625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302882488601706696853376111546345501805788498189050529729496549765246886628802742246978981485718471822271112008560411920214817285806927505790522520056444381275908984588429951186225866723504001016692719993401883306243536621206119945214224387457153 (-3053044033794040342415252037/784346500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1822722192787420167440574116795228217555653858615721673003217141023338591580437924588177745397018194377571035300522075969435525656958103227829348264739838412754250779370490481382103234997928377826986787691209051805872857968087357547948408865702162 (-380051796996594395362007709/98043312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1513519695520349031800701455247788181951221655888213888637185315485364488985890936647393271083530876583372118598813128566203854671240660564618955880599474623920875412524477332784462969455154091050569116285222298743037766994017701429432869973717267 (-758958786138810522042464961/196086625000000000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3333816423386160024208624788837841403269312486047466599924869025447985449185584823856059188845260680064401335465344943804385080013729956675203860165873621155579554156843165824853553149710868977178008546961710573861133012232031840687608801456132364 (-602343657194713999661785533/156869300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2865816438699692708175440421231008077497392961934716525057379120817172905233037950913418378069557639644698367509194491557686382917789342065253883906192876949841494536202884578624277762182411967600450087671515156623837752513904099593069164160594049 (-596042658338155991754477453/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2846151161790561091708072488890038294273402372356524616439767729556292121664859361114991008541852644133069863039210206456559545169503885199632475260879597455102864314863417086916184659271442664761157776288265663279636150011764902533799513575780481 (-85011905513122790645703/21884667968750000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2636559397208486324271440787837396409115539919684322655709309964024628226998168095457635416081643295569466395490606609260461638308977760190382152841311091250221147519551697638399166070914691711295958412805366480183160461966955144327531665947611397 (-303119411937392986831576953/78434650000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3348638742250236800745569199559783587674986264261818547057246868942717252664530257162963021395065630893249955364798822971815116152422303006727403659998652240188249487954016751155175700241434694087677501493723087188808543389971794600525497260597509 (-3025108498857830176638568497/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2580732826856563031647541276436767060515965454512951100614066813338439920505304744415758520243048932296734352459204064998125490173795171109496724211814378121082576522320455526215644452387879882005268413092197610782346451692569182350918457909715205 (-305324663437938169202247219/78434650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3360045657237315337423833994356424779558833253064286138323651850931748546536271266427489472800969934153111855588105137760983408454006004275213016955395220506922065910539436768660026900667566323228003392922608388054790462655482213781369304102080773 (-1517706687057277496846497119/392173250000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3345460808246615799489439593726940595243022622392875663121807126059567054650392149017825955638150667450466961836774453813452208978894955070466723362236711665120913130258954209483910715167610708909830583655337150416628401650997114756408109282033932 (-1511118848976097035316531353/392173250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2749211177261382857328123377515061128335121462364588316929094600950714320166097923895279355050437513933871415043472641588282796947437876733381072293141895074737809002472396316292463596526850841959468479683344554891607469504861925796266890593071370 (-606534640586584597600015461/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2055200744798442630025175343410375920412461111238292538126039199239894162507353892931712094495629812482466111508514235802757707651646358737966783098925682160890955295178789159780451465971438712461207283286645253001068175385924593492423433246781707 (-3040213685634034213156402899/784346500000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3284274091980187151546552491753246041787279599563032365263751784368379785761350476125602918464542021069207288908491035704130427913225784948902246260007063687640245803593800785452926388710412891974025582172793730444640993453262495402421848838029580 (-1483481277808556454378623739/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3372771510688603785257761022359493050667328114330249220384431355903038129516124998047680399133480685383585772269890002684976635072134206266731769892385531629555771155139583957759863107458579532593318999201614864488836231789142901031553732007903500 (-609381945478709835217301121/156869300000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3344966854239955271510687569235413893231128698359069579142461742512003069256846163498094570689146974500453926245116459933056975230729480214023453637898602844457181527009744394359513489658810926409472811492659497559561879402068937285783846559056003 (-302179144233389984579367453/78434650000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3342792768971659996550906040398075445399317302945456616445672122652346097874231503167562215680971953468120880774889040657959815212751498953780902679455900619005497358242383085080738722737932628539213240861418155542772958558065092811511109023441027 (-120793094858951269176086211/31373860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378261031711265876596484926752565543943162063023598505323459497250356537245017321553029055636414882341806263395191817750705318375996335840314869126282415539470426805193195520143261196404642794057341754874944406595068386897508354621902518854410517 (-3051868807795623449272302369/784346500000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2927547874442039275274773843858027242511537295660042123826807216735894034068473375521965144900036536247834945914452861600463520460029571443602992897215135319513258352433332023041497042189159118830590939984009942906147928548466346910799911698026774 (-3039877944960726011389341009/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1862104163248224603691310831508854471495062037264919576726477107412829417333937195011265906390954571170992618747958441749972019662173023877745004800595912415175884981777366712242428527820524248234728405222552275750552841897611153075655741058044183 (-762274735696675103329761357/196086625000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2413086076829862763066412742363845007644596869085381604441827568889748601896809385730121627983826525566948584661268089716675224942006304577531940834272208251157088496690748687715719482690853356237787448267780688551119771355951905289585962304549142 (-190559292154207513398551499/49021656250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1790793369412035992559994937406458490723856233383961352779438146905434476101295101677662942573895362215992668940258108968106333188442626476446160371944768048661526995038412953883585958806712129983402340061117539262958860151206517642822422439420183 (-3026664916868287904696450133/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115763231656837544981092744132390972817393506603171071715731570213546968612938573540732199322264340414648257694486351036248934470504619276946252301158945815427974562775131512316295586196470481242244202996955547357038730762199647112975004408647959 (-754338791511939921712375869/196086625000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2747223952678796433604088227626743810137305628627740155592966157410634195850159378727885143704107876084531030080421368047042230958658659269380661602774259646406143644963126675101898348345478910239165216341259352762894045777039805780172877765558552 (-98239566148482795809969331/25301500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1907277460525573544904553003132221740277386712972712866330604683453304290670616996296686026719123404996657529166584197815629866159659161612313558706342156619585443218682707105823583226384687135097146670977152427260498650342326631784235463822266648 (-152373409185418410078995751/39217325000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1572408134749670152268861726401165077299153414973682105516298706110392714079828868205149884376214251194394493843675339538485607219252821883089561506976592486191916881180740430960483348727499387090111929963713245140237206234181112784812230691508505 (-3046775348097532883544016341/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 873753951172857289131886217654140998712138078360125775638626923856749215363285720159095981579887168958333547530755714740965485542261928213980648277214211616973571859312264712613371212516126331698107302427634369991865848034537288486975525409272089 (-1516528911540961918384673403/392173250000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3083620696557662052087011842582938483406867037035739767072316896404678977632010693046065406207507087793491383979269637519580747125076855319720986047873598584468984574743558681742554131097359516809647856612684130547991230934147448094332636722917507 (-602590204807441125679707453/156869300000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2925280463018614509990486920664651782656044936558903117312876552445575051195343983713862001572905113393237212329608658281398721215577709161990404816245927328260707349300893787682113734455479425518495069487763936006070857536997666147529496694231171 (-603358892688373681809/156869300000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2687399621158116244161005558688141843816673257084580956035840189254299219899250503479664373869767415688109278538436313600377096369027711230835467089541955890881085092202464732865875061822364993459576239989219031641620669530481762701905729896218755 (-1516323504282500305812721101/392173250000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2215298442938387960631625826159376339187213858193553530481097369706273010573224956899007116226176284989993348320274113352981019245555514497103267776821349115324582286244387886645298767281968596780844322921854909926386973277748533435109109712015636 (-3391932073740627332314233/875386718750000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2385395349659063672679364364316565958349802464608420507734119693754100467104418899791983252586441700878017866227755527041009248152037377944662980858568851655577693877831445529240297789181062709255357900848469424404104978415069648024654901290193176 (-120048362578062784353543789/31373860000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1598245492518235989696610295968686710556519024083946155796688777837572572010941400412596176400946335225034716798345794870539802685989526380849809470786966377618977146631681305053192017373311057768053934469712567065493321243929765098373852864434457 (-757806983075123080799820207/196086625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1606743538302834091634931147779476187209312683779986165677731146710519295121764226493491285409186460543428986553537333061958419287267100757188122837759553818374592930298729164728956966838697398312756213395770098930309424754041483794774079064494357 (-1479341050732304608875928899/392173250000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 2886223245698236484275417903546297871319655154961155159069298691820756104453076967373826736222471359166584337479806200991847877908969494318510405912320387125717733848977186594450412093765479572174379342533857359638037696617271743535891541444866309 (-610583432707985235076625073/156869300000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2642268363628012537499955589979581718153631298225798825668232892828597987598351956714579126538908815309023645028043888480913951779905992444263169588392572846025117960501014271391843502294442100932948206159346408656212699851984758503736383561335056 (-122108071769698794858428967/31373860000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2148615485541000567287057955459475648220349237191770121997142243816706737432551299710759164038067142559543803602024476817679410414278177096839973561862288721667164480589010865368054566956833973452704418491290556363075591878066569583057758932119824 (-762721101292421367993104379/196086625000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2572689326071450651425451076253991878940827358618324893716597761769148150720320531937807880143018274574758955351736776575914055887893253520630936684860442422126958815869689558068385064481681282214793326298818450938394097517825132229245816458936592 (-1514054116852743087450919767/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2081279948324857395421546572633993680421831191086915475047859981398153621867115864390335702528510467905762193672546934060205017701153570535216362463163858679101768510775877267549707363195016249629556883608010671381913232358474757670342615153312016 (-15184293246758002777294581/3921732500000000000000000:ℚ) true))))

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 779 30 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1881877092124743560246664787499617340751852996684379634596704996843437428986558529282339464294319967413789235047757256583632877131008248321871293737855157607817099725880571055316874657331753493265436527662509715095679616858188774134986764202782993 (-3043540819167938532990857433/784346500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2135827484111442835019477905419265333888561667148032912350514619118308553117512303796367768474618525519718590290862447094581697403976438708652831889349752626162143059044531013170707591172862681540274336934357053530661410340779658582337690217324817 (-758569834718718634835987823/196086625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1409217441649329707392849774299147114902034456145716821355963640679049037522789847697629422488248446833627057171641316758419234749108474362224125466194283154459237384268338588301432889003287836912995001948486481731059388103299570456165146897932561 (-1514905418237271826251703467/392173250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2120535278605300088735798001942801487751495234246747120086666560305858770122366407804063984132182053999436178823023721721257948006809233319387110128486230764798886877876061280957474974549110259710668650281493547523545039737491125393372261539627281 (-1517136832602005554642082187/392173250000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 2491859264412110317583538191226047224533922030286866802125022376354505317625789253266902851365217889702475173297419010057480656797979651120498449480322243587932220153701468779518204912144148613740748968280626923215782919974779107023420513589383429 (-189832765762807718559711327/49021656250000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 779 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2661481153245237643785492028508215930856188085446056253696224014949407419142109448474583265399974851125863409055474261022870897504929517155105187521508662074634422846093625080241579724845454294840568642514139835361900183616975618746675560038756628 (-3052824553898327334431093727/784346500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2226956241968503767173108208256117130171047806009778672784026076573476532150654195864510050835662703921947516127398865073423406341971209484681943505096314375762104643354045940183595312991716696699800646638253788954273993730947657287795287884693633 (-187983331097514553074623421/49021656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563076326691649227427689864463413816728995468931527365007343900931948535721520620767461234878250368322856463237232306790950009510383323330402859648775790514851533955649050447536904632501482774723406494481705058973069311058553730464964335797035287 (-94591890306677616863182803/24510828125000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2711432473567715411407559052889356049720080221286856792957049054513751613088429276812326700997902915045693620434703076816220260073066472035833811397341013684316089857744215991664690528438605637552750261891998776682161247898042513161451370480193816 (-43444993299536351318482137/11204950000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1908916932527326180760467677120752841678283892393640103908547620542504638999142908309643227580323319681154055039754216463543333203033512512330648055004890154383540638489287896413877087093609070161594421716460841172461065547579573152901888908927257 (-189797941488847748868726933/49021656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1554808718108956882381532641566614177016945285012926176370242217906718225735682573316994697758979208647948931071963811323858740261172115494145398991568486558803445478691418850633437968846711897816963882611111281295752598559856865258470894929314073 (-216578586022939195765339947/56024750000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 779 30 4 :=
  .leaf (decodeClippedLeaf 16 1441617375872556178127902665748942134987279995943471017917253131294106031286707407717603937138006812505279871131870174685625434605038813054726652387095763545643197675194660429147121754153921675764176790013344438973546737551573902045850453223133445 (-3017565294071072454980873733/784346500000000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree57 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree52 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3358823144513067803793411021646505326795650901835749428679864824266261493221198895955022203657155326142991827860610042523574684870800798735140036846388641924279384446976512623611097115295602500304121743150214434966897647452412825128781259409514780 (-7585772416591430485203/1960866250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1999563796106954406240336151936138960555416479861669158983617844480087551045650098684126802498677089846819990626338121371698940970946854037899502258421643430918731036417008881446941863214413088702429348457908914371240407268376158397553379785240705 (-75281381874339197467564659/19608662500000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 779 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3361675674202977752828726159884802740513874998907583849006993355300764674801868592611080526685931474156815367147515863572106596805716862045199665029044308835855752915259842688190506065613168069982799607716389309405029823303942694308774417826197633 (-3796107440653302425859/980433125000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2306171003178410078200424837192303407349074169410789377284260422735171405374769514800401015347700727333749550181744531223948596315605110907980910317665756094900622641449006436687336976097600299822107730354733822333038727268083524256508540568727836 (-1512759034507859317471805991/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1891207728070852639723542049078159577752477306020679180598548305070633327138708375336884574509536786107292735907301732154201270500884354826535181810037506810678140038978743869457742828037333626310778469888496333475817053125703705874639852610109569 (-1500467219344772616264026211/392173250000000000000000000:ℚ) true)))

private theorem packedTree68OK : packedTree68.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2055116587163159113526844330057664971139936512815611431916639249046388350785936715077695735066348173418326500898884693257091473884468718736129576231884423466239387976091062137006422033370478707954783344173883372738106935662792728709316787892601106 (-605877787633784315640678027/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1540610822330815733192236455421068579743327444339884919545062838280452496660580971210183802833805144698477335935431333426722253921989816670889321715409816269097044870012857846640305506800856571890987106199107603705961338259925189041785756517175571 (-302890540731199568460681531/78434650000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1797146346209893899331972189007746614554365376598304724721622844829018444553069240416713927091131964907116512218431898611408488399177325285913148169743573842878072446072115932543774088373417193952103097459457225522479761041313878481734501585113362 (-95402534470955249341879689/24510828125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2562350830162584478327400362567585074764063574721630864646122293849568790943782269842187772094301724623577618273420552989014443642305072002506661111001952690517704054360659778601950933965132020546810817872863369100467766615842167505966112662036755 (-3030106589740361841712226319/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1165376020012190385897655275609666391482098538251742191920470853996261718621264379310250641008817370279640762233654995117863855118209453642270113243270116569229113146017713521856111106913397202232762968658394133588761478364579676087414773874213139 (-605050952709054996258563541/156869300000000000000000000:ℚ) true)))

private theorem packedTree71OK : packedTree71.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree69 packedTree72

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2239960302693844910716473884124517352711919612037811715557761715270655013233493119518941947526475117851439262466048875859858138140624162261204667556175425836398616599447465192886051026704532895613383985927064196093571237705672505796289916353683740 (-607081184121927539350503483/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1540753377186249782538063198927586716771535724552591801875054362043845763942004753018581265675792786948319345080933970427402737660596642809959928958130238089343387234476812272726004740224784711922920731964265673629173759268284378722858378966741276 (-1517763960460321821963738849/392173250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1079120773250692211482287463472796490748733695202015837941463971016971345629657726754995972858826905050051366017820384314033045704766684599347112751531852397668004135560241240360829237052401847494588720584145634056168022109410376713533346366943362 (-5399232154624222989958323/1400618750000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2325392674799235426134025003438417104229722224422610152302070812113278508230608664522081562549704365206959261844520694128535613854274593685783829045937637110339207129448867546719106820737809256012141246138675697600154983114834506317445062278189340 (-189762019199844332036434113/49021656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1644486349325061552874672645944721751119601994012124944806565810638379113782952564008664582132116048315913320912022957567002556756734471107583751591383938873749604015386775721677802141496030536295353593255979168115867126744666184953736301781000476 (-3033395395779416082131754039/784346500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 984398789116113285418268670014149628962823018675580256601479417830905680338226330273232483350108741635491180631416372474885640034606509008955441947358688542631945960428541428244061280899193712406279959710148010905852283112830613421678552145694849 (-37922421848841478404331089/9804331250000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1027864397478429169642653222108760099338961510510597208650853877883558528657170701206449507961698382034377059402100947549972372341673717916653902158616371722684239113632035550375631517830576017505440400800294115687645079349306493053608847676756242 (-3050854066940103612407932821/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 898990822985424604113376587940608146218145042052584437938933097973316111673940170317239642982643779647131844894905973951269249947041320716557961937478949135390434475685124879949659149371919708051911275423903707861912215637603860779834723773456659 (-605991289057034216024403237/156869300000000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1182497735931423292804961258261403498559312860375439997750023971230311829928912295762000658153225750144621328690411381290881204012178685766436190927147130385494086926495579432785293408011873174841399426753530028918112908175818050217920479375110418 (-3047142110882253294259547073/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1198164887014758802352143329430489730230735032998238986159206541376354569277508410628831274908649332181072950710876472925563296195299027174094356176278713825532154828685462556634137210589295281302606258345990295738054573232479366009836221624254738 (-1515125353744701109626190839/392173250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 785390101128548814527512993421361552792862307266147891563246232782793136335215385850791957287658758941605299378088268736255864725584336543623071020895581434587243901467051610180516971335118366349209197007193518909044393698214594205651677817409811 (-304986608555030921993757489/78434650000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree76 packedTree79

private theorem packedTree80OK : packedTree80.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree73 packedTree80

private theorem packedTree81OK : packedTree81.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2890985640584539181734774068093945370272425748551402673405115319588099207097455487536706449773892050098959995969228396060031959245504825746515548813685687205785437736225467662056763944337949385943976788831882887694939073931234011866452009335886090 (-3038476844735728689776642709/784346500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3342391932744677484889671370594675633381854406068189505067073878571562529376188348189337321744011978156349542282966213171314066527536663226884672896462340065110220155892796389130699748516635561610295700635655024780665078974719879066195888955388033 (-377433162591500707813389771/98043312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2793385236110260337536712054633261617319701480956752107308312390291823796622011551149178156494363335583680999294752414394586517150899380933523491679017415876503937194107762286467667651921171434927616656533747412622819786897672901402398302386516234 (-121562790291132999640285623/31373860000000000000000000:ℚ) true)))

private theorem packedTree82OK : packedTree82.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2550065638696355895031841127794504604196759194666977735523703210228773669629084488700601050616749565568173006933944080646943819417433020029217391040033078584120149939038277065282028893994518950384310877107377392447018217437639444195003591713898763 (-23501567071411526934883917/6127707031250000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2318249486197218949939088444096694419530460729591123774280061148180496326120581376487369421677493539226826402375005567968677440412183334714269052873421915679317491263366981781925425245845790648334349226074026507932883785838867520891797029716304146 (-605370476275653458185613613/156869300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2267788739990841703133187263982736257638079669175514900463041458319952603390121271041700174555953342741622546239009983484949649833570901480013180409133972444810288009353585064373462185801518746440882121496252492310058955141761575137484785586430227 (-43337417785317043757070357/11204950000000000000000000:ℚ) true)))

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree82 packedTree83

private theorem packedTree84OK : packedTree84.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2035946592654188733122421569483607551313590624748543349219857074310864284559090989694718062913668215832880359049606114294954514023875872184281884687682835412347915125118804089541176246688828986654180439511433109748583162025711565971552247708172572 (-3043582449966546455574930609/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1402744648967131683770248829113464453576692186591586380081480887030360581853838701919741223569831858502205814311920681759941159161679214478832142874767973429058930092575093184208192773226022100577586793884034501526352984136799000230232423560839298 (-14907323439417320066931/3921732500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1508599768793069825032768452504844856315679858590456828068194415904323992192067415122375505444398754483389396115953839534455556697424982921988557050541375250955766916240253306781877858742208904694397948109787276493269329649820671035992377936269579 (-377637530942406932440408761/98043312500000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2670542047169991738782490519820720690621008428248749749366778978754441481360026436004544520656903862295330261714390392473411298467372491140949288923870446854883195227915610248183464790352129708904672271634003662782183658877870204058171120999792924 (-47292102019778146032778917/12255414062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705976824905226512705966073837554201441440304511915576457518741152785662624314518275772496802637857565109878124187884579072151110002108543503238114234787677754072309068945971999690304581298846265352797691759634285595065335102729879471711793008924 (-758034346087898467312775601/196086625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1531941205409228392295960786876749725883559105659315726586267834974857636441012519592019159586633964301201549844393862952602873794338650069403428892462112976399943685113825576267035502490370128281557941105478054176942968087989747879119004991881345 (-15151140539545644525241089/3921732500000000000000000:ℚ) true))

private theorem packedTree86OK : packedTree86.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 779 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1445766052961719475668043990145742149845281608572523091917933500587957863859598745053627018510446738088968748546285564480091033029307614305819246608609385618520134855319785159901997259362752212908278149659808741331002294488932497823229945227960594 (-1524285067316639880284847537/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1083574954797993338856524055492795190247650969304437144492503049078227587537979192243096299837975673498251316585178462533481620674261495961110895096192038480325543095057084795798571217305042022546451845307169212671876710606397773202090383784935699 (-380415970625327577010414251/98043312500000000000000000:ℚ) true))

private theorem packedTree87OK : packedTree87.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree86 packedTree87

private theorem packedTree88OK : packedTree88.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree85 packedTree88

private theorem packedTree89OK : packedTree89.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree84 packedTree89

private theorem packedTree90OK : packedTree90.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree81 packedTree90

private theorem packedTree91OK : packedTree91.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2837007907468787938409126236180946873844813254862966724968783098567911932726742649282597214050764725159702037169678402247297420801778028442487731663579929571316101770046138062488924890564869782129287630407182449121542143905935369264991063693578524 (-3019307395396256459236723227/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2756778696422485653343744328442790113552144893265428120141574842361393163001050671723504950244050387500850799236521704948979609795775307941409090983848788000087431771807880437641733458599171982811995788235962360194888322298262831144242199851200641 (-3000197940407526192584174259/784346500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2363898765098577199309476468896360403236665391746695245125736345746465550579764717643432262249134014244673260512471447552795740643289571932987078360056113845016199215729995076111238342854267052878500619304744423965339903667831923853390441573503242 (-3021065388167879266249153239/784346500000000000000000000:ℚ) true))

private theorem packedTree92OK : packedTree92.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree93 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2120313957829377572785852806697966403162056989039350127906187551194119853085373198375373329010091349188650864006836374763510217735535647527794052260305639842005152179528922668815440541769550911562402302752401099201135822608345452680694615235997825 (-761796922450176063464841801/196086625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1084897539832595878218105290637031164769882254063673919442049069596680144570773203341385054159822940159997198863087614158930742686540447267713367206613370876388672441311182484047780697211056070259613335126682269462620680847940379071808796700430611 (-152395349437246506661249797/39217325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2084105545487722382555227685719151421755352583647543087146233142535549223347933812841988773400401534329499458945491641553764850784344607598681854907728967275807973681087090213757133833569895609887784391072956231419263480555695671454062134994116737 (-431142725471962445946878211/112049500000000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree92 packedTree93

private theorem packedTree94OK : packedTree94.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2358744077378784266685547172150197756937179690442353629663016763452189293531025936353718412188920168322097182729255817127733048479421558782074829502908143090559566586453359189470052984024972181029002577573315046314828959597128154133918781677465729 (-759802327800535109455222119/196086625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1990454975828464216104066458747477168676352933743057004514222804200861797837032399872508051947160292827057920657552664131533917841992940794580283428553772636163714695499237655781223453372274106855396776542033663719372333440438566701009704099266834 (-1513059585393965233407664827/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2134308609401972469401130418348051494418849198481707786188130698543852027383847330826764722079480417293238044187366604490850915889674844136000775423382304728690731958775201162365904334353779586452778005556371287573407990068732239771574582662500627 (-302777218623706372726057719/78434650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1346653441792402817031882560049084731329319003407847804194722940246739530746166621484284401841346609509258866189252303644676292024164226894959103050598607480086988861228511309644017982925945141945425893463550502063016183619575849003683553092337793 (-2954380718953833515822692311/784346500000000000000000000:ℚ) true)))

private theorem packedTree95OK : packedTree95.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 779 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2088929280897419859182500937120280017762113460344337452419363785857223966895220243395039535912595404683886281110543297393954376069000072978964741242720070003847462003040344729454629637544586907512967115095114408214482589319192068082238794368675969 (-761002460095434254828002881/196086625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1297264761234630642671063401456893665882165174518333387655093182149663292625916034153307128537031985942215047088963581209157207306042064725537983381750205107873170125535274587720938658949480519910444016541754268672162197120467141162968542202568978 (-3042662309344439801750775993/784346500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1151673667103524057223405945035956387756380922810517648166202420498770953832705552757163903187868246036403341812393916761559518042990989623249053889618509334707711068983713744847245245979561909194442139203241188204524499609690518823885909856043283 (-379251674902642192890945561/98043312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1346653441792402817031882560049084731329319003407847804194722940246739530746166621484284401841346609509258866189252303644676299024637398126875679880380513145129414107648494936961839995262406951693530258951829291618433914002687974297167345053368449 (-2954380699310492751210752523/784346500000000000000000000:ℚ) true)))

private theorem packedTree97OK : packedTree97.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree98 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2252891093401218886005202863207903011594435567542303521930594498689962672900974146193591833720516626218753191107718889564814930564874508282610477729218683221194595323337494534796504944181469901546192628985912189392529413554667917344820778719113500 (-1522797074190763318407003153/392173250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986950934243985678209131602641566939814439523404355335562993258340009813235535692825599137516273139270064560333177758859327790581716166863357402071943620240222541213136139910209302588129823162778367976205389905540836450636787293870273983792578689 (-53911614675054720649349937/14006187500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2054648810322533896010994683308994774473553913547459333666022412018232890166098049807131229786656975702858768570794987990175912713737074163999644662798552523716723062529274549735214824336802957398843103024063736320666841728584637919812245410463873 (-1490696187986260895962200813/392173250000000000000000000:ℚ) true))

private theorem packedTree98OK : packedTree98.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree99 : ClippedChartTree 779 30 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2152074283605674313927122507597877765250752649018440576353129663976497532351840479189929653081088396597628355535878728409798312377507773890421715984455678796871635178287549243776718787084916907397406316156975016973670496159066915606841475995164946 (-94731381296090402362465287/24510828125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1712198967966769974722777046331869054709983843887012020110488543594435450033142061506055377576791748601565249154402325476230915360969145880042268974954537769712312830757220241327187297278616643230947947368072487925067764832088930949994313733411091 (-94624740920290580578257459/24510828125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 732510194076536882696614200134141095214911242604317925309133537423715856342480125753293904135229773350823086261850296146399828431306250740003930822954627300190210490880386508581950598289784639749213672026585584616285460322421349130703258511409419 (-1519634166250401268976080029/392173250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 350922831710955359708764379132679565421938997284708963028684917198588497229965842951916532387372304170212381373140234850118319970026125907744249698818196737758123083333261669976420441793718424210054900685719275254781673275995479279486128717942913 (-149827076320669077849413151/39217325000000000000000000:ℚ) true))

private theorem packedTree99OK : packedTree99.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree100 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree98 packedTree99

private theorem packedTree100OK : packedTree100.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree98OK,packedTree99OK⟩

private def packedTree101 : ClippedChartTree 779 30 4 :=
  .split 1 true packedTree97 packedTree100

private theorem packedTree101OK : packedTree101.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree97OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 779 30 4 :=
  .split 1 false packedTree96 packedTree101

private theorem packedTree102OK : packedTree102.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree96OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 779 30 4 :=
  .split 2 true packedTree91 packedTree102

private theorem packedTree103OK : packedTree103.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree91OK,packedTree102OK⟩

private def packedTree104 : ClippedChartTree 779 30 4 :=
  .split 0 true packedTree66 packedTree103

private theorem packedTree104OK : packedTree104.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree103OK⟩

private def packedTree105 : ClippedChartTree 779 30 4 :=
  .split 2 false packedTree41 packedTree104

private theorem packedTree105OK : packedTree105.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree104OK⟩

private def packedTree106 : ClippedChartTree 779 30 4 :=
  .split 0 false packedTree28 packedTree105

private theorem packedTree106OK : packedTree106.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree105OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree106 from rfl]
  exact packedTree106OK

private theorem numeric310Signed330TailsG0S11Grouped4Support16 (p : ℝ) (hL : (50603/16000 : ℝ)≤p) (hU : p≤(20281/6400 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(50603/16000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (50603/16000:ℚ) (20281/6400:ℚ) (20281/13881:ℚ) supportGrid310SharedP20281D6400N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP20281D6400N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S11Grouped4Support16 (p K : ℝ) (hL : (50603/16000 : ℝ)≤p) (hU : p≤(20281/6400 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1844463958317/784346500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((180209840917/156869300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(3112588552699/2500000000000 : ℝ) := by
    change (1:ℝ)+(((612588552699/2500000000000:ℚ):ℚ):ℝ)=(3112588552699/2500000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(3538339049439/2500000000000 : ℝ) := by
    change (1:ℝ)+(((612588552699/2500000000000:ℚ):ℚ):ℝ)+(((21287524837/125000000000:ℚ):ℚ):ℝ)=(3538339049439/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (50603/16000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3112588552699/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(50603/16000:ℚ)) ⟨3112588552699, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3538339049439/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(50603/16000:ℚ)) ⟨3538339049439, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S11Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 0 (by decide +kernel) (small 0)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 1 (by decide +kernel) (small 1)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 2 (by decide +kernel) (small 2)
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

theorem solution :
  (∀ (p K : ℝ) (hL : (50603/16000 : ℝ)≤p) (hU : p≤(20281/6400 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((180209840917/156869300000:ℚ):ℝ) ((1844463958317/784346500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S11Grouped4Support16

#print axioms solution
