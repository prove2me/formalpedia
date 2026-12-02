-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G0S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:47:00.989395+00:00
-- url     : https://prove2.me/submissions/5ade93fb-5ec3-4685-ad4e-fb0df94392d2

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

private def supportWords : Array ℕ := #[484525419665198053032012973937669536427742698835294190453474615589758249613231353087204883487972108855622345079998673329887136043767097813895832164496618013293375199296731894994303295912865250617895634870678604389742297363041331465625084232291867454604701447127207272600885351253586585708010235967061269304310482782080504909418720927164696322412410630683683133894108448096439847972565486365926201731578624891779112,
  1001584855833153542066847869959170019330482710207680123543503412035830933186249309546098481392724559653960724495149718470833634933292661563811357038841285141854532297015501367429558148344198117504799478860074838964402577358381454544507531265981635447597117373423140128104225954636471038162548716157014647609869123400714827993032962804212179044306561736554037703439397376742917630947271603811113120481757923099353672,
  556819078130289635595950148947842762040078534980257797788089830489025475020935619170900381601250083196519950308902801804445279754538369731632924475496426406549790199529049860465254041231399336522947350385603903429890140377310221218751852067860708634366867287501906016885658710033100201847126829938747564210701829955656175578896147346066071839946342581556037421366945772186831629161605822528314482611536800337512508,
  871178170930189531738611129810710115808642385178281789147519282295380840650126586838962895273422123117867410579895811212429084668876876492686744971058167087793585127579399292950913358011002376147722444686970815575214943240630172127949946466490362380899920005497148203276073362597462148783556276868758890789897921755101871895090724434580065629161040624345754437625551484836054171097665817457413754340901920529746604,
  1054621567529765343868792768458231281477983814432221099043638223625526611012292275868551311981039784699108573441843861326511099350523693496446415118014101827273130016869863126962983661983369931420784021825120140591247225655106281521517088067812362344154809621442036617522784013151513619622971575093001369081512399249688163481004166317223575319549799556274170556695497767828733825577698715758970902182687827112157037,
  1077389611083568855125470447234296506292915024438596658040626722280662141304920540097697040530530093176572532404280424196269877923739076959280545894654713586793154277069318563802941111750500677601709616067891169223066482575027673995254019997671217834660274704755937249284342140039245876964864784902346011038611007089328656503549692812991950587354947755791277104509211981141116762900979617355023449507134496819783788,
  1086819402306327571246041371465589639453747963200966252322161532937062724962868419169287364010533990518276786158162325356345577327169386265719289536468935007786364441067588390070509517247426512654532980712695833390187056305584061392527165179408458769632199887466296091561547095717419509712826349246046159502662828361045948079612055115417833871199737530414643089670578621133879819974416528908211703811033976026629369,
  614872800174806656280105407176164045175153988093415782627051740407749409198738663444248178511382146693849157193759250349484081814983927744313378480386937926806040364763388036261657608458536701459914937714600964334284751156913313647458370911033287474599269442135505585724306015901801276593817056468729152660875923041080382093597549497396995416880830617799508006753001275271571481493631788379620543882017654495952723,
  1057502038396162089454621127685314121581309863593553365127828752009268215865225282147858599295686461771352245692239312801990132059728532890692500363815872018018451699948742806551877874159439711659470886391052281706047176383522896086298622546881592716447774947340695735758957375757632873966375144003870404757590986058396810882212128167642410161237991603256438283357177122371673109263165182176020493227041977256555800,
  761885985683520047033936179973178999368187745784901322411845049973025322727301896640458512281749723732379963218745919627718772717195015479198428411959951567540583725031425215658446768225693235240951725477065601081067303648786247246218350431811509530858954811682551082987811462732448480685656418312806645090192622395293304693267540676787528834421644994805968972165601679482850414381500470376443321418788675173145784,
  731789191967579130933858032597579505106389511205967708679777782240691852413049488022346599545129781900140702562229980134943637291137700503311526584819344634304735977336328173648576987722082310733346701910164625348294968279392457542268381021450215201567083115081847098367236688198066099109326420662103625075110803130100064509014207801855745322646399912400087285327674826473191909028550802196026142513994191137767609,
  613642211555287999011573569002219068652940536012412957828915626920049831503852188978330979509183784943635887863155759781366227038015334541089896831369688699755687734489055013137172389709059386997283536918431161237877689250656829859247329674614287656965905006384326613997005907409248894865779493604772843873331169132437356508583289267273546379006681432588876472527703608961758232893916991530922806012267264823028337,
  1081906349047156592056383243607122108905023403568029987554537316248244170860860141813104961539270649289781282516176201054342594897505310149940248371884004675347437340505821891054899911395765119094732684305261196050317989894579562380576305211367321319772748265862426534243729645476588527761505516232563569986080994982179807739605277985045918298996065852611706004782549041338416534411488260591504718829479767055743577,
  1123074042667198075251250833723584564138524684084893951059085949227662934275285215993283215441325986439168029747046796977947208886400378580709298709171478986602930274214273216258167202130668451221058318759234275649909339191441036597602170835154157082008689007648540624507120356127235742837100554930256970322428373117981058703467895975723414942438480140691088595808224355800882210068208470803377286396665335310990303,
  1077745999933226007552486826636630659711926802466589748983092466624844179075619772123119902646884090813921792834799685265899274939230391040552996106095762855415889764579348951446280612315181047967107462617601775861634589526507575845688452212635401754056999063844095116900220811150130250617458811162785381955140667296616433831520822161692220505380315467882023122913815391831234067061411624650980055423009056467305702,
  695038542476489123608625231554565445152676373652411717031972716711452988547504056588108383630022628560287389799039200376083567419661074079253396171070523085218321534920619105052715148534546103480201430246139527302536928540321300996533467863966472628233916156752568487106780830831986366992808367759088743940535118147375483620084042540708630634452252240714063070252479723010698101678887649730754104151084595664683270,
  1186114819551845207349836234510410873378944206797118667298011343612434644390119338860430621466535815477871737687674614533288959732834875160008688846822003824139151570606051190346978784751866966446070490637890159417777145332637744503137703592206614981958517554913996736692574901559087790885116228867306649127551148809453712251925050678947521529147019603851214749124958241503207145706733124307232555621823604090876136,
  1182281347518105101968034333434519384626104958561000529837975583737327962214848548661400461415192696967828779808928595020832494692042242230979978922951526211859023964029799849834187994975136692423174892570583510256047048655129081410805823465554704891597711445569806477845344505176528021392756104542705664503000561922058134394503193447617346471958683086908079350903817996688899782877054639839510614713149406663126949,
  614608121095869990895362713129884694087922245188161110633965678489706387997846861912879622214163078345233197159140592437684625999471652926432018967361812647808439792351342195914812581603331834087956253891527686134611954085085330926061839594522237957855784926961512894533316909779043448924082457892662190539945602257424593980327839436090155820795144783367373429254331870947747101514707678837578163502171597534160156,
  1008035294558043124817758188208398431440275874072114804159315775066926043247533091415558963305436737516160141313143934565672913131907905991830188913405125616745109855302369832406168395338299063351610951437905100190402405561718343374288152958453248377869240057567134700411100690510049565405919983714086350348392785478098835499244228838925394112117758815471325735233936959253969428778717905561697636611732577992520600,
  1140463160205576234040842310806381095683374912111015253531962893012173724389979200151284776946928286953130674457226931622346130362633550137131023963155503772703484517169227152604175577598996327278979999299213101121183965673338644241178503345046998653596929228941944724545106478307540207732390966443133722690676543999723185152057347208458401421068603625584329038384186472848437100491401347195708844711519537654830116,
  1092107556535888529296216817369646791117192086088863628611927269740199098783483031550412096541283892506058284059487825428698074623865776002064065834878130840964885637687478623554970574485428099326617330767933160740479794122619562721983192961326506213966583408479137345328146510692682287246325805305880097284945075082588112384985753598883131500177488230492418488031062419631859303549157754054275526509396495956110874,
  711267766472187767427133921168852599870072783432204324654155319956441333522176076408883441083823555539762540528642987271868920962035995437627883182999149195382022351919889782933929342640293898493626188841155034781401735801179125167687655110854703057660393768852975197364816165201661348628408097773205050326377512578410252018010259233860613773040570101402992463606016079169933523672888932849982800201142550421755269,
  620634613980508352168492901801582141396096981289296895636600107480120366322532098851194790132419992035029824112908471251917983626926094442352298961426460300984972866135222394674866037395922265051428119991767357458892416135855088874190658262902728689653537429454706141406075227353936954230261805713948039366690828990598779449206002430479035421901047367645261079359109702724395676793250939395847907292743128669685452,
  628706830971731810082625323548642179219990873105207674951398953357164668546340918918910346079054939528927044670327645610017828606047104598735494370258868997379027351325758212419445421051199459571985655994897145174903047748511060631925379443847660448586174789941218658858657074918425668832871256838255434396141028501383166439316157602909975035441461528767350033217420943624414560308507001935447750813303653274671398,
  633891457055962187580159043459531512547147355407620730766914767295343140872152280865616980503395419843725592691206312129722941506496837803597331376465991239538552106345811992831416270854525799252744682686614610465400712977703659877401708382341906320982219320261604268803551190488707156683439386841496615136179283345279674013957223410324500437405251201106949255734776206078992987172633638930206424694078400101111344,
  669876889763619995272684405189468121921795610778841924940684558016394415557360279943147497442354276041114282458376316842146481126267598327720897332244258139749615563546313406922647238295860932942304980631798190966356172270167850309811520045932265742779310211685471187097674397258865701542556819666923523777292234846377895374585426320210036613573711891968213184102361163577690787563938912981502613817537507352144362,
  1087437888802269256025236488001090154659168522834234178340138791785032721754332379898799258483670687784939126544563657271149985684640405655021374394157437460992125806210099032443699801127787603058680240461471721961408495534486625550745894749505471723297000269934975273182536238018351389748270526684145620998287635863356487674390404842054982718663531504088578391143973654074409466332373093943546414095664932118177020,
  779345399405733289272806894254419856352301695654082528846335743005790019588767929764909265532129655547561587871705286647103443690037356612281790594422192760171874285005739760553055440269497236875176653124252496329747029465367239092894590598814615837832284995408937992549736850127344500021830750879292633647524284064232398865757357943830197121195122283332376828191465893174231989590676234785243367664232517345156932,
  872097885648361313321908540560834816680079301697442495455028856385968095426317100602612999369038529162031032217423154030939486205772844798991253460530925795880978282814388132419575895818587635684004828304336411810435966664755966695935955599136159384337493722626108662333277612972603716475920017906793287856028397024452900799843618642351559902195707496678871712354029468309400921126515615619708321204239923783773762,
  659350007517755485811999562270410988407692749722982321003242274010591259680835055471663861613935654903502249546584478653656672584100908000921965375129540674144969977804528505894283120891095805011944563656858569622202201906259700574846356832849054309670832868907835648949747376953372293864064933397774878039389275894018413488715467290107877467250540788541714640702352837914497673224606069455670154822489461014567393,
  1227599776764599472242290450279755677290581801892519663476296976562123960170535168857453340951231881438426045409581877400548338207131041690766393118275271500543148667279074613339321949001405441660042505008293600446275459974511241207603259053727225551059707602792280008916063743843612174385380546508048607934298585354631958564197887586719952270713728553048703377610783883521820388985911824378348909148993222567297570,
  1179068137634078216535020288512629993814839060204407253772102061624847157422848680239632463039692051590425553069541306950651453111348759670029864715394747251552823184997723691254107611807346691217469144412724007521949755278085545849784534683193976381905889962587780565662160074431912118859570687841572317970138160336191390563807793744452072211525059495729207309626292961610335940924963925313175121859207511680196907,
  1158450505779206667247987084822341923275138445872570143707968823891847658716760524400475133803357264640381494512986660774531403265147860095182399926767704883496023439573963015649504110601077646597537506322355392255553375937375079130164073493588138810512771564556308260073984872074378433861887277658239438954500115910636829326574793184690726283498803943681420379348397706993296336006458205795814197588438886499663835,
  694089633162904252747385369310676954776355859813591682908012275716738876498521633342073930137067323865978331640930172688650359215122097428158490850956082216227892084758924866758818845979964897838655330584370024339914913568038084486404348815302687705806471849748976602533354895389510199515783203486789067803425482875426508376286570393865461338119749021313748882318372622500407511034967567763275778914189388596515268,
  702504119325289611222153659998830837198518645232508299328026618562688688044041818016154922982203858136143032969142149052324195975042295862946509424272819693300066625341654529475689079183037875157761421984017764251606676491044441642792009168978962066385099326588265696033892973256636379121283154096069869218106692844676968609070256059205057037813215010121682503926415655372042928003310818486069489867033575404667838,
  15233886194367171748319663621123829662551459097337823546923429837604875627601364635331607155577351909300]

private def model : ClippedChartReplay 128 580 40 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313476921658297963687027187548697364161487098045347545784520656015483162937660072246608930701548606609629942292271530754584957780181879233007260379705417339326825476366623110748386713025380642546474982559709375672384018842530812519227335211766016 (-59153486474413181681859/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3296720305576196348183162790445255395041303555947713940841762636614424904324368931932850266832850860374922361597971553068305280367353474152247151996057627531201155653079538850509719303217298102855127536642348287175613412600740554955891239771721984 (-11770868042364401686089/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309781877926021491365137730215030012213994809780639314393290248975267115339112450107973694443236972634293601885435494156896115651901472155046091788535616266661295810472092964846941462758249185176646715759238146843077844641158558422007293801943296 (-29543760311858545896801/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292358877151533660284541236341330009199562020752340644906177605431820049261531685204927963222033749449547637755135975903532802747086012817187359984655365358692936858761698439535802737348857717292890805786182524953175046657272803535515773074690304 (-1469411987656840907601/387500000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313476921658297963687027187548697364161487098045347545784520656015483162937660072246608930701548606609629942292271530754584957780181879233007260379705417339326825476366623272701604015875186707071660095759528076116304718738469291989880405940154496 (-29576743263825856388097/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3296720305576196348183162790445255395041303555947713940841762636614424904324368931932850266832850860374922361597971553068305280367353474152247151996057627531937276228174367549225469438920558967369700865896619854721710565615501670908819572688715904 (-58854340194075831399/15500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309781877926021491365137730215030012213994809780639314393290248975267115339112450107973694443236972634293601885435494156896115651901472155046091788535616266661295810472093134206570039057679699104921392644478979365959131278816117513415856758694016 (-59087520676955622887937/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292373229010723290895824647258553825060143129284593277978848724635736271638330829422534568511991018733242905001981641998897775403746986276371274005545127559570777380481423537705286194158955864567994895117016104085668002559430171416288530314514560 (-14694183787433266098867/3875000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3273486911631395041858549968585779965343247196726347384304916870013051501346015173122709137789751390788053514836848489490975836045862512680677795002203656235485398329002700809704068615904614310243678206978106238464720321481657088707280835013267714 (-29219784333634794472521/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295093336101505161863860908193556777809406801768160895407375743096224077600073045161434144653056595841980070221583647124527176512842226305914869389589798393251179664924502003401004032618393742018219336925070743647067819578847101133851776445337859 (-735316202299743370629/193750000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311621572689280349822006423106107924806525957413036989704361780959641125081637161057282220611993840208088222471457165838204227855608553380866943239151011077306845833164457556459016530465360585710528251590949884383188306154233070922994167921893506 (-14780091345264442360869/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3305597959338703161702329594807404228457792885784649249627268095736585845431075783158684224446976357187799185006123259713302682446807527482594936342921715414331022477123483226147286581962449458338176645903028138580609890765101523313893559253790850 (-59012827829211623165967/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254124326111812410907866626347596064770626021087156464973960506295177555081773787586248914971021126594563678803899459772395304025816248898253126332492561812057135592288163439977692309499164462498186566428411487586802447303330612288967684850733316 (-58093901913765945235569/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268947244055310748103443441641897958490386657568544248028659140891843378474775226282164064387627472446559715415636011871020479752488884605233439685249359050408044985881078390723899946923651098542298173134388113173258290733254004804066254411813124 (-29179262885995953878973/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3246242107925795551307756131017631886028931159928191294681417106319345131873562904660486756383238266974950258929604285308330670008461524269162660355862135804486161933162177641483260832088845629699147855480781593778532361170381747720020785471942786 (-57953186227066219865313/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310610535000895082209625852483798777834435312565651650154830092499178166546027867751857891601221164073906931873363711280964898568713702742685693950887127231432797000268257363937734710942738184946842471610502225045214137161048565940891838078013703 (-11820463300278170476503/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3275596973542362457132814697143591774257946888134522054247843692985926393532822601225931531255668660794567892926820288521978439630681477235305137455584628360429041353878687553135292257207434293105094887740980375113200343767771266939669466594169097 (-3654827521487643722583/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304344789376223980156531880929231540777655101035453618756520086654333440302183526622653565767306053265085426251119168896491904069740613796406517083115074494065194794203186513417113083056402470065792272578052608558893324313139740418607303415582987 (-58990456543605550492239/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289850766035241504096797288739919176790831467629963435567030838180840399004894401525236289257842170173751438796993578669854982071389391130881750505523792620812984641229905040250203930048453162682683206636805585686769683729383648912134986002878725 (-58731703715257881063507/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258843873795996956936834626252756953940937386710918248922639293907483743922325996610000846113280253098830391153880253618612309559087159602758577079215051571507489558851210148361922154095223791878964890414529951221697666430934406564766752102604930 (-14544539003681055732693/3875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3255034145424861105139534009777163619057400994610267240997458862783807006726745145533933454881143489995354816983946184066641060611818270904211236895459572238898964679274648191747812040212521448061030566746484734609704426667613989820820407444365441 (-58110142819935714483891/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284201941980268424210242483976617561888486336219138678221525494474271876526608596438414871614731239154914471658443682721482095032107652836078413310443233355519866011749404948563915937194270217406563885643305928929327546399431469225486617921736971 (-5863085749259224210527/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2911716002564665984673593752448832086329028075193557706836403768316952287009906359886812446041663964895257801749417901217068842768868469114900152389277942366942401781971593104817182949357573543729885963288645815464842131849421878711607881099661579 (-29516111081848857385251/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3167818886913548292878648140357489423293054850185261031348697100587326380148559965557587744505604818123684434798058044734847026532848801540004970874536562242810887587198429047298169562994574588639674178345050134035381271587646978692054249264779536 (-58476450659027146949817/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2699810567209039557227227836731190442007941273867932871791292479378203063645562608224611636098757214521119895327362604569477752382756005176555988360339646207672195616232010692697006461628375650806935952091269968450060734354817615565557280723079298 (-29521651830422957061093/7750000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3218897205862908153235330646642548760617029121084959968986152292554785708274843663032268716794996068971887428995631933080951630946776266688039663289343259434696733215185915003369176440071587691546651484539455399868167205930863794603284426295628039 (-7183126622824109089167/1937500000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3252702997160354033306259606656003561098631275400786805794949301195822931725054121365734748944786955725417239346458469022263320618573773124566455513333878769234543798407711390835131684202615425376259527526023200664137420816797857429935781919084805 (-58068527028460503516387/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3194287335782482313485842833244328231438442118825142635347133025727072641898646512214902322497253850704229378283733973154308930030886350017405126306034739352400165893063497335489062795884597680553052340929004302203166772854689415854398852702498945 (-57025667264366208145557/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142215144072515205820609796631261782972531585236732201960233203695405498872801870875003699714989867726611390892579638105775277144398074027197759891544979256189063116499076557047176003818850897547462049210393661629928389162539024928635527636201601 (-29537389355310247695459/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2542104159698154196326388086934847582314906302539454193473700462160434818805019125315507271091730396899095173615699103928365847168920347150534886184206734524891684984265342728755967511033023643441562448269582882849318222772218648527106134894825602 (-29387327320516512755091/7750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3303962368329725236168274802519961552777680396988105659977061015147546063028476976476182776567681975136471512348327944359332376504776067237168613312317354184369392338437958752967387347342383997181453854472368276670468129614337371615636680818053383 (-2949181462609979967507/775000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3311364020631810323191313553808992338025591259422709929862969022461672532039872126280836318352509067818318614072981838272759892020576676542104293785220491556667270487490537763524498222729691534039968556197246666030712517962076406252860724564480264 (-29557882660849257091317/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3276371010202135304621941213003805068766353500222388859390047342813498340810726945432712132381046640417440995804174345142609274732464801314325821913356013099134121562263926178545505839958974707761407788484694578706425305913489599161481379782873361 (-58491057036557536787289/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268760643838915461044559570794583084557050381385645917247214886956925814898934776113623187370960246765069610330160511259653254270002045246459196236773628392843482899527364289460146703788839734155292224113019667276629587898351492109636824587587859 (-7294399140387714535947/1937500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268495720499865472258585900960574418548615787552967474095188999213111180192632767536899192294487106192540678669127296386023372616637425680240535567478178983052019825731885079438006155742638953669780810988604344583665336338692971740292026545234197 (-58350464746091949254229/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2712202577140850346361817921112141985007965968536477508147709992720734925831539773661011286812261363134742485809398600719230601819256489713343451082850083973935570105159762197276123531706269101542321496010014473992879120945188012221246932324130945 (-7376582591718515045133/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2699874173815465665497573299984727056035552044901213175544728428503286679634132869917890467628535453491453353617447321374787220629688780423447982737519712734499670962586853875229951857564479329450015550915480477329981125591500040187576949226483987 (-58599186231805991628927/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3257393372281394751440810841355651257107086502459639788452786440370501325755557285244382546021660722251686644093373012926128694909491948469791267575644311094830117241283233407256736517544663524364284678449617387795450499784229912808288858164482321 (-58152260517740514616269/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3203144073859092525773192896710338880721780632604805169891226346602265489959438455247815714829441176554213655672000471950323328367251277552203188145009189398558448309152709970007293623221524397830093363614615688812373267459130716796903326133653779 (-58734766242894316450737/15500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313989681549413724177384090804898619264273733014682543710304020955606033557087324452448355333999902389231236190250511473763621125077579976197189449935091148366560832808373368254263736362167803787469313814611647002017995589885337734444566077096205 (-59162640189778627561713/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3275525318434140134408993902503701698474476681117963443983235758726354872606985800597611640847200486695186624646776994594430545845228981337866320055395547687768358995719655429868686868937619340348185170422524489854544175089164533067308436744237327 (-58475961381983825063139/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1836450097735769011366173490208196705747025826327511758394257183686928799944057413734056034300499200623708020030625253754640188550903417582456603807485877523883854966981855060325425081978469969047157774285233046052830046332987184218186184243319064 (-59047872406184217837477/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161761620927629791039062671410801803979045635025197456563764221804262236368818276151091248490348846993344911649606438219985006490189118666703327495547811570955006484830804632887009188471021847552647017894673215608967527256637701225647916754424079 (-113711373117227303391/30273437500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2945977302598057759485455889392959824569333975960668894500376977316896699025297753630467328078313540919653205653214399454103124132319722832477770298366727134537303329313887348148319497958604777676076407409799902841924538676166678235015778478346511 (-58790873324923308522147/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3079805185767760912791135617263447672395088223735491595634236719778263743248242153167458236663337492314569122139102701942767998047071471594477335635152287639115335445557451402611305604637023966878570432392593116990360913176620487977884328257929347 (-5914440121698006807171/1550000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2628873494744268984140888976238220825915606342089739312206540868880555334988545396480159369388655163807766837759840084303132401486299453571206271218863967802477723501510507761880175280059759600257427466573415781910500485566254983090253072739815553 (-29269525234749862890657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1560468820485216369509910903450382826851048946767798258535915909480098474640881133131881509480190884973799830088093338527155807101330311532413594265217911939090495608969065145818104472833029227593575119515070903768680504748645354762077163581866115 (-1887468202974992588949/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2890904009501598657883699894281841042636109725272913635376231987907191630784890964263395774588106303506329747291974955106649103947945720911623995233419482709021586629089996239177932231515943942388338593120940880705537835184595790504140776395432067 (-14715205149587571154539/3875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2987147629320374447019494043750946861670705375492634916250740052799519598621472075092332081630534708598092647395989692130751033571050606671039220713729354593317593135766876894517172012778635943456142021505339437519948898340499805187239147341607195 (-29302795876288539138657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1951207277298915703047730330212703286874903097346914936885055147557564063287280797740862827970066956369299014710006928021234510811933218669045819009638368571592772463799320341978056605308995816999332750460864137828622472765501761506085888111661338 (-58995428365150126022883/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2238777980384715076834174998178149792179194643383858913526940079618566497969100456220315389092738417299860776395888007868964241392167485582798220168025775325077227129060601511669364981862787869202594330427088739884996561341724106230654819785896221 (-14684469161090677679223/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1349763549586714297883076920199323234080633874414616947872474849552169864055499886021859062356247199537533469866736154893301329950765670714034296590314891972672110607553610492698424483489167189501055287060077544311327071166955185816258302903365916 (-58683362176836160982181/15500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2904864643781813335046113522038854565008867462905951525182386221278371439531455923522251188555203790023062752611949561981151841747664770570412630796717171824790210676699195852632968146394942153678320759966725237337534615971454659174538570779283587 (-459752632178031067623/121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2328035995536313587643807074366917105592564489393271572675279426797274866495491160718550772065739835176673012577366403945297051730867379506934682301179644445874900621038247182349095332450765913718129228878759050109196436878500926292896421342052483 (-5915022065529571923009/1550000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263446861462262855352479716929061143704185256957330086512244334296226997255229558911731903979594801562458401189502610096107338195027087757489832686714460641153913297984176403994992385142084343503164091048055613399860327514150732698981025937424663 (-11652066041194964922543/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3083394062207739225221337305319622290340239479989271224765219322203256288214567152904978320438194266965327297194109803728713309836127328652290942554439015621840507925452708623636191009950473703390726241044699992657191394201507760291797133290660126 (-1469571191876822312109/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2746820824321852543235817954428394936504718168662139019255969219270699378268887690776813993208604872382227724306561066211436295286000977299476901386981185593610984217511636518126049866060358496205090658032111322573864014391772386820335299514683523 (-11602353680568656491137/3100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279993956028356880386272938571618465682563527712793686830484480908255251733538556953219496812908783415002220790247430461322477642717646868944575230995979114602696323431531319761438497289206209187413702199792214961179466336210969480148618475921697 (-11711147250947954842269/3100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3254979056164995929786108227860828827803209970487164763514423662506860962031692172842695888403060182820321244590211664208431482335678391907469299084858711448874261625527084859009735897030298003715469440679676034380934838366503703813648023641350427 (-58427960630927054476971/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2841027131309000380173828372396211707041478895393727811260658023367318990782527211791140099284049320282846290610755504289647486227331691132819140059787407272534765643427646101524468334159600199416828729585473326232203951259119683321693759547588893 (-58616307167391071760951/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3310199306048292146982535388239033791177395798790213887823490308048400834150746035632145496398746807194680740378847481516425975962542258492789341461302895642500933079894906221271438518529366984341475555709841737277871487876246705405122915521536279 (-29547487013333051252319/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2283005018692016678453637667213954453663886014644431778729537651729990003223712247503834901438604187002062329134443772373525501125754942912364843647106959123072499859374646959243306065043068060974380284914190891224401433868111602045489062682022174 (-59149291000532491813833/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2650202597535992081743932230937828242266260365026708586315859827166316128686328835283129286437866655322280658760646714492975600770332619673393544428077052751018021689611972739255644197388782952501092108656489029657349031592068296072953228494114947 (-2327666842245795624333/620000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2764812664030713396182290769059598020901644837815423595976885637868612787932217713127190887745139576923531688548309087173392316196708190843968775781013977157248242283328587961780402205666213194621810414410859374059375855440168022569064300173656346 (-29581588356261280398171/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3218080269907155237635419252952654457414097378148396960942173355867178506389886614063621021938970131361814114387548503644778805997671535753109016675674441103954479811884945968306690839636187530603749171337783704395828393033319327417941586678055197 (-2915221673890030947531/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1800697194130059187972841824540750841342758672686198626523386617338266331928886220137630826447715666877708390223252142645272584478368231916272766583209683371552260834522823460751252692871343714748232384441800765232354268926969813581981182763569436 (-58453644261241958847567/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2810137814917998220509753168690647821247701714811339747690398501823547200011432192739170519645163058302507839852217671727891445791841997213630196064679498765792982905735682445223120612446108722360571927874592029631709911647176833688382539402965275 (-11785516180627565956017/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2412787084104569683982029016906888768292510138730716905255194248381586916251180751410620767355307730525015643322498855048623616249020071509759297899417097378431324990020193683466368730642803737771659080514198318497408113267676648910892411475620125 (-3693576407667290269149/968750000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3024735825757939649429006969190067926102489416107887735319177725449658167174083501052878230527125184020107524670220867290592375866227894869453686302556413584454227128704176884797743918715186700693687816475333065468667341132521329013454737445044501 (-14791409479326615727737/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3152703461930670744067336432358491210862011600995461775577848784709431273445254932468694742566653123151775914252598199959977707830683632432449557464727366604206355211829924879789731387752246319233692269402358896046013088343395596945358824594944278 (-5866223991640014820311/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1708521558007036823563817757578638386251446584920077964621268157115980038279008735312805876249266579089854892529757719324870322049076128972442256693851469388899040176814851083321857731152568100733722728941265290060667415114308447274367526243037462 (-58818911528200144556679/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3174855960317129078823505648214796608159615606572992872092386117537951344638581588571652782298649036485096098013925393141689044421262581493621329221050036230148166969995088959502553744845558443503590359832725273292507602870670676879261926720544897 (-14756198545378635433353/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1452271065698032646860470332222264924221524109370943238783080166287250812915770454185945983278328375761642322462596526636944438870056936687451825163811326149906062639323405239430869803135393551924749272939165750533434333697961474242263606804996374 (-462017522496248265879/121093750000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2578134306841455857485348585712060928915042129539045832733742142579439440355576097411122021090355926362992454490381008418223652448406554247506168027664243383892644179312639107586187369057310716722857221444919925611840038667706043885054710194413858 (-59033089990890389382243/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2018832221969604349107797155257269272748557092688298722643869862322012187476125343297342463787696166137446681138937332539558416066814197197317320260419140465011335341011763071450425306621415888181723144647089289796919585785552688326463024524046627 (-14717273590525311317799/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2363306171362786248486777040682952650414853503119594805509744243326616912996904580552422971955650885980363176766385409552611120816972281391704534482782804744231656705551792801609104671437680722177237262083398235979736833809779805592926451719430435 (-1841887100848809793359/484375000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2198536930033186974469836022561089031908139048905450320989331480641743542958648416428743166591376110038768660773555788506890057256417324044197809657239541534980875546832849576637076225213878500041125020065146023738625807460151168450870860972626210 (-29481084199185998599911/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2212824375161407239227421711663124606909661538574052946287476345221409164418083371923511143989568005750210331662686950490699904329204888739110721858239161721110529144759472971676141763139849073849030356968388628879521649271939436233256320466657570 (-1176652656875103131409/310000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1079848133809434711513920876350031463005800688553358455116879064395634007795987213295935063904384336522390723991715285439126367447527883568348880271977092959294275041499819881053833469471736164115160912148638595262689610602387282064175840230928675 (-29487644307708277996173/7750000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 909183039327669849705765728670925914947510617053209988488454174366409954761096616672855738319433326324472725678264873746813679804962125443018653758192488026534204339397723901738402409696674846540044344021578014343623091350122060696914148770353282 (-29456265426909524019867/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1214718988205393196545774043239658575210671967934136919925415508654778974765586929791657947759349395487966330464026767546706763566057261094241300496592466304243453512832943432065381142600455127618987114588758741592870231913292680378691111358701861 (-3680012467767528747609/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 772725041215098073756472386964002400127557159391148512656366200551305271902071917436612904369022498728354118818636816239264998373060222401272907529885212164085547709964940741643583603081789024063173041079242417187438805639700235871431832563691813 (-58455541150564786364211/15500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312723201604999704658469527228496656790187547161148736843019025605735955436831782714858200603570966242256594043045407544757175586971929485785419351516200668076510379579927789413712823288849790009834260254993732004066744665922949043070393820741762 (-5914003152962930702217/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2661130327126501217235977239906459375476758335650095507534859063495876773119256835936840228032037002516133308839134059822148226832967840800230616959896034141944595446877973602625431527240944166202269736560071054710509501660624020080229690766979202 (-58030789806251244491883/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266541835989443475450754161215768466758403727513837407845340368577419066365640997675109006911624292300394785915692862880642119446849359435075037431170079601585182748850985538139853135181145597572254386254683095151139746729342113340808010955682086 (-29157792501309380609991/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2893468772693639149011873450238857985843305896191396588994019890058749671438978449369917622734357121795746336747707285934619827713585187186786783955301942105348718406301839346323606171684572201099758147848360930479465132288148568932076184607310118 (-2944233235395642229629/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2682610814683396360928311230390496242099676572649712401772649334196801779024886511851129431314086928433765533012890696293381339996053289561000387981609309713398682605217023819138280943958083841355832515954918234452061934720023945827028261661987109 (-58817939564640594745401/15500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2411492655802786531240622736604508614237852583857222918544282717465158712907662376151591593616934151237651360474859765424538064764808754996214417899220413130571900797889098779013014651607511990127150558143467871204172931316922817593704738928783654 (-59034649869763013726799/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2382970953380221403608137242916057351621872630906432970896455583772196017889109282856034918575967808026583894685148596651755995163682539058740201324127878721930782464754523132048288942859735880127522024962839072059473955368228104844274165876605058 (-29490476387775446660601/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299038300140357515636539770087844613550798715020474647043034452303846973469096232244212150867640535045117388241600496352226636534016669519972384675077735908651939192094471459782140731785388870073241738251092648206435094226799349956882092544164134 (-58895723153929663515027/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2285243387786953856264898117379205271266825974424888574602031763567929445549125339247593373622367287694689131209390244140992120777848763841991883948718251409511672803302126656272303477783199852032085613903625977127290218148269756263438401854050598 (-11827500878730455299293/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1163255096530837805613103351041244454025392436803525921792096903466496530093915845875117753994202609338563826225960499307493053408187618986068876771933997406745364153033147621130764105614236495656617127888022846056898955632055051713300567702122626 (-3690313391586179817561/968750000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3282809629310365776360842777165860178439458062992871228688234112861642932761314406194405826233172425994773386123989177211609147194212655557034384469186552909512707100302304636655730968316533054276451056548992185021806011700050558857721878642196611 (-2930300121328169870253/775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182552724351731899480545656438112536087085452427031754514853121879970374527605891617333179730285570622566741682650844254789494510732353468475530095122675820033205547250768359907421827077184982854527854151007579162795944045352879696942663555633441 (-57939012465628754169189/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2919187695065227778950755099357128568499624581292713077755855064469863628903018059509254848453266261923254177160061838007087275952008686203531591064665422052210494362831201872866804106033323442325500868288457285024158746393992906041623952090485025 (-59095499127871465950993/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2407012140807862200483124251717630433646537742260827777577414851895888507764649101044337562485532550047718123436665057528713241024541555136071249561702466809552837849988288122894666115205726912940381231457767700237672617689502302687022929421029649 (-58264736465561924343957/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2443646550712212054171468560464062696522821970129799172554477313456169673374014612265988216658728097015642319001105561913307446127875087417570059412158162301045791550223090430048090028408186800470304845008521570778620151236138888907670312724963459 (-58263568497054537924747/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2875979768995038574434580638138211268329404601124440141219617024507189724112202701754350769245202366308958995911321134431595727325948254016331056605827594084432276509194174981190074189364001102646079045552557827418804056367034382328708756939493653 (-7318594099691033494047/1937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2668968369716900542693097872698704289016031025559212508378664697852981425352850867673507891393562492022633726300540905886070230747573321833609711084760758959849510771213425761539968178598974105823382508629238643627938405002789426365234045432385814 (-7312036622809932688389/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1107415294337774073380919894623512340153268029158277399349845206629523330137308881714520171629043495240788990720951615347467529626297359914331954136744373122763653698448642129298181958305574540458813096901098206767423522539864925986279313936220455 (-58608438587086456015929/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2531328934890865828880526630691254119501528665764161469891569170550190190381844516636277806502732677947642840545697613084226534311623992617764015553942770435314995547467375539807755469828732561964815810028115698769678291697125931299399964027277587 (-3676589967042237564633/968750000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2210928288791713384550001785687619836935437000905755266323040209502062314564285882467055230060246849651328077913791569729901905275841956454145865467664344732521642799230952972885046713221378488189503543736473916091743907815630519980515636913131797 (-466977447314846942823/124000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1733498559585241325446916949004207492448039502784486122080363583350487713410477789189513841879527197867436736275284257872398995476366110724992960094616004325963009950221803800329701298940691962997228302636435318833903729411148982951758537286443303 (-58963789359369452831829/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1937297616863408780732564636775233581556024996223535683666683646058781289901527355799299277651323349376108355583538347213918742276995116119649937491826478999702689321341537237030883336557263320453802972431965370500299536968407307487300900853666067 (-5735747693930610975189/1550000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2434917208176973940932471187033238627429897309543032279067766019096685287313937071523255358456715560008157711842808687171391929094542829037211986588550344525737546387158864867144287793562567952289629218062436826458031562237490156626595876008644885 (-29068318029063983895159/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2283600972481954925546469868044633878914047533021795167564836263415982920211145407931919067654506622285841645938049238824320579919191627015713417665830717562385687764034383870550220711781031680151105468131087250241182896647651931946645510504435990 (-3682935411186236980221/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1914982820047530958726961231959258226623922432267436682446524701963472865840536619284281280746864346630372371151123812987443591351516151463075481129642119024561034071534599735839546413653024148925669223861187853971166783793367103949521152236867859 (-5737623095381217684663/1550000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2633372815623648241632798527193992317916978982081340260147261787829627257499801148639295104180841693259737828980301845275159028621174668230272308493542408850225739744002747552555857869402951893006553035099140981266338647266237133396195898823962901 (-11727897585225876563589/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1975347390971931246596945654444722232372638706088561829025981243859739413749822514177736377038872944937817179518166782325351052257517127594065308860459388273369978133140795411805306743028797875175514802261458084447285080110888750851563061108732182 (-378278185093191895737/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 345618452276530982155049783587297783188649710717882316728128750746000946888793106278986571367062708775352783973707387245907999477850619970995617039127072145828181913665984568642641010335825923135886329947057799133799738285811620819535866850238759 (-14556387090351289342647/3875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1583332530332963192246867164449670879382428548127471304007498832509579973126864990463250415756255385878879949561763858369729302092183808154835323462076157011858556124031356308173871571383567959978740611278429809371517324922750918407824200742490387 (-1804881280925290349049/484375000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤580) (j : Fin n) :
    Fin 580 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough580 : ∀ j : Fin 4,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h580 : j.val<580
  · let offset : Fin 4 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough580 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 580 40 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313476921658297963687027187548697364161487098045347545784520656015483162937660072246608930701548606609629942292271530754584957780181879233007260379705417339326825476366623110748386713025380642546474982559709375672384018842530812519227335211766016 (-59153486474413181681859/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3296720305576196348183162790445255395041303555947713940841762636614424904324368931932850266832850860374922361597971553068305280367353474152247151996057627531201155653079538850509719303217298102855127536642348287175613412600740554955891239771721984 (-11770868042364401686089/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309781877926021491365137730215030012213994809780639314393290248975267115339112450107973694443236972634293601885435494156896115651901472155046091788535616266661295810472092964846941462758249185176646715759238146843077844641158558422007293801943296 (-29543760311858545896801/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292358877151533660284541236341330009199562020752340644906177605431820049261531685204927963222033749449547637755135975903532802747086012817187359984655365358692936858761698439535802737348857717292890805786182524953175046657272803535515773074690304 (-1469411987656840907601/387500000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 580 40 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313476921658297963687027187548697364161487098045347545784520656015483162937660072246608930701548606609629942292271530754584957780181879233007260379705417339326825476366623272701604015875186707071660095759528076116304718738469291989880405940154496 (-29576743263825856388097/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3296720305576196348183162790445255395041303555947713940841762636614424904324368931932850266832850860374922361597971553068305280367353474152247151996057627531937276228174367549225469438920558967369700865896619854721710565615501670908819572688715904 (-58854340194075831399/15500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309781877926021491365137730215030012213994809780639314393290248975267115339112450107973694443236972634293601885435494156896115651901472155046091788535616266661295810472093134206570039057679699104921392644478979365959131278816117513415856758694016 (-59087520676955622887937/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292373229010723290895824647258553825060143129284593277978848724635736271638330829422534568511991018733242905001981641998897775403746986276371274005545127559570777380481423537705286194158955864567994895117016104085668002559430171416288530314514560 (-14694183787433266098867/3875000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 580 40 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3273486911631395041858549968585779965343247196726347384304916870013051501346015173122709137789751390788053514836848489490975836045862512680677795002203656235485398329002700809704068615904614310243678206978106238464720321481657088707280835013267714 (-29219784333634794472521/7750000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3295093336101505161863860908193556777809406801768160895407375743096224077600073045161434144653056595841980070221583647124527176512842226305914869389589798393251179664924502003401004032618393742018219336925070743647067819578847101133851776445337859 (-735316202299743370629/193750000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 580 40 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311621572689280349822006423106107924806525957413036989704361780959641125081637161057282220611993840208088222471457165838204227855608553380866943239151011077306845833164457556459016530465360585710528251590949884383188306154233070922994167921893506 (-14780091345264442360869/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3305597959338703161702329594807404228457792885784649249627268095736585845431075783158684224446976357187799185006123259713302682446807527482594936342921715414331022477123483226147286581962449458338176645903028138580609890765101523313893559253790850 (-59012827829211623165967/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254124326111812410907866626347596064770626021087156464973960506295177555081773787586248914971021126594563678803899459772395304025816248898253126332492561812057135592288163439977692309499164462498186566428411487586802447303330612288967684850733316 (-58093901913765945235569/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268947244055310748103443441641897958490386657568544248028659140891843378474775226282164064387627472446559715415636011871020479752488884605233439685249359050408044985881078390723899946923651098542298173134388113173258290733254004804066254411813124 (-29179262885995953878973/7750000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3246242107925795551307756131017631886028931159928191294681417106319345131873562904660486756383238266974950258929604285308330670008461524269162660355862135804486161933162177641483260832088845629699147855480781593778532361170381747720020785471942786 (-57953186227066219865313/15500000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3310610535000895082209625852483798777834435312565651650154830092499178166546027867751857891601221164073906931873363711280964898568713702742685693950887127231432797000268257363937734710942738184946842471610502225045214137161048565940891838078013703 (-11820463300278170476503/3100000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 580 40 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3275596973542362457132814697143591774257946888134522054247843692985926393532822601225931531255668660794567892926820288521978439630681477235305137455584628360429041353878687553135292257207434293105094887740980375113200343767771266939669466594169097 (-3654827521487643722583/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304344789376223980156531880929231540777655101035453618756520086654333440302183526622653565767306053265085426251119168896491904069740613796406517083115074494065194794203186513417113083056402470065792272578052608558893324313139740418607303415582987 (-58990456543605550492239/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289850766035241504096797288739919176790831467629963435567030838180840399004894401525236289257842170173751438796993578669854982071389391130881750505523792620812984641229905040250203930048453162682683206636805585686769683729383648912134986002878725 (-58731703715257881063507/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258843873795996956936834626252756953940937386710918248922639293907483743922325996610000846113280253098830391153880253618612309559087159602758577079215051571507489558851210148361922154095223791878964890414529951221697666430934406564766752102604930 (-14544539003681055732693/3875000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3255034145424861105139534009777163619057400994610267240997458862783807006726745145533933454881143489995354816983946184066641060611818270904211236895459572238898964679274648191747812040212521448061030566746484734609704426667613989820820407444365441 (-58110142819935714483891/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284201941980268424210242483976617561888486336219138678221525494474271876526608596438414871614731239154914471658443682721482095032107652836078413310443233355519866011749404948563915937194270217406563885643305928929327546399431469225486617921736971 (-5863085749259224210527/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2911716002564665984673593752448832086329028075193557706836403768316952287009906359886812446041663964895257801749417901217068842768868469114900152389277942366942401781971593104817182949357573543729885963288645815464842131849421878711607881099661579 (-29516111081848857385251/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3167818886913548292878648140357489423293054850185261031348697100587326380148559965557587744505604818123684434798058044734847026532848801540004970874536562242810887587198429047298169562994574588639674178345050134035381271587646978692054249264779536 (-58476450659027146949817/15500000000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 2699810567209039557227227836731190442007941273867932871791292479378203063645562608224611636098757214521119895327362604569477752382756005176555988360339646207672195616232010692697006461628375650806935952091269968450060734354817615565557280723079298 (-29521651830422957061093/7750000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree13 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 580 40 4 :=
  .split 1 false packedTree12 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3218897205862908153235330646642548760617029121084959968986152292554785708274843663032268716794996068971887428995631933080951630946776266688039663289343259434696733215185915003369176440071587691546651484539455399868167205930863794603284426295628039 (-7183126622824109089167/1937500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 580 40 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3252702997160354033306259606656003561098631275400786805794949301195822931725054121365734748944786955725417239346458469022263320618573773124566455513333878769234543798407711390835131684202615425376259527526023200664137420816797857429935781919084805 (-58068527028460503516387/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3194287335782482313485842833244328231438442118825142635347133025727072641898646512214902322497253850704229378283733973154308930030886350017405126306034739352400165893063497335489062795884597680553052340929004302203166772854689415854398852702498945 (-57025667264366208145557/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3142215144072515205820609796631261782972531585236732201960233203695405498872801870875003699714989867726611390892579638105775277144398074027197759891544979256189063116499076557047176003818850897547462049210393661629928389162539024928635527636201601 (-29537389355310247695459/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2542104159698154196326388086934847582314906302539454193473700462160434818805019125315507271091730396899095173615699103928365847168920347150534886184206734524891684984265342728755967511033023643441562448269582882849318222772218648527106134894825602 (-29387327320516512755091/7750000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 580 40 4 :=
  .split 1 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3303962368329725236168274802519961552777680396988105659977061015147546063028476976476182776567681975136471512348327944359332376504776067237168613312317354184369392338437958752967387347342383997181453854472368276670468129614337371615636680818053383 (-2949181462609979967507/775000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 580 40 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 580 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3311364020631810323191313553808992338025591259422709929862969022461672532039872126280836318352509067818318614072981838272759892020576676542104293785220491556667270487490537763524498222729691534039968556197246666030712517962076406252860724564480264 (-29557882660849257091317/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3276371010202135304621941213003805068766353500222388859390047342813498340810726945432712132381046640417440995804174345142609274732464801314325821913356013099134121562263926178545505839958974707761407788484694578706425305913489599161481379782873361 (-58491057036557536787289/15500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 580 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3268760643838915461044559570794583084557050381385645917247214886956925814898934776113623187370960246765069610330160511259653254270002045246459196236773628392843482899527364289460146703788839734155292224113019667276629587898351492109636824587587859 (-7294399140387714535947/1937500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268495720499865472258585900960574418548615787552967474095188999213111180192632767536899192294487106192540678669127296386023372616637425680240535567478178983052019825731885079438006155742638953669780810988604344583665336338692971740292026545234197 (-58350464746091949254229/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2712202577140850346361817921112141985007965968536477508147709992720734925831539773661011286812261363134742485809398600719230601819256489713343451082850083973935570105159762197276123531706269101542321496010014473992879120945188012221246932324130945 (-7376582591718515045133/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2699874173815465665497573299984727056035552044901213175544728428503286679634132869917890467628535453491453353617447321374787220629688780423447982737519712734499670962586853875229951857564479329450015550915480477329981125591500040187576949226483987 (-58599186231805991628927/15500000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 580 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3257393372281394751440810841355651257107086502459639788452786440370501325755557285244382546021660722251686644093373012926128694909491948469791267575644311094830117241283233407256736517544663524364284678449617387795450499784229912808288858164482321 (-58152260517740514616269/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3203144073859092525773192896710338880721780632604805169891226346602265489959438455247815714829441176554213655672000471950323328367251277552203188145009189398558448309152709970007293623221524397830093363614615688812373267459130716796903326133653779 (-58734766242894316450737/15500000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3313989681549413724177384090804898619264273733014682543710304020955606033557087324452448355333999902389231236190250511473763621125077579976197189449935091148366560832808373368254263736362167803787469313814611647002017995589885337734444566077096205 (-59162640189778627561713/15500000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3275525318434140134408993902503701698474476681117963443983235758726354872606985800597611640847200486695186624646776994594430545845228981337866320055395547687768358995719655429868686868937619340348185170422524489854544175089164533067308436744237327 (-58475961381983825063139/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1836450097735769011366173490208196705747025826327511758394257183686928799944057413734056034300499200623708020030625253754640188550903417582456603807485877523883854966981855060325425081978469969047157774285233046052830046332987184218186184243319064 (-59047872406184217837477/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3161761620927629791039062671410801803979045635025197456563764221804262236368818276151091248490348846993344911649606438219985006490189118666703327495547811570955006484830804632887009188471021847552647017894673215608967527256637701225647916754424079 (-113711373117227303391/30273437500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2945977302598057759485455889392959824569333975960668894500376977316896699025297753630467328078313540919653205653214399454103124132319722832477770298366727134537303329313887348148319497958604777676076407409799902841924538676166678235015778478346511 (-58790873324923308522147/15500000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 580 40 4 :=
  .split 0 false packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3079805185767760912791135617263447672395088223735491595634236719778263743248242153167458236663337492314569122139102701942767998047071471594477335635152287639115335445557451402611305604637023966878570432392593116990360913176620487977884328257929347 (-5914440121698006807171/1550000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2628873494744268984140888976238220825915606342089739312206540868880555334988545396480159369388655163807766837759840084303132401486299453571206271218863967802477723501510507761880175280059759600257427466573415781910500485566254983090253072739815553 (-29269525234749862890657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1560468820485216369509910903450382826851048946767798258535915909480098474640881133131881509480190884973799830088093338527155807101330311532413594265217911939090495608969065145818104472833029227593575119515070903768680504748645354762077163581866115 (-1887468202974992588949/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2890904009501598657883699894281841042636109725272913635376231987907191630784890964263395774588106303506329747291974955106649103947945720911623995233419482709021586629089996239177932231515943942388338593120940880705537835184595790504140776395432067 (-14715205149587571154539/3875000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2987147629320374447019494043750946861670705375492634916250740052799519598621472075092332081630534708598092647395989692130751033571050606671039220713729354593317593135766876894517172012778635943456142021505339437519948898340499805187239147341607195 (-29302795876288539138657/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1951207277298915703047730330212703286874903097346914936885055147557564063287280797740862827970066956369299014710006928021234510811933218669045819009638368571592772463799320341978056605308995816999332750460864137828622472765501761506085888111661338 (-58995428365150126022883/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2238777980384715076834174998178149792179194643383858913526940079618566497969100456220315389092738417299860776395888007868964241392167485582798220168025775325077227129060601511669364981862787869202594330427088739884996561341724106230654819785896221 (-14684469161090677679223/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1349763549586714297883076920199323234080633874414616947872474849552169864055499886021859062356247199537533469866736154893301329950765670714034296590314891972672110607553610492698424483489167189501055287060077544311327071166955185816258302903365916 (-58683362176836160982181/15500000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 580 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2904864643781813335046113522038854565008867462905951525182386221278371439531455923522251188555203790023062752611949561981151841747664770570412630796717171824790210676699195852632968146394942153678320759966725237337534615971454659174538570779283587 (-459752632178031067623/121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2328035995536313587643807074366917105592564489393271572675279426797274866495491160718550772065739835176673012577366403945297051730867379506934682301179644445874900621038247182349095332450765913718129228878759050109196436878500926292896421342052483 (-5915022065529571923009/1550000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 580 40 4 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree32 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263446861462262855352479716929061143704185256957330086512244334296226997255229558911731903979594801562458401189502610096107338195027087757489832686714460641153913297984176403994992385142084343503164091048055613399860327514150732698981025937424663 (-11652066041194964922543/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3083394062207739225221337305319622290340239479989271224765219322203256288214567152904978320438194266965327297194109803728713309836127328652290942554439015621840507925452708623636191009950473703390726241044699992657191394201507760291797133290660126 (-1469571191876822312109/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2746820824321852543235817954428394936504718168662139019255969219270699378268887690776813993208604872382227724306561066211436295286000977299476901386981185593610984217511636518126049866060358496205090658032111322573864014391772386820335299514683523 (-11602353680568656491137/3100000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 580 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3279993956028356880386272938571618465682563527712793686830484480908255251733538556953219496812908783415002220790247430461322477642717646868944575230995979114602696323431531319761438497289206209187413702199792214961179466336210969480148618475921697 (-11711147250947954842269/3100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3254979056164995929786108227860828827803209970487164763514423662506860962031692172842695888403060182820321244590211664208431482335678391907469299084858711448874261625527084859009735897030298003715469440679676034380934838366503703813648023641350427 (-58427960630927054476971/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2841027131309000380173828372396211707041478895393727811260658023367318990782527211791140099284049320282846290610755504289647486227331691132819140059787407272534765643427646101524468334159600199416828729585473326232203951259119683321693759547588893 (-58616307167391071760951/15500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3310199306048292146982535388239033791177395798790213887823490308048400834150746035632145496398746807194680740378847481516425975962542258492789341461302895642500933079894906221271438518529366984341475555709841737277871487876246705405122915521536279 (-29547487013333051252319/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2283005018692016678453637667213954453663886014644431778729537651729990003223712247503834901438604187002062329134443772373525501125754942912364843647106959123072499859374646959243306065043068060974380284914190891224401433868111602045489062682022174 (-59149291000532491813833/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2650202597535992081743932230937828242266260365026708586315859827166316128686328835283129286437866655322280658760646714492975600770332619673393544428077052751018021689611972739255644197388782952501092108656489029657349031592068296072953228494114947 (-2327666842245795624333/620000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2764812664030713396182290769059598020901644837815423595976885637868612787932217713127190887745139576923531688548309087173392316196708190843968775781013977157248242283328587961780402205666213194621810414410859374059375855440168022569064300173656346 (-29581588356261280398171/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3218080269907155237635419252952654457414097378148396960942173355867178506389886614063621021938970131361814114387548503644778805997671535753109016675674441103954479811884945968306690839636187530603749171337783704395828393033319327417941586678055197 (-2915221673890030947531/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1800697194130059187972841824540750841342758672686198626523386617338266331928886220137630826447715666877708390223252142645272584478368231916272766583209683371552260834522823460751252692871343714748232384441800765232354268926969813581981182763569436 (-58453644261241958847567/15500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2810137814917998220509753168690647821247701714811339747690398501823547200011432192739170519645163058302507839852217671727891445791841997213630196064679498765792982905735682445223120612446108722360571927874592029631709911647176833688382539402965275 (-11785516180627565956017/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2412787084104569683982029016906888768292510138730716905255194248381586916251180751410620767355307730525015643322498855048623616249020071509759297899417097378431324990020193683466368730642803737771659080514198318497408113267676648910892411475620125 (-3693576407667290269149/968750000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 580 40 4 :=
  .split 1 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree42 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree41 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree38 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 3024735825757939649429006969190067926102489416107887735319177725449658167174083501052878230527125184020107524670220867290592375866227894869453686302556413584454227128704176884797743918715186700693687816475333065468667341132521329013454737445044501 (-14791409479326615727737/3875000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3152703461930670744067336432358491210862011600995461775577848784709431273445254932468694742566653123151775914252598199959977707830683632432449557464727366604206355211829924879789731387752246319233692269402358896046013088343395596945358824594944278 (-5866223991640014820311/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1708521558007036823563817757578638386251446584920077964621268157115980038279008735312805876249266579089854892529757719324870322049076128972442256693851469388899040176814851083321857731152568100733722728941265290060667415114308447274367526243037462 (-58818911528200144556679/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3174855960317129078823505648214796608159615606572992872092386117537951344638581588571652782298649036485096098013925393141689044421262581493621329221050036230148166969995088959502553744845558443503590359832725273292507602870670676879261926720544897 (-14756198545378635433353/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1452271065698032646860470332222264924221524109370943238783080166287250812915770454185945983278328375761642322462596526636944438870056936687451825163811326149906062639323405239430869803135393551924749272939165750533434333697961474242263606804996374 (-462017522496248265879/121093750000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 580 40 4 :=
  .split 0 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2578134306841455857485348585712060928915042129539045832733742142579439440355576097411122021090355926362992454490381008418223652448406554247506168027664243383892644179312639107586187369057310716722857221444919925611840038667706043885054710194413858 (-59033089990890389382243/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2018832221969604349107797155257269272748557092688298722643869862322012187476125343297342463787696166137446681138937332539558416066814197197317320260419140465011335341011763071450425306621415888181723144647089289796919585785552688326463024524046627 (-14717273590525311317799/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2363306171362786248486777040682952650414853503119594805509744243326616912996904580552422971955650885980363176766385409552611120816972281391704534482782804744231656705551792801609104671437680722177237262083398235979736833809779805592926451719430435 (-1841887100848809793359/484375000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 580 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2198536930033186974469836022561089031908139048905450320989331480641743542958648416428743166591376110038768660773555788506890057256417324044197809657239541534980875546832849576637076225213878500041125020065146023738625807460151168450870860972626210 (-29481084199185998599911/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2212824375161407239227421711663124606909661538574052946287476345221409164418083371923511143989568005750210331662686950490699904329204888739110721858239161721110529144759472971676141763139849073849030356968388628879521649271939436233256320466657570 (-1176652656875103131409/310000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1079848133809434711513920876350031463005800688553358455116879064395634007795987213295935063904384336522390723991715285439126367447527883568348880271977092959294275041499819881053833469471736164115160912148638595262689610602387282064175840230928675 (-29487644307708277996173/7750000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 580 40 4 :=
  .split 1 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 909183039327669849705765728670925914947510617053209988488454174366409954761096616672855738319433326324472725678264873746813679804962125443018653758192488026534204339397723901738402409696674846540044344021578014343623091350122060696914148770353282 (-29456265426909524019867/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1214718988205393196545774043239658575210671967934136919925415508654778974765586929791657947759349395487966330464026767546706763566057261094241300496592466304243453512832943432065381142600455127618987114588758741592870231913292680378691111358701861 (-3680012467767528747609/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 772725041215098073756472386964002400127557159391148512656366200551305271902071917436612904369022498728354118818636816239264998373060222401272907529885212164085547709964940741643583603081789024063173041079242417187438805639700235871431832563691813 (-58455541150564786364211/15500000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 580 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3312723201604999704658469527228496656790187547161148736843019025605735955436831782714858200603570966242256594043045407544757175586971929485785419351516200668076510379579927789413712823288849790009834260254993732004066744665922949043070393820741762 (-5914003152962930702217/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2661130327126501217235977239906459375476758335650095507534859063495876773119256835936840228032037002516133308839134059822148226832967840800230616959896034141944595446877973602625431527240944166202269736560071054710509501660624020080229690766979202 (-58030789806251244491883/15500000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 580 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266541835989443475450754161215768466758403727513837407845340368577419066365640997675109006911624292300394785915692862880642119446849359435075037431170079601585182748850985538139853135181145597572254386254683095151139746729342113340808010955682086 (-29157792501309380609991/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2893468772693639149011873450238857985843305896191396588994019890058749671438978449369917622734357121795746336747707285934619827713585187186786783955301942105348718406301839346323606171684572201099758147848360930479465132288148568932076184607310118 (-2944233235395642229629/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2682610814683396360928311230390496242099676572649712401772649334196801779024886511851129431314086928433765533012890696293381339996053289561000387981609309713398682605217023819138280943958083841355832515954918234452061934720023945827028261661987109 (-58817939564640594745401/15500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 580 40 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2411492655802786531240622736604508614237852583857222918544282717465158712907662376151591593616934151237651360474859765424538064764808754996214417899220413130571900797889098779013014651607511990127150558143467871204172931316922817593704738928783654 (-59034649869763013726799/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2382970953380221403608137242916057351621872630906432970896455583772196017889109282856034918575967808026583894685148596651755995163682539058740201324127878721930782464754523132048288942859735880127522024962839072059473955368228104844274165876605058 (-29490476387775446660601/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299038300140357515636539770087844613550798715020474647043034452303846973469096232244212150867640535045117388241600496352226636534016669519972384675077735908651939192094471459782140731785388870073241738251092648206435094226799349956882092544164134 (-58895723153929663515027/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2285243387786953856264898117379205271266825974424888574602031763567929445549125339247593373622367287694689131209390244140992120777848763841991883948718251409511672803302126656272303477783199852032085613903625977127290218148269756263438401854050598 (-11827500878730455299293/3100000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 1163255096530837805613103351041244454025392436803525921792096903466496530093915845875117753994202609338563826225960499307493053408187618986068876771933997406745364153033147621130764105614236495656617127888022846056898955632055051713300567702122626 (-3690313391586179817561/968750000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree60 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree57 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree48 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 580 40 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3282809629310365776360842777165860178439458062992871228688234112861642932761314406194405826233172425994773386123989177211609147194212655557034384469186552909512707100302304636655730968316533054276451056548992185021806011700050558857721878642196611 (-2930300121328169870253/775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182552724351731899480545656438112536087085452427031754514853121879970374527605891617333179730285570622566741682650844254789494510732353468475530095122675820033205547250768359907421827077184982854527854151007579162795944045352879696942663555633441 (-57939012465628754169189/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2919187695065227778950755099357128568499624581292713077755855064469863628903018059509254848453266261923254177160061838007087275952008686203531591064665422052210494362831201872866804106033323442325500868288457285024158746393992906041623952090485025 (-59095499127871465950993/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2407012140807862200483124251717630433646537742260827777577414851895888507764649101044337562485532550047718123436665057528713241024541555136071249561702466809552837849988288122894666115205726912940381231457767700237672617689502302687022929421029649 (-58264736465561924343957/15500000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 580 40 4 :=
  .leaf (decodeClippedLeaf 16 2443646550712212054171468560464062696522821970129799172554477313456169673374014612265988216658728097015642319001105561913307446127875087417570059412158162301045791550223090430048090028408186800470304845008521570778620151236138888907670312724963459 (-58263568497054537924747/15500000000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2875979768995038574434580638138211268329404601124440141219617024507189724112202701754350769245202366308958995911321134431595727325948254016331056605827594084432276509194174981190074189364001102646079045552557827418804056367034382328708756939493653 (-7318594099691033494047/1937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2668968369716900542693097872698704289016031025559212508378664697852981425352850867673507891393562492022633726300540905886070230747573321833609711084760758959849510771213425761539968178598974105823382508629238643627938405002789426365234045432385814 (-7312036622809932688389/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1107415294337774073380919894623512340153268029158277399349845206629523330137308881714520171629043495240788990720951615347467529626297359914331954136744373122763653698448642129298181958305574540458813096901098206767423522539864925986279313936220455 (-58608438587086456015929/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2531328934890865828880526630691254119501528665764161469891569170550190190381844516636277806502732677947642840545697613084226534311623992617764015553942770435314995547467375539807755469828732561964815810028115698769678291697125931299399964027277587 (-3676589967042237564633/968750000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2210928288791713384550001785687619836935437000905755266323040209502062314564285882467055230060246849651328077913791569729901905275841956454145865467664344732521642799230952972885046713221378488189503543736473916091743907815630519980515636913131797 (-466977447314846942823/124000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1733498559585241325446916949004207492448039502784486122080363583350487713410477789189513841879527197867436736275284257872398995476366110724992960094616004325963009950221803800329701298940691962997228302636435318833903729411148982951758537286443303 (-58963789359369452831829/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1937297616863408780732564636775233581556024996223535683666683646058781289901527355799299277651323349376108355583538347213918742276995116119649937491826478999702689321341537237030883336557263320453802972431965370500299536968407307487300900853666067 (-5735747693930610975189/1550000000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2434917208176973940932471187033238627429897309543032279067766019096685287313937071523255358456715560008157711842808687171391929094542829037211986588550344525737546387158864867144287793562567952289629218062436826458031562237490156626595876008644885 (-29068318029063983895159/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2283600972481954925546469868044633878914047533021795167564836263415982920211145407931919067654506622285841645938049238824320579919191627015713417665830717562385687764034383870550220711781031680151105468131087250241182896647651931946645510504435990 (-3682935411186236980221/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1914982820047530958726961231959258226623922432267436682446524701963472865840536619284281280746864346630372371151123812987443591351516151463075481129642119024561034071534599735839546413653024148925669223861187853971166783793367103949521152236867859 (-5737623095381217684663/1550000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 580 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2633372815623648241632798527193992317916978982081340260147261787829627257499801148639295104180841693259737828980301845275159028621174668230272308493542408850225739744002747552555857869402951893006553035099140981266338647266237133396195898823962901 (-11727897585225876563589/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1975347390971931246596945654444722232372638706088561829025981243859739413749822514177736377038872944937817179518166782325351052257517127594065308860459388273369978133140795411805306743028797875175514802261458084447285080110888750851563061108732182 (-378278185093191895737/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 345618452276530982155049783587297783188649710717882316728128750746000946888793106278986571367062708775352783973707387245907999477850619970995617039127072145828181913665984568642641010335825923135886329947057799133799738285811620819535866850238759 (-14556387090351289342647/3875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1583332530332963192246867164449670879382428548127471304007498832509579973126864990463250415756255385878879949561763858369729302092183808154835323462076157011858556124031356308173871571383567959978740611278429809371517324922750918407824200742490387 (-1804881280925290349049/484375000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 580 40 4 :=
  .split 2 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 580 40 4 :=
  .split 2 true packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 580 40 4 :=
  .split 0 true packedTree69 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 580 40 4 :=
  .split 1 true packedTree66 packedTree77

private theorem packedTree78OK : packedTree78.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 580 40 4 :=
  .split 1 false packedTree29 packedTree78

private theorem packedTree79OK : packedTree79.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 580 40 4 :=
  .split 0 false packedTree24 packedTree79

private theorem packedTree80OK : packedTree80.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree79OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree80 from rfl]
  exact packedTree80OK

private theorem numeric310Signed323TailsG0S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG0S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG0S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution :
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 0≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG0S1Grouped4Support16

#print axioms solution
