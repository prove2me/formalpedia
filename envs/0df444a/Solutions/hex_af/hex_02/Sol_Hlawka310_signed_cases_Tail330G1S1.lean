-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G1S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:13:31.919151+00:00
-- url     : https://prove2.me/submissions/6acac40a-16a4-49f0-8507-ad590e67fdb4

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

private def gridExponents310SharedP25003D8000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230608703418, 10230608703421), (10462892784408, 10462892784411), (10696838752936, 10696838752939),
  (10932433428045, 10932433428048), (11169663926317, 11169663926320), (11408517650921, 11408517650924), (11648982281229, 11648982281232),
  (11891045762930, 11891045762933), (12134696298654, 12134696298657), (12379922339029, 12379922339032), (12626712574183, 12626712574186),
  (12875055925634, 12875055925637), (13124941538568, 13124941538571), (13376358774467, 13376358774470), (13629297204069, 13629297204072),
  (13883746600653, 13883746600656), (14139696933612, 14139696933615), (14397138362309, 14397138362312), (14656061230202, 14656061230205),
  (14916456059215, 14916456059218), (15178313544351, 15178313544354), (15441624548521, 15441624548524), (15706380097599, 15706380097602),
  (15972571375664, 15972571375667), (16240189720443, 16240189720446), (16509226618932, 16509226618935), (16779673703187, 16779673703190),
  (17051522746285, 17051522746288), (17324765658435, 17324765658438), (17599394483235, 17599394483238), (17875401394077, 17875401394080),
  (18152778690682, 18152778690685), (18431518795762, 18431518795765), (18711614251804, 18711614251807), (18993057717972, 18993057717975),
  (19275841967117, 19275841967120), (19559959882898, 19559959882901), (19845404456995, 19845404456998), (20132168786426, 20132168786429),
  (20420246070958, 20420246070961), (20709629610595, 20709629610598), (21000312803162, 21000312803165), (21292289141965, 21292289141968),
  (21585552213528, 21585552213531), (21880095695404, 21880095695407), (22175913354060, 22175913354063), (22472999042827, 22472999042830),
  (22771346699914, 22771346699917), (23070950346490, 23070950346493), (23371804084823, 23371804084826), (23673902096473, 23673902096476),
  (23977238640548, 23977238640551), (24281808052009, 24281808052012), (24587604740024, 24587604740027), (24894623186377, 24894623186380),
  (25202857943920, 25202857943923), (25512303635073, 25512303635076), (25822954950363, 25822954950366), (26134806647016, 26134806647019),
  (26447853547576, 26447853547579), (26762090538573, 26762090538576), (27077512569226, 27077512569229), (27394114650180, 27394114650183),
  (27711891852285, 27711891852288)
]

private def supportGrid310SharedP25003D8000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25003D8000N64[i.val]!⟩

private theorem supportGridValid310SharedP25003D8000N64 : supportGrid310SharedP25003D8000N64.Valid (25003/17003:ℚ) (25003/17003:ℚ) := by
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

private def supportWords : Array ℕ := #[422086275968620520760734827870223143845781852585735855146689118307984395850823614155402329610158952349214870451358371876112111126235924946425974327742706035508884013625016933502273080976877686296926026316854717461547928955244462248778064354198059751551627319458125242907842928891655628096332108960096148709926056797014197303539968452015766013993185635121922055865846097084837201289478191741823503610614894539296217,
  813689140415978594780583917566874150383850630220607622525356523279724260683438015863735925675660025163265000440287198706447835875477143493469879769051716909295493086921475062480014165573697395250087521266437703907906201627378347421694211455483356429440301264117655016024023244775399850090644208257547000759786340106527589551299309663669705600021189396027578162320662089181316488222538073484218888878354227465316499,
  969057052485819031981074235334138308083581293387703761002684963561645913714138189489294712689712418801037961357513711096065233446228806088537007148052424018867425147472667772484610543488067075767782156131723276967745646788346899815508546479818071703915856284658741828877806872977130903218615711493051013091007093984031853939822003304666954685511442056009729207575124240141523056520022988097557939216145619238404571,
  383124831097502822444941111082721500420362148330928907214785586483475447294074750218602574341294315748950242984603432384065648641389920729224290912345854948170280792414163159248572909620126511216436071451315200116211482213593016808390057599683462403356102047703071868333875746484616043729927138041609174677361600473529310111300874464786027402025204236561862179792475392299479885761587778883277532250799108112082255,
  943329042836657263160579937712649519162083592554677001184770328811556312556779123264275754235840981903104113351824191926097505783772810878309743443965344685289682252940541400078743346087299099908003955439785765386274070087050574215672317530738880090706266677029097884120924891064109715901889065199158043806962848249558337114752726325627588990771363120051027367974134365148879774683547806776030433865147249581204299,
  820843166550316013417623025191651240630663891358158935135627228292198966933023852245759455130731465377613976564635657328080425090863276276574745929779098302433571373906584958757316845428898447995929002613736542737803134836357970649371544794143455780991457322979121609109258765762277806271028625753197485195467940789189002307869351347138257064965622431662350439904901351723760524601541868859132495831311018766871077,
  736390450036663683917357603155383501461558538323447634689927036326321728584130612782558031038907273721111243657284353407147692047779624330262164540017366608945069617940769871410524900780011885549236724191551633803880108699261507674465446701698371169360918436941837525334941200852065773761231477484171505326455528847610424039198614759111603628706449176001485379750671641336846373450672093549247478971682073049511383,
  532911273313349219003099611519586787823539007470852581344956925477208380962523923471434927628307399937327591470756320843827785206732497662943248297785978736558645327640746377416904448226669866929029266307584741219102247070807009620271102595291119263632006347637163435325619137325559530763590059257889055231949369554322356473626755241119058429063440200852018551457420515786366837532266624797250537294620785210093116,
  1169378342293155066042609947964992499274283702667095286779404506748891220642281784185385439610577467882181947108006392347234535615797638534337137708295590167449074231807847811999563738134463606855146624233996574644537266950995676754459661022383060909809646849006205150063753092841935170786600474826998496951640346283688327736278596187322742877994422502239003796003189598298582139389612322125963945134293328525379062,
  776670812483921678182661426379084305197483055622235501505670498273806417862301526800734505573688021524403589448040675208832604136835024410043851347711575086574295605686806544254541748503980316046198624976936405637559402652616330661884267916006667772982371745087147755389396647180846563162467745277143751060769264592390242814366110613751654480341151432964901539881434798469559368420830646705807748626016076138748858,
  713001485528930530698720600005996866313470519219173532100195896778147288954118066965101660324144955425348152228740949374189691671453811600557234940454292063573674267948214593631425013950153072836778178850495267993343233736614574066958196370132544396249490063539044553595605317401559702580968266849478867073966283910979948290459221778647279340257631159052071756272628179425979133007451404220828517044103372367291589,
  678692303635365855236297973024167032994126413428977181181915793824103009478348725457557200495916601719316867491033461162012593396452730779068790384250940510899969149151866756882316686324373284440312321366168212383626074878225778351094326896407463441588329861867357336277816311436126544678430833918090204190058801784398066641103130076238901219034259466724441626720599595760272154356627539828319707491928833751569234,
  862208523509682427798296673868187661861030168233860946375586486689949991496791497683571769861526872259120094644248330873592495654361979679535908307091680815523218814754382281443032219329972216091566207224562355646518627973764055965000011228729374240338129062467433403874008325249575968075767050525965121350309698577431150990215998979920247390002751298263992055450159566210259982645640666488782316463005771462395851,
  439799420819084435428329667023876747700448815281704332453748614354501915238629638304856991208548951751613444165238781676610934563339424366965421359024013957214223400111841933143769841154227128355574967946161810763517498947557837627752873943971453309766806863273624155766290774937161218306915180278033985887273782275156040004932428681081871702295473827032289026789841167703924602772062167265763794029139431846035714,
  757868527430622908624294220027460183364525951410876772036158407269806100178910221520866404054679625175087613319199897621143445555481229689496170988149232716536279084316465587812823735299634673833390476166664363767235618326113091059426022656547494845751471405048805454095496672603283700104142833131399274950055440609309320634434921743403284040772587823889705055547171126153558525826887723044575362520900718263600245,
  979085725059336577534916773951879124896808354760289804232719196233817536879696859322829292170929692227555337790389436608759072618094230979148865461022705261921230411471566291707733310725938370583727310624273477729260029050567758517629857144112524379140177617449492331478073312088459208076432606812703658753609536380732501648212159262517577799467389890255686492406387920303317390335359645830352012958489155826630512,
  668428018855085007732764000635577689618553378000029003777241632615001180092394310913729352106385242356289690198617193069848177277338857374497015512055454275869737744886749219171291838511205240685368251044489603682028028104233343154887300948313241843966830267532253878749209928535130635738628908740199354496861692121771790427480596437843932294856630705645258175662078156830496149029014573706290031304186013831632949,
  626893856805943878557289280830076113956063634361688031280834373406609734586100135633413494936687917475954598948225055543657542280396526247963449087225809156367559990183493280844422565372686176467467893193044666593842951124096556332988557247119505143394234336627250491514230272982798417563266729626815321299629016546779297127131845699195838013474328005861516765509391989365141455289540511832392590786565635263733291,
  1088776448904603404313769041217672655421432003646274960428511493629350161852658022657112566262261934393247278601954088950661447549338507110033954842554175170788666259405897110157259548126559746969024898352573634085813706107064075384821280693801653523591418643831709737078106803114154722301621461619258417459129102951386564694893317555840852704243953257385606590444029222762926123997901492212258364970229604400084301,
  1056307304657412113498533879109083786054055310021339066323322094792099977206570461825507859025421852256968246738904017947717463508782959402879056178862141716581979467918484308070619716639263012855279749460714933149811550584006770441890543870566098630979559580396177805068868126642085994770581232406545182164301339736476886801271164712324520479609208325953961903542003200646721250654436590641833457170326700419829032,
  1170919080309993370682488342219235878940303788198380238127216735490506161739532506700340427335301947022599892751742359739672061189899586773505592053282020183454474262909554213581011801571729978131864528855166442691195249218765720191359983634381094732097900326015910629376512559818543864207741868880614335047471058944267191894035742734279143229671124061882667781863214516107101590685507509956962272365071002070786916,
  1026477813858486015271300204623446366109361540748559910454407457781588583491000163137949717971464982734375399707654327740087918693892341436054304324324533748982163790216011623222497705366918666385649662616571408297707274889894537410726439964066173546809061308481500516381693462146851526781143764762192459183348031430503574324043521135903794365975284404160607802372514413567043159217562491579983745492268635481938704,
  613317391109547149069330299597862932155711471877972949850265738394630535006769382381371102191083469360766493088917291247068527933482514475627807072210615087838599883997482502290190147053539214381662267228990963573133362966726059326155517499417973385622372430793144662107842617441758124463327850806052453618152390376994620355294065092193731407533616827337748583883913475046622044022502246174618460684253716879829379,
  798522073942240833373760083161051005231049312644210359151211938401800449509033704215403805744883745995213208707136456562738753090106378460217981407027515920131774106172592985529621042548961616689227599232743288153664208924460512410998751659636173159258705735026548186705407991667512065605863154677447618890622347303409072022581635698884490770080067571163920136614453408899686539014643120649970022142619520485228780,
  455022782628156476376537200190170052198553068803862951158925211739826401678220093921954047966501817406192688244669463727301200009590192503822875817057777998695144087728034446737488945739810095964241813714042514269197323155251109880994076707184383375663191663227629678804979817943500773047721598323521942710304990104490165874698430093189074825855436669492658674067610174592611098244413484522314164870906929168184188,
  977526137986638271141677205378388895729271866932987766702190096353003603544065685093868109293732594632645848429206299240095998615573302587406727392396465384186568089618071526792195733289329099172583211005108780348857753988684185192680260725206242035132827791595077864663066421114215077811869390399387236266202739242998535124948975205758194213028835436126905464709526373657743293727477508528930282533646350376384276,
  731318783737571451930505781729564142791468306208856372117466607001553865807648656237544845349292868182068561165264129368888571714250718252989786718889850858217100415631362697990531620383910896496471296721029295204226072857125465157561745274454890985828854293221780256435219797043174199909071316431106073568213015062116559352048338300277322349967447541354944481681265073099094611899405452986785646783268350081451305,
  1039067880755398977113261421269298181149884387736410223816247922586424275893857078069893480398609302632736809044483281193859575115482512019119849717242421354006167802020464000077693174522200388963199086604028360293125082409857583303195254578227869733725063860440739698019740461367128800536090440936252957251928292682790329261559313390213474181990581971433289250130101145126689226055439285347986814397076158918757650,
  732390740132950291141242651394823808722485665940090170027163817035856645621284945580692093892578513296702115089589061917437710108531483692633987313768566847183141518224069177586871490846962118803145761630146675259792737724777951841460587409819740535247790126138077496403852406687696156209625680395710808470036597285771237743965878697006925226524130074717187661699882019298643795467268053015986059292234607848920676,
  941772595455454155537872237069530227651202075695690501250544748129586240479795932438658017099077243914988652169851821818043211302246089538780708077080005457483124129896511015648199352820572223454698513851696400879301043955973707469804942518462674756508137297739773545859527446755347050287155492328340881655493026007768889479110973237770459342191519937461986534440974605209389670024736337187018390728814191066657506,
  662162674984285076942883193809082168526328094202802027872308898719277708394248220206967398411355273034652453606607849730011348699046423486327495580101182709623615317622855940160894193852156970086920585328972796853435572301583177260213647320115501595088234343608569501309822375140563482411060978774899930515957928833588529344086805140251572605692369108123270530719335131754097529707551086448226703254208496005464573,
  1012810660066121622411283741486081218194317632187090992404985432632713295801070666720203817027840589252788883782769789866904629238988415238845122097872676130194983736921143352030183060729240418215428946292672551878010597803432232686600991188174020577994953556612516831846218801176937033991147142745500960282957491449111581739094748754191638840721253033382258323220017457214003349212265269806667004665124785090334915,
  1077596281918435720223894766966989999678789111597931717539119371190855181650648722784583429152164557831040548117987984770858204097237071302898259433395274067095306846126932549845867246675819539977807237459975031416122833348451004797483505419693342112114857548100973385838044003384625776530832049106300264169303013571593258378004268882345370108186949878786548666627931979813109573400376658203659332677862013803011485,
  791813108518003402981829192228118221281724598752969180186028832049891722001647154094768919887998253364121183331596166003705490765809075020407029267919283560952086865343327664533489471863499865511815117307771637944435137325781188391492308999418994338264786150274582675900989560625265853543198858021718838460695144538127833547667495346899172265964346411721820264563636894653692560208888898048193017296742906537878473,
  578902291277045467539853884566906232139932384135562451918039099570216110903989567773478138587796700297360551289339090868521816087392677146821322007599191957544225026589321311288237495451210817535654881850322522751253901649463213774548233068636490027418938713777521899848120962108272419125140410918857523980588306231535582067707227906558390471449131346622921877701584916769219678192177066819750588316414554997152892,
  1017656445332785391908478977415143354904045009378017004783975813657871389243594284264396368770644395621173042452952369484365063263535008043817126173649754521773775357434170416127246191490566265316286981909655181336655034209763217951182351705994417557304023952086030572883458577338006328441183375147536607722605113876096321221295101074809299096099695089935601981223797316634602729401852670381595115084520264042794319,
  567050986266905808701909854462679552848539046478007388710318217735021173237826518162687311265958024596698198482838052205125875744585372378135890464456761920540208568807079815690255278079778876981655753000482821933244888160651208031760405817996226627211535977112129790700695186338530766123266337987387788675787184924546413070268731136545773076325928105392765520503306311154048427300014805635578006790386936702673735,
  580632809466934217621370340140546750141642152210084449778420818858463675061437534453164447071206660345354025006000811426469920890733106920201843683069753989363801795774656183226746533097183674325270551945241940591205998184448331337424373313092120392782140439306053112740192505556630008894663048735330467625633607192817072410278029165826609121606511342651399556613199071462844280611844905036268996383335996399972186,
  1114673614097522455228304591058270921006396319085109895030478708907834296995452744905723847805919153870704313716537356744977946749610470442429389065031850933475764976615533629248396792269403539315129060071397449682339746899407717815514439828031625217643330137663361914714450236086945080341083287367465676807322244366441881680217959385095613660002494830061323631548677700697973447356035088263651813122756832185269321,
  997490661997701414713862490056495272477017418804888816527423404969371580146824191130117239873098524975851478205788589626316834899853508176128203695845150706461215600170633867237525778813825656863714301196169486241828679494598129708950588927966414723115473078118875813704484525345121892202740461769728193348752838685197644618600378822473084107667384564304780827462219827913070219182034085861254312872156117654232907,
  530494208988000367564888979831070215410214904940918426172800396854816245168530310010802531052225828740423712283225944358600644636632556910845630151565446440207816091112010704014475863476107684698015190931370466473925864790906153601864191722860624481636427882729944045673658093332737299946259590378168784264649504082982871511050301194877423158393914474261893846842323568598271064163322227513266743063763931246236605,
  803848688932035762509808195317990218218457527428662078526868449020562844331105350856639717104742730599052126334926643582764976012981739134653528880408372565737969151574318719724736403720318490441753242867105315699276340993033145146322036588437023492818685031198346158503137604014546760485929609328395264637729115936778080988708178005590405712308815149526143182317483880756732682533876089891276250138725424420710950,
  641068435630632706650912052128770454397906892244414942176962629215287955218072715531079700862683806140711490994237357563121861637254158742995963045719552423348707866563167940685276862534031224060044441221827735913335354204595787685788134812048210782838213118947593101199902610113548131937367301162028548917054908521341943837058397820695862098109761797645773712240896629109859117140782683575353345692796247533447241,
  479605171894227783978274348835515682362906403329978222566807009062766629579984865294252928201315144335116928879505265140027579174538602779289513263732742857513842880480364759906539048569847650877606040337136347051178362262453860483808977543575698471349749808617889804328230553764283069699896548016927777094677676389380388779888627982463821826989860460067866492363701328444060141018124304849175428349848216302122246,
  655071739082630949397996234394301576667646569988071844855009736343822563216419185306213855883320943082906898075325124552679371480242409653472841117085242953904238300595642839102022775177814493050082910271119802291462745504708242526645424731098047386203074154521928453747061897225418645977637748219131478503604648695429341990712840024311326028163732784611863556428207898165298373218627991671255145192976110387841549,
  391292608370602134455295660268719795856739732065722958912596496541205247257160242676179778548777597341913365774660020477105804513054727879317795848377361081689938177671245536515198540259769721035538794203096022305501248316805060880619961421680885066204062605407280284098982432251976717716311178811042806622429205595129678056602726652897919190834711175232915636669057548009412164981302365431955551090159116093499173,
  470069794243487836926896824146570828000749762787348201481583318163626530702192871545102910902283253556142079980866926574079825415518881579543022856914983222489095130452570662040136128427312467648231057611352586858033720310005993033401427648541848669586770483365477015671348679399481048760693228790663431094800940825020915076082952688110646424388602003279623516272064462935622196194586329845278764158905438347085149,
  597140493950952008557412938597054719864504518803399910413349686250283235639438201760458732656234168034221424224191366434638789071138105221827420005666837532418850193030945665173491558999503968459558813631100136973327715199287704541444771597093794715818258860840225249164102052700868926410492999202742017993910127189304140996522503695266209015689864176734681959611116980540936168494158616465711340388808945460334876,
  421495345459182728163783531763124942348701890451997557170554365138114401530082754863369348737550633757528681861119198437082047776557370288387375510334523453285671780802030473023897674423708801327667742853578842995334075240479531257337415057008274659998608212339625246570532191679073531846601336144650668869991980581784942613651699624868357292646386190563008125103055881091750856978850740763274705323484093374649771]

private def model : ClippedChartReplay 64 784 40 4 where
  core := ⟨⟨(7226999213/6407700000:ℚ),(25723389271/10679500000:ℚ),(877/1250:ℚ),(501040854989/2000000000000:ℚ),(109194111721/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N64 (by decide) (25003/17003:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1277158427/312500000000:ℚ),(2551580231/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10910184967/625000000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9966576527549/10000000000000:ℚ),(481651327/15625000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725201540129/10000000000000:ℚ),(15921959987/125000000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45259992451/625000000000:ℚ),(40518422843/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737199999203/5000000000000:ℚ),(157855796513/1250000000000:ℚ),(148387588997/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45259992451/625000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5349686770223/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218955604273/10000000000000:ℚ),(267890541917/625000000000:ℚ),(40518422843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498491753583/625000000000:ℚ),(212995512713/500000000000:ℚ),(148387588997/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218955604273/10000000000000:ℚ),(267890541917/625000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10910184967/625000000000:ℚ),(43246029557/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725201540129/10000000000000:ℚ),(15921959987/125000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(888510494281/1000000000000:ℚ),(381071323227/1250000000000:ℚ),(36247913091/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7407968840749/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(28827596313/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432301264939/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(28827596313/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45259992451/625000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7146437018411/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(189560627129/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7146437018411/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(189560627129/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9785954199/39062500000:ℚ),(109194111721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743174054483/10000000000000:ℚ),(809452942563/2500000000000:ℚ),(337293600837/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170518703853/10000000000000:ℚ),(1333671392773/2500000000000:ℚ),(36247913091/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743174054483/10000000000000:ℚ),(809452942563/2500000000000:ℚ),(40518422843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199627444409/10000000000000:ℚ),(663197103817/1250000000000:ℚ),(27349214637/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170518703853/10000000000000:ℚ),(1333671392773/2500000000000:ℚ),(1082074993/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249350672733/5000000000000:ℚ),(100445114937/312500000000:ℚ),(148387588997/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2190212530921/2500000000000:ℚ),(100445114937/312500000000:ℚ),(1082074993/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7232046499519/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(203271555867/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3485809877047/5000000000000:ℚ),(663197103817/1250000000000:ℚ),(31919613119/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649058804137/2000000000000:ℚ),(212995512713/500000000000:ℚ),(27349214637/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332187218817/5000000000000:ℚ),(381071323227/1250000000000:ℚ),(31919613119/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8256378923709/10000000000000:ℚ),(2036451505003/5000000000000:ℚ),(203271555867/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919145784889/5000000000000:ℚ),(381071323227/1250000000000:ℚ),(2088744809/7812500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301792933493/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(2088744809/7812500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7046257110509/10000000000000:ℚ),(1150231495713/2500000000000:ℚ),(136080244011/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1514856016671/2000000000000:ℚ),(2036451505003/5000000000000:ℚ),(136080244011/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5762727915677/10000000000000:ℚ),(1150231495713/2500000000000:ℚ),(243041010247/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919145784889/5000000000000:ℚ),(381071323227/1250000000000:ℚ),(2088744809/7812500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6122104594221/10000000000000:ℚ),(1274308858549/2500000000000:ℚ),(189560627129/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5762727915677/10000000000000:ℚ),(1150231495713/2500000000000:ℚ),(243041010247/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7923909371/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7923909371/5000000000000:ℚ),(7923909371/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(7923909371/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7923909371/5000000000000:ℚ),(7923909371/5000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(135929273861/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(135929273861/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(135929273861/10000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(233177420743/2000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(233177420743/2000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(4098523665817/10000000000000:ℚ),(4098523665817/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266061191964716482870366107116770823355896163182003271372845708117020532216220791611980668610977871215500979471492256719506606220307065058312850157979170754231439397039011454162778200591204059517399564331927411161054657063176897774756370704941185 (-40173525545708521748051787/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270035719270684217038872366840684159214888841625444502356826044532686428695450300892018810857602635241134542425231185183977314887952173265215048869043761372762080405558733613451722301566310118427081856350865495771394227803309642663619682557194498 (-40222412098209547088688309/10679500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266061191964716482870366107116770823355896163182003271372845708117020532216220791611980668610977871215500979471492256719506606220307065058312850157979170754933403459237853434396795028242556274163229546980371634458449044698834036807240420368760961 (-40173525546575727651437739/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270035719270684217038872366840684159214888841625444502356826044532686428695450300892018810857602635241134542425231185183977314887952173265215048869043761372762080405558733776488584551133652473353430387540736580838806942125067263890851166635913474 (-40222412099076752992074261/10679500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256989696938891457384664410666470928284532970100959843786266101960110719171143599863112058810600463958045001749683181674346875511397374832400621400901848151119346107428175319715268177563033576958735169973478001671256609837018504906386220237418753 (-40061943088023757577216667/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256989696938891457384664410666470928284532970100959843786266101960110719171143599863112058810600463958045001749683181674346875511397374832400621400901848151854231562481523618520481725468413492157487149614407530612564037501947324341362757532086529 (-40061943088890963480602619/10679500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3265175101406153428372604562436575177187444509318243448664234225898636386322920570526538673837356424405302456655341433229185653560615084756889188883612154936636957446391998492401491373369704591235835401355274659183575816277434209327481352239411459 (-20081312759410822604772963/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265278143066686588633323669171192199430258704751386354884843987199601438906169463820764436444716442000525272524658318093206539614956554366585228790231889172193900308572409985272440638252462268292243426102157395621450145027965888258771817579114755 (-40163892979947037004121441/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3270609897825990266437936102729610461803478123134267380666526623710603918930667818566562446353357680907837988103991199423252535416510031924486956776042356550763375006321398699009221234148256665778272306744038999776136400584593913998739081152917763 (-5028684438320921872889601/1334937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3257355708418621127185231976816475519486746709866074012367924239136960303180403013290370455958367976748159994074152341384999901878976560438671173564999157056314521555000779301180115963414548986993536247982013398025928936355417705484633541639631108 (-40066445869537083090092697/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247551278790738181586648109839789351601278553595334392771444920261098817029141612824281972703684967771693397823334078230797126668886764317007132563598737254571889003487398698324243338547904031745894907407315654632614457224074498585072338042056964 (-39945847583727877056423441/10679500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265956431206712449469625010195467058259701527158596562365682409452387029877366185675701513733286688128981366686367245666291848769059888655618422067938756078269629315638837072897666807696259706383609422187670254583985913316898543244983688228839554 (-40172236248966755733097113/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3261163457222972304675770599713081576989146303248432433391323414036344869454615746120631612540232802308434717032264015722906507341524504648216253938558501084217631259903186440692772417446698161626212396548457788341828895191136853608921347728044293 (-40113281060771080308937437/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3213019976266677851709091793364950583356041437580761210263417141781811047483048540829546657309808110069824465282240856220740864085168976435246014484960002145477279535061018611005704659426875303841273325088585957290513207735539290222765810973487234 (-39521102175052884153346251/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219476437522902278837869136227047094599849313600450725688583055615298884145032781882451627712428603585165893143983466476874535051649256839490780463350412026716169933776911459532358979340669688654473674885235340505237702260014327153511631051288706 (-7920103630935113947733133/2135900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3208408914051684417728121583455769165755499204304900380797974422956590988926790868211395678510495701261176616437602731800879299772736902358974597156019724226777337448357544640488346251766740746303271098153635522391853353319683361173769010358227074 (-39464384695201510543191027/10679500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3263970795486940283606876676061832447773447318266907827195804316032369011968453425692462515023062052316266481842368712181713506555635534027159937123236814501116567003428412475411140756858922617318570317054737811757593912546412509520922879472922884 (-1605912549277363606892889/427180000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3234510465845222269137021964547768997245134297547311271013598461194767207523507696504927892658046930196601075527763759499091050837136173717951799393835694687071859692968963927812999914888790159082328915892564600287720079518444212807043613909307522 (-9946360337068063983609687/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242646928128423904005496741785369844459172535693473167185321174163018604212255308758989729014951622830977453314366656368957773613075334022654368613204617721026019140014311522074120553232344624228613071573198401999873873118056555219767641167065350 (-1994276163243446631558549/533975000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198855160091387443324636509082927310845500403094734841180382437929241208488758064885747626770945592536745577405726383721685380360107084097138361888357193672336326808589774971363046413682116796867807239693616762729280335510548106909630155599405186 (-19673435638456723429572453/5339750000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3270612710894578736328653206488874262717899312177235966795222199299652570587315622199751613706529070483935902158285193131464395287684591869031782901339981769730243357663267582462485933612549185717179897273146729695596644609348618275146360482132230 (-20114754827217963495386913/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3240716642137830463962347510740157266443093396891606367619165092195247024667771881594604717769429058067383564614474214924194994519815333513964570313122136914585466591633715866162964518018129381567856307089377795507321965706732381335390208325021958 (-155710077344981737509819/41716796875000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3221591760914007411996130643537887615970877780664049411672578496502987269671292191478756861560036159446645291150318492223208486863796774735937412531715345081405548665715617680692010612665988464999420400553616844030119643876364371125391080650813570 (-1238329299306615269426289/333734375000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214139369189597549684183205353918493519263550832980668055429541387056906222172342297463712897107968081099519523024627560031452791437975262654967000236578566102515922706617206863858959997203849787476713857154312344586168378643250411135541889822849 (-395348715961111427697693/106795000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3243524839950534102455113857857617819330496782685300572346618809352894070735374945844559330138608076003138753635733503312026974490995276192372174768315308636392432015798365234603393817275958400042568654780034825456525451812698441112290522213347596 (-4987040295573630674949021/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2633998462915358374824232251371553630255747881309604953886730496694132464054928539665680192534354754116370714540509866460576305201596675941637198513415295359215589937190251690825966252755955317614131838136799711157906269474013472617185624666099980 (-2010254198505141404965849/533975000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2647891270986263980020919969902322273249652804802585766228070395392337264621021776308177549828420429795474627734131031953039512684353528560777501850021767026184091902101863477400373933142285134056297066368948822602987582269004801610332000231243906 (-20094035753032862789946823/5339750000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3191962256452986464718785329226339816707496785667838779824189305188979521447718132886978009350635301732591015326179352271938898652112821923894023052289448010976396813935655752720939248700577649492376009697011502961165822862353149631949706198216976 (-39262085833546182118210059/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3214032133973112721375018867689792832101315974483199737347821222606741468314237886678130376692020351445161008862044920247744025226555704229169348570223859729536901865521226955695186005558458513656643419376107265266110529413688814927479922630816006 (-9883387970459823984296739/2669875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3181783714749715083447426994183565943068212507402430585729529344098911603406377252621210359621480232082233362305616911807842152324146661007565069156065768238001899793919624299434369013283399860723348738170170715338267390058170008317900921560649857 (-9784221884143621277175549/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3013754647864241517881931326607038956303352642785524149286439961148824955814779235218440926502237056747711355307617040141408167601729118606285027758075791859556393248233296185957179498175104885064436151672035090708932170431306108317356433354887436 (-40215232376271040064050697/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2576997436427581521407754404309039421042315254489313759888319198557396761956408099204236039901606875256689035731491504144101905133102157879659421714809113329549555225520197714342764218584524625409388223571723817004865642125743405035968999024509058 (-20028100714993345246915129/5339750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3266003185448536916083877881971854338647268219434090577294563021485074260188809000984975272140142218810716778865662762622875015712189205595278892670357735295421939423278785518423061852854569249317057339143674663267567465190352103231291019536859265 (-40172811977385126222242121/10679500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267319362938020654287504409139026774114665354819922998266749102896756225924511981537152160491283973801335804515945137551163634518711479369716058385740913610249373038447187027487638188009226621381126067888873270018233107390786997211584608036053120 (-4018900017247983912376281/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3229858952745797824236447129286807124627311959731004795268351503327453412096802758721951213001374534212667131138786344267710662174720372932382364443023897764355486316371788294495270255081985367090673763950846899832446803119537895866509687610372373 (-39728225750427065505442071/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3189981960354146504923890556360898722804992602455981236455593061821520733990145475061226189720213492027845830522820861463749525920294339761297024289762531797732900750495865112801497822640245141774568783712330663127643891923401944909785935234691343 (-39237727350930037574477973/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3232392615901772845055079446807734329651245847675900541064170927904130338193725311443043572372097576371469354132016370388493305353719016900057970874116520095811327994263687887195248759563654992600452543459260066974390044112515148042570926067249426 (-7951878111790070012659197/2135900000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262799855686822995971273028691429623081526436187629009690135306687801675837256414700491741688415546633199173129584796728840450157504109268203941380342234805531403307145250231533464310032189761090204439885612121109849769451359496084372761007321366 (-20066704462215133135861791/5339750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3223844247445751810049944505775757200914014772734097664024794539483872139956167444681159179428617641947250249330409987343194503647780419809050446585363693998332115330552070431390172639463644180691506783255595822724380207152087170493244943002202391 (-7930848774790933246375863/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2341156251622534057690256826596105317900865827834192747772187808240506459627725487757243505886827916645933422154506022860538970127725039485852849622032602629252018237547782504753094451359798676075829187853556310218471870454909922104824532296741144 (-39947738809227533053535899/10679500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3232679965648739275649247911680229007038725272916762775784757651240666360472152279922343503493794036107370270989548799048692846137676954961065089484856197064054289686606537218816738110149427487752474957543739931927992220559435546204037675542868232 (-39762925810939564518215733/10679500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3213194021862148252340938629697698638932988232761036801882623615965300064329933759996954911343926884847252254060711720961625121086938927311818696345487135728111743891952687298227591099807017840727913825860678873874121159901741204045366866761183514 (-39523242859736404971300693/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1617323749734891999435248401897396055753339858666643059369460415726632907509136744593646746410592704815866244455195876746068507542700663439895148619817581189260544694135667500812637787013755884384808372695948396072334152417068166170730541662818434 (-4990777713028931110896913/1334937500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2834699967020138738962504404926325747959902727677225828552094692943331927081425529762679579315457469287859125598114007395053474258449273730976089396212625357164489184544041391325818949596495620158213139294487809391795421110118818100021587593883933 (-4006854944824480651722857/1067950000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3247421304603159894698539710366745277593552037261780995976332618848024000429291345089775450862569685213373165306460369660510211834881233434376279102954460234666876155150421388504326399381429262149090483374634497624858585463152921374237572141031705 (-39944248704020575639060593/10679500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3221062773784642777317022147986101737923877113385369291669976895266966973828169538179060668636872605530308972601087239259631208450765869278067965563338549040168455310293248851496586760755528890006710999353962324867548217188559041717298170543698203 (-39620031159251385308753973/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1628431802231334363780153137395465263731668210264386333641267360429317532922002983046800420847684440254046251854910664777475079500611800552011452984045177313995196325386255720658190795391961787692731870829625131012977693069500301450501141823045916 (-39965302202095135157449857/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2476271816938792916610598317752556213329600973782246011533032437349562140555887408214055468300673400856536818952509577365922698274698897806482433034901695679025843132321921712948039755725306481762543625494725805092381315696008800099963907306914076 (-20046315852316561799210367/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2953571519863823442392725579008984112568267422565981121888784521276097917034534228605561371082178003740451035877709887490231050973327636609553054141299370226521697249698783914899825809922964558440772795432939410727177693405686153603234161941070089 (-4006311445962180559021537/1067950000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3229097653035468928829410144478673658596143717443838987408474657284145275720382807484302412146077399466900248349927352357179944487003872140215864091091942488323716813217103244213909979867154040334341418695047155449596791347648990241673125597741344 (-19859431260590268693338829/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399815347621068314706490948992949873528452884835990218812747493247644002585572362152481500269305311120235276482220189751947284543548844063035863616632765768335730616522202002605087354661376431382228217286037944034980420410081468275893971686777121 (-40174225183315803417444357/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2819431047470647929569541365045486160831909709913500486701692295581379751239696321317188333750415005409588910723846278565210371514711489163111975671149261007437974819893530318499812730934706503268524209514617158274683639240932696059160058688192803 (-20080378720062922867648827/5339750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1800536198047209136856989816947989310011127433925661469765471368464795569216647285533866008929405183480495262734328375698103019470367960932832644432623540571481725335638890256450757962684494451405734801844070346199990665500608501222813028851527972 (-39972725915748209760563241/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2854158769904233900561677076949363684670610639499223756858336946283645287380359806111283377656274971273607104859913164850235625102571040585798679299203151308132635582669940586350528048243750475282533504088758093114125772358529667958874010055606546 (-502805485547751355499831/133493750000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3187223850790483631635106625722454510163217903635864617269526746353183157786316236522229562850501425807781257128380029326361057799341813423558428679230231191278186033411288134135889963094066517359703564890024758404027214954402763776225109112676618 (-19601900954610603583613391/5339750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3270430668891174781861783856521122492980037610465254477726080611176629529960050089163747922924901955049301214357325055975158358130050614338784853783965294137474427131733727600895500239334528739096940649675223253677997414459349400866139109646307458 (-40227270998832078653895777/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2853202665194125674479452539088227749421499085065130598492577038853933789059636880269050803004924208117557090750201607240379770579552742044765404504861453330640467421885430992579150001057815257853942373797719836717489001018501021916835619298648329 (-40131154532977337740172729/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252741807088107736013439220656446306414589684817555508675493799547564603244207805965206583861464201622901034689135883277086395168316335530720481068757566247835056778250173533489632041349734341368598351612577477525048912172214154412138196297097482 (-20004846446551945727611101/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2567028780897357510663663878842646008204514804428394369107579954939948754614339088234435615508712912015974280839048755303633054503155971947757909610131602177767088362555808028522377239956717729656006286076163055974310455568144856587318712936739090 (-20035460660981130422143339/5339750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3249851379113043141505813793091918623971345891023418164265716242822684736713537017057688904991306865879459415378736086518790024214598869133320864198671373391126196167829098176855357281503796087020254044987514937829256546311132245801906031071228035 (-7994828044038201435827191/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3239289348439086726785758343593281250528026536690604640416739855549469961785595565806612298009636190211159775821847582363553187355946361524010847427175986884072281611284522615582913949932985927984064580936741707578576434270007847651777739165233439 (-39844223615599711980573639/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268945785427153159379700001701291697271128693089904667435738414163793372424211720752854934710398646930332574600237190365637563410162724485060770414797854637858800644501425812465436411827016341482897005293730501066276864093010415766958977573609759 (-40209006104074199842438403/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2959603989171069420076305174476934735859736375607114983901242902425041666688828245006677073632112703573630006660059786670688139152664228816221904114136876740335670970016258361756249280748050414436580259577420738701470113612775114642535745781199119 (-40195604931060624053016639/10679500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2999686778367541719001155669246843253849297654105538887163057321957157930246402593005726006530629529865971370665438876883376436365831541736381678301157871494501124589271925952166478786298820103596973721265995057318433842170991742275601933064433795 (-19944110874922553256025393/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2242919286192298023978132386048630161157492283740743953236987693342230785473652713488088830371152386506482453832826928820255442388447899599218081511263983527061117811340231800684291630009925732208620432520053233644645930471726625112022406258475287 (-40214248524843199293339247/10679500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2065733811284706326710115988930680331108543390901503796306845518981067294753256002350941525863123294796021508076835316782431681448499215264637541780408842469499629208921135239276189242293735976485018291155683225769444875538523979749766540808909082 (-80358382717758368804277/21359000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1241553188084743140878177264365798120842841591425971533120385096667745949293990419279370109031674919601946634540366487915901403858866088168868240857608349104639028808053844169268609214380799861359501275802868236085812835277925161030750714846953752 (-40184334070552988936221087/10679500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2737963461118889388169701016273918672307137442779054057139155896141490555392971418139048142270352081186841616680882548738425842014544364951970160840099166005290760491381285732639767257091471607832661107584960874382516187737700025376201770227233054 (-20102325828122415458353597/5339750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2601273202519215966775172365579833196899024482706943311817877284426571960242827729352979400481830464456408649753422037263433191265708194974324456934136884242075335706947044351319707701591423844071260993235881418111053803197235775025722569114300702 (-40065925943835950816583853/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2177514191248337240635850077148664179156279646612307032410858001503154139404978485087967135055910003131548383223696810408427543622608903485483265915352656460598951189750525982274452184839666356784375515226419338139304422960139146053164096066134297 (-20086611214271350939495943/5339750000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1950288940639305885407999088214921122577761452784668517954474543800093677200237988149034722197184770211035977134226838286664838971661338778374093932744204287331881697685370756493638485768616709663422595799735174169142312358678596316529240094277915 (-32118823050272492782857/8543600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1078496584587138875342238641690150345631927289618564550209026997267141278580267479278696322620540752781622773682231149106650499581419477147646237004974545994380356712347161785999900128525026558569328182952061888170801494338162832004045618685563164 (-3084141689785894874035289/821500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2238494459536660489832123858557193113133248662022212810069305316969425680756692349311784031746011021431668104565344644220618447419434799804996154937356904328415101003475498626943482970994357154489942816896402376473286144151926981055688224004759836 (-39941995222698811414851431/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1199788626669959252404418823307758873150839896193992898922096876733261067385025770636766222454735582056725415791708659744326320929289448400232852517978675598041831794077675159744806911452476843109289111976222625470732710820942668631168305331851548 (-39905032807668747858620979/10679500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2207133719734640289404238311584788980447822579963006022822221533815667759838794165800456536631862602013050249753543031974048433467379252958740956443483257404608445922514023779138435902307544246703827027413734546372535986763143299521399007646740764 (-3085272885508509932833253/821500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1125606575400199841157519379097509714857204411402480196146447864058223420493254702834723974519911612157187227037015485960202100926936974728007875221580271590763874722096289491822055187785348416913483512813895398268441281939720345455617775129202972 (-755367188756064162943177/201500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2685050604698683378733421365425286297834154635048293497652607465579902751711590809896460351759529975268551207469478348651083522748952193521657798573879518668003217658703038751689105083051041935320912773964108814518367876283557244441404036923486490 (-7944761541094314471925893/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2195379651246149799890577352467519043490096789726347964215871441519317788024053106967280243756685013644032269497289308953790125855712083918848563861142203803241123508532961897881243210442498911792447691882350373785760555385665564829499489093935235 (-40096958651644177399664079/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1884134631761174999428143278408291191377418879524588743925027396223822887974512072583950243122081171729847275428548182379835047626438775320776067934269435314205491098376226901010128464505406779659542861389726762441987087791364601069178389619765533 (-39128634042706346250938837/10679500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2568874857158803830524705565715718247673412070036447183914774250699906677312617809061188989681793622436853433494886255060499619467765133377620168944897362402596829426598729650090346462492315412729747640503433450350577620077884154931744649922965790 (-39859802654851265472814087/10679500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2044219827374059005989754693699961851800439258557555699068087039827713620047519830266229098982220891539270263901793200839006832219375906047149341856468225214621964934672863215724263011001499145334607330454062844860498775480669418543387462912143643 (-40033983327135849810888333/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2289461427854378016862008732219631687615214804468298326545283512897152831022423178051842496023514341087608204626463435172408053460461398748762735688306385289884091332589300771478819307783564611117889494592747167692200399241159679483169839484850459 (-10000229824936134235425299/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1385769004239068924889634399519869775723516028152048589662282814140436959468305876486949843104098259975793234070156441677438641513281772615455957007439241062717256962001967597728276426340488630918064982181727957955542052710274733475673192479555867 (-4989029106036592529759901/1334937500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1664210935096942115645454997325380629630409256073572192209530871521157679883560609174537331611897074226527907437188509358087007422253650563030604956308878010928374058874358828843276246433911565012572803388708947948990765907902055185757670533460233 (-39191890391861006429749169/10679500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251522628371077183796533003250179434493417928772273718749230604823798946478279678335974793257450725674287523978212565235898439044087726961273284597428522527325132775595672419220200232914369898083598928635700881276002553950963106979729328458064160 (-7998939250840373683363011/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2874976493292203894174553551745585588113052471515052504332901344051215801480986808969281689656992638566875855344654835437769160983347877736283671841970715968002029426627138303836196728558298998877155823895837372829203426449707900553112763802599713 (-40068368072845873621573281/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1989890096027659893021577630669507087668246594456534723919990433135134461321615063289070500524255636964678189576375875182493131983487368139946536589702575791465093596820851985650438204076417298785355924930056271849044786134422526191474848515551524 (-40007538281071792883318021/10679500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262008367583026298870991410709672319148575652902327060463756008912585914003968872025644809078835987890526589198213938375722495990481862442299460004795694342940051169730670418606237782275626513490983895414611991802695523345915320710713576850686245 (-40123674541734958147372227/10679500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3253693431726019275986976089860992486311716379561671516389497888923811914745871966031853062941401050079258282570940194509452108425765864356692273395315242518638762637980477719334120756984492078521786184273480450293844440306326094524039214364320038 (-5002674602581534667224561/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060086341670164565682161358295341042632711958033534450097243446027712835037613565734346712058149291244902467695829157481166079073218581761109898957389272376294741343995992852713973331407300988234585768560570780883551618351545402974333093831348518 (-40202580946210516483068053/10679500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2593590087076655427999574460639423639327398465620101483028698752336934483779217060154348892240676836725646330781553933002024863447643360015103245926854202273920991884741433815651957199901874913582653422244495979406128760831574136289479930904846624 (-4003024284245591498538867/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630137850189690599165322434705870126838732257626559438537047258522321235587378866077780282285771160241159560973679641624745570851355803933734398706334941438077938302029719139484155375357833957434624970317639348787191598400798591610711134788944160 (-10024085348772901865816843/2669875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1824592049897215656757256242182997438448841475547987091073744480890688946598466094195290467702672983970594059172729152369806377264390179687332574537249512589534943860367608405105423555111924704892881443258252466619909012545017696148110640279445793 (-40152474603858554802076053/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 900051558218880016574032452182025877755711453038930705024102310061520661253175075290506665096293442923636605857662001026812013014731470653292500548153523192321936653230152601292373242436994993962589394474366426336537708829073703529494638780117281 (-39963937251883674269269371/10679500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2553200022230711601553716307233653835113278366207569424671373006978774073398192835533046814245093939404839481745636830712143098475704009367030699932495729296969717349716778361796193790739185135361292493107079427613729208305814688533445261296771360 (-9967683089561614765266993/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1621627275831100267187798350501915032732185129107528487631989113239610796360774792252844667089750112664785770797236224605906688869528647176792610274324345336324333144017523951169008619327329356611100081719788931126588093581365215683743217118028064 (-322723391047545487539249/86125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1450072730736624279686952132336097723968483716369935224578591170822562245566023564281899445638984838635208405366825019745060155480283964874015415167148877997880268382284591338986973466157337849659498232460591594636728487542198889464465502503264545 (-5005151098561047851933787/1334937500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2818582959384966220809409194034595760116435114090689855397507402886319451748836928032102609826907445355924497729006090751444956602611771315413691792639809112230585339917123135012257629043720475697848292893245815842104747555037779056680651524411680 (-1542210396129854544755993/410750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1718255270216227206232095910552229132162433949419242376089697953525814243443837655283622668150713704058837525797055405811521688751127779678043990858603724601273029807347723759747752846725393775501276993078370550356450440237500884434575223826043168 (-10038830628455138943468141/2669875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2948546754237746540991503335822568704027274541751357634087303130361099268098425964044250106473491238907117574888066930040318855051153621129818367814086849779503100372040645192575605836273796563075248032407873383001386813587985579673707472923861281 (-1596383934700681675107201/427180000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1451244165428438010054346273095363747701098983744876787715259506715804512097149177838874017883471945150865942675374663741821434812446918605040042460987447530236045339886825041129067681627240890140149142807158806121367534564364359848634430614429985 (-5005117349390375364897127/1334937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1716654816517679017331667332656232652133252410942584918192060501184689246766573357225092467727766096918050678027216923553415672498690780321787819009048627946910118904878953837450605716708822291270351201266739967834263989123826058090343101561057569 (-1544740773443717049613221/410750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 957870223929557678287914521695631416896167979656809700746775230773555284668052479260686603480014162070137820119481229050694995961643745351879672113564201473782242466712692889343866452269750411634934479464375268935147666181048049290191008419934497 (-20107484066707094703916963/5339750000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 986599546442140458882752698566340264078684141719865278467279534294011623949788863175929958145477097625235567948927343884544321132064277529999677318215961120669793528362302901715266377632965675889956245339628379985477101384785807488893239403253890 (-40031085237055708690051791/10679500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1279411647482291038189831770931578287920354345923851058757230731124872773232502603577985641970167098345671315781330909678082135622004944645241380237683051947493624189655707383561141136437577410764617134672581858078482346583593359464120827102834980 (-40126934452250249443259559/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 853167732910977980520807561461966558355980902547552439395005811420212953089510077681175802096656469859398766567880755528074801335349783414297793863408717695037695607716406439515850831905710790130483477061743496173855466159291779460209102230954276 (-19940341355813327357891561/5339750000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2832713836408670210743727009125406355107622653564462156326063262238091429532529284633566449250568891107545180909647960465879056516645436292930624522845698826655673236264490946817915365798487681028227563826532625622151068017682913225361484216758565 (-19960737796363237780731771/5339750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2952018758096629405611695951910856932437005218126243223772766397195519857713793359248940377286739099767207736911233423800975539212120799196128603098681652737143131017125515718421293885310125705361935795579322404721001950339537972112262117928988801 (-5006699946090183093669141/1334937500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2342051562794805403881587680499677187875248949106391674702979306223408120402467339866988101853152804838328893728831878070365537186610094997881489555356704661510989564150942166454494185421994490632545137018686852001970354388924383070613054533538082 (-40040279288465992271473479/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1412146966068394095754007413274421132688773362244034708513658241900559382075289726279774016627509181067920492737210707642899522166108312515997234399552212780119797480894965037688143784696781444245653062543369866599553655578047199793254804835438887 (-9974000306022391163728039/2669875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1700780097438188548202279646990324743327649898202163250668930671293837201788718829682344958739752482565530774283980980305163290566387247071180155451054108605890619865745544659899909885558954220203566493335466286907122534000919122731566105258586406 (-7911661191317221695632359/2135900000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2324401328590971948387386833071153927827370269436605830098621608084034448376452188140394196576631809495192225040549504949776879180748845544425884495072874976635270642510859435217755257810608792451662220611056629903933221703401359261350270455279745 (-9990561285832869619330997/2669875000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1881297209291465359776538877731536436658738221299650548126284767568482111728066872613685918003494933053665091524340194020998632817344242689170105428410951959242278077563168016131091219662665593464979011247329802343907452756343791541786503099150626 (-20097827211259996424644573/5339750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2782620638450974200486240719202851855089736362020685781949461067663926768026684535537838971643545246725561667355186854746386760216634975700706527614685895256480563826342409718114319942302709214989938576688478112579559556069870176844937307539280162 (-10017575885942355792580563/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1826929110815146058137091903613585883276312851348710348830707361485387819340198547317994203072366656546677940309542108148456405460822426282660726921817652648806739703307550863359529517672149399372250077850359373799767684447429610950208041151635745 (-19974900064815203003894839/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1108203526575148692605975517370209396701585712122439488625005463494787214698998473921402483348622470590001910797418913210465760308793809832914388993310382968565814068179448679543292221057558986000463117570317808849164614172486939370261467886870823 (-75896549210159358439399/20150000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1267103586810312945777748292223044952896421513073583462609334575325691440598070050447917351295124050028701070739931028228056642829999372222595686804821331213967131571195155388325902632211354298110841035604674548309591216466933481150866924407583014 (-4860894785153166607973257/1334937500000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3070704283756409490608945395814643765645396127001365702710178905488295225887477317466513852240624000128261433073725500233451633881502871654765643365714831517949027974393919898537750441715991640006867724773833669612615319297070831040134585413165187 (-3983253101350828351252077/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066282791107988397458909162585013386840422756389864215976198367862387512357627299682607424750306324865474545704624151877729594368614454179222915850880270168794807348896254140122409018744762804440096378879225869449076023803756667496831106228486431 (-2009147961445359833414903/533975000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2702948206609817119313330219314750495665808701349566298391130596788163681554826698550869887796317678388663285882555739683485744057788206889524487812131803330409426818080184264294821571776200670601312663348456442355003391953022500146488652770926861 (-40082237820035569586994771/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2701450143398517887743168973566965354380240543905544728591221935725211167767427674863444863384763680415024298315267704203207520006617272884143275889720169861662197745569809081807791842846499486840291290632052130439727720059194980708973611734470786 (-40038135500128092987587567/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2990661438504119312915107193602312448362895448779942936899103717813218672868755495434522729184615983752739916273894581116959137204395825491072224788610638998539309655707462828550825268529015637219420121844814428330198952753725324125628429474197790 (-20074762783805450708573947/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2231405813208950499312718701356344812869355038595555460598030987345622060133208239849281450978556035379481053447617785700511855026930542957582431452021659332907094814129501546864162717441502642877194927239882147997723033154599138208582939999142164 (-40036820960240309971539617/10679500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1827322002728058681654010799753181388142972779368748619399537661864098737997338658734062620616422443659390089480031312044463305692159507241364935655565056353917548446351281533443547669019750770493971555418515211737637592294337597844964653312753941 (-8043064979839884498057621/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2021352080251948237344682134881113348659004490029249932849624910522790994019667328497175598241565540052311940342134057800643859876898027285059053266129755140796550881624217985809553202393811284430177649879676095060646430054947541864923090629353749 (-4016918678757845890643729/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1784424998877733907332566815879402963058895692695856909282078985430091719473749586826581819432390946823341340912238547678973109332415210956897422531531054733980757540049033434550192615720968457548394373083390275405121458776261672880019513207107861 (-8042005553471267456485913/2135900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1708381165046906677481037197751833975810459650580579652500004948190329990872652315913930390226046991937437203219102229627116880748712618392555472841740801718232756805135273789499340009358093164610868803765827379279755509924682510476098034844893461 (-2487312826499274519074611/667468750000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2845001971178143916007452549811147679510221530824944633729303085677947172093946794954490859166332382004893865448292146562238892660546544880559940863341110717396738893831658634701088740686268649649509046632183380497755293518107495993238643441824015 (-40112571611788942389319881/10679500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2748728657857597142984618963853699669365916152299801350599143137410488899067106534418322660586222156027218943963127130206313922615876030277021098542298354827049864483988312020032214256872935879592348746195932933220493960926592679032216099287187725 (-401405796767802083099853/106795000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1893120927274461319358120079586593219218942911206354131878155570622549402490778997507053349640443690003517100521316582326767080602458531222627339148384776155434647782573307780895286241639927136288157398940390227910855601047000695981880352286449943 (-2503619673399733687038147/667468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1944963879941366859989172721098709352587308854904368396733332881482775563155070723572693382731053132254050821323579355125699042303972135207317434882319779698748970742249735114732969045653995200359874055568799960452876685982250027866728528554266907 (-618449507354096624292479/164300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1842511583324570125948652520893624176565692115392143652761576532008996753403381333866530962668975047863898292415682526786354298082487259646984246097235871130638115504628589163810532181507117883179464690155664227052272670994162524112806912316535054 (-39898662438963773544241171/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1024710426651677412396805920502593322023983485996275137316264251709395730024435536097659795271544692787094103169908382450978130423068311735667027367511005811449480437776600715964714000774224081403093618829148445672588449880760428712632911370613006 (-39480404432048941636151129/10679500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3010134384871953079665764024310123801049286650960722898648614341237006104079421222271025766537671973810805331101681127784669983667726024785094461972082749707488209451295228953327053712847832719213889381898519041409247172794086680835085390903669010 (-40134082471274018174298543/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3212699599010723101139660511479839989041435667182667172525022299739939108745064694255266842544112917465970798747029234232738792592512692033067661010688983243577418807862591969874720839481954925818408028323199170793700846475524756121357541733691683 (-10047975738672075854650133/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2422113031603030818143441193050453823468825788051802223398141804175978465709836081045984347482019973724001138938976293859743336393032613323065802509928881078242135308553480571452069309328174683280920018084573780954142247318981340674867232445149476 (-7986673147231210414369701/2135900000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2326212267541989413932704234744063454245158173652905323099606417779050663425064298295583463497927075515582608441994197401766319153754888792412668698831594444528601356486056601076820870577564566425024043446901364572819636465498718896907553410330912 (-40037744820731318585121913/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1590460116823084016126753483047274280473770614358383732573041005838928304975286102394726102842644456532353679592757800179986755486074129981063648433548965369714207540642158822984824501788232764691825984451274416546863372401717583093153215187734817 (-1983369110535533800844737/533975000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1214415932158804954446617593174012718709343713084846278760048465537475443749319489655940466014772042023347387923693231917530952407521264000639406193141230585653430209693661992832244575010019946805915513446318970673941923568317422918666645607846180 (-39493676807025897143582307/10679500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2258980292925007531311752125830596419247961691131758571960240583544030226306544383043650667964498740143703683516302738052706089943113221148465327941916957862679965613696097243875037351423170269485599189082441938268599896566549233808724126084669728 (-40229494504327080525920177/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1506870148361815980795181012233215232926757874924237224184881986548932767575194733082345406876548543990706819251909854076150727337259934607640621674087527308265842013936391220178705255262995957690927999896541065890244755057854784684863771828642081 (-5021941330269766277645551/1334937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1316101485256614239003156799475929852385012810499074097035321142555099971973097897626577643234929274101185672076620647397587136442019731240046216788261546871836408593802976892081640449288350029282924119208110860211394360073633126464794130979741988 (-40124559569315522016992793/10679500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2746427437517244003036580078847666192781011203615848811724079743978211340886826303751252720858605497602068205669499273787657949704355743042822084591466550960308648101700096665757836821059434629582612673525687054077269618705593016027263445710639233 (-39712355673693038829864601/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2508052250946114027758847008142034991300349523958062402469513369245798699592784094659141616555612454587464021273897148809750546646353402211347471819873098336895139709482509030032476015217694523400474275002959578557776605458083136063563092411085094 (-40214527490091078386739409/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1454560148168364059571598001670181479762859026457352625529780715214890800819986447871305339369366031497231785278892709950001348529878765945548478898461261458099524616756285191722024703562420473253635715317403764508698247177545619253735312847761682 (-7815820516796496616078111/2135900000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2435755502616457664718743453002819078388520505423707754725217691940591089306210100918223493578684575922738494542384730202201883230741343488108764219865197732202661180197445786043134372207641449975777367965839365981821431743374295958971188749185312 (-8012946390315793218382881/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2275824192274158113973181017246864759384281816959430704283424243148464754477737098803441776010940772882593909319485078903346858317300947088921667722354740892706623720998208608313428240809591188373525411506107442699992729655132908264883714467209505 (-7991269259267608258053297/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281036376920884193261496773733535731122869584543115737551429362415591997081828619629540309148445807580791241856621589149597299637637228587812963265015548511977854933916670921682336094605022702409814209394411855891405873443426266106725453764509985 (-2498715995103281097213753/667468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1258823475700558740733280897276682802092552146843454633335442292181320444850496686396233900492397034821788231305178660946937135832464379390420724493695414922983226162803405289220970866051439113794509137542923384883635906308004633790147111652819236 (-40182893703121542156220341/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1435735770391853884746824792947361772979958620605035687015014144315250939714331619959364514108460653049104448413150915567042936722270019826980319894300733816559079423723405038591544530005453679025736108026327985799132887214080122829792890477048082 (-19749224702461819161967481/5339750000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (6201/2000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤784) (j : Fin n) :
    Fin 784 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem supportThrough784 : ∀ j : Fin 16,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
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
  by_cases h784 : j.val<784
  · let offset : Fin 16 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough784 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266061191964716482870366107116770823355896163182003271372845708117020532216220791611980668610977871215500979471492256719506606220307065058312850157979170754231439397039011454162778200591204059517399564331927411161054657063176897774756370704941185 (-40173525545708521748051787/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270035719270684217038872366840684159214888841625444502356826044532686428695450300892018810857602635241134542425231185183977314887952173265215048869043761372762080405558733613451722301566310118427081856350865495771394227803309642663619682557194498 (-40222412098209547088688309/10679500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266061191964716482870366107116770823355896163182003271372845708117020532216220791611980668610977871215500979471492256719506606220307065058312850157979170754933403459237853434396795028242556274163229546980371634458449044698834036807240420368760961 (-40173525546575727651437739/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270035719270684217038872366840684159214888841625444502356826044532686428695450300892018810857602635241134542425231185183977314887952173265215048869043761372762080405558733776488584551133652473353430387540736580838806942125067263890851166635913474 (-40222412099076752992074261/10679500000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3256989696938891457384664410666470928284532970100959843786266101960110719171143599863112058810600463958045001749683181674346875511397374832400621400901848151119346107428175319715268177563033576958735169973478001671256609837018504906386220237418753 (-40061943088023757577216667/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256989696938891457384664410666470928284532970100959843786266101960110719171143599863112058810600463958045001749683181674346875511397374832400621400901848151854231562481523618520481725468413492157487149614407530612564037501947324341362757532086529 (-40061943088890963480602619/10679500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 784 40 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 784 40 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3265175101406153428372604562436575177187444509318243448664234225898636386322920570526538673837356424405302456655341433229185653560615084756889188883612154936636957446391998492401491373369704591235835401355274659183575816277434209327481352239411459 (-20081312759410822604772963/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265278143066686588633323669171192199430258704751386354884843987199601438906169463820764436444716442000525272524658318093206539614956554366585228790231889172193900308572409985272440638252462268292243426102157395621450145027965888258771817579114755 (-40163892979947037004121441/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3270609897825990266437936102729610461803478123134267380666526623710603918930667818566562446353357680907837988103991199423252535416510031924486956776042356550763375006321398699009221234148256665778272306744038999776136400584593913998739081152917763 (-5028684438320921872889601/1334937500000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 3257355708418621127185231976816475519486746709866074012367924239136960303180403013290370455958367976748159994074152341384999901878976560438671173564999157056314521555000779301180115963414548986993536247982013398025928936355417705484633541639631108 (-40066445869537083090092697/10679500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 3247551278790738181586648109839789351601278553595334392771444920261098817029141612824281972703684967771693397823334078230797126668886764317007132563598737254571889003487398698324243338547904031745894907407315654632614457224074498585072338042056964 (-39945847583727877056423441/10679500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265956431206712449469625010195467058259701527158596562365682409452387029877366185675701513733286688128981366686367245666291848769059888655618422067938756078269629315638837072897666807696259706383609422187670254583985913316898543244983688228839554 (-40172236248966755733097113/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3261163457222972304675770599713081576989146303248432433391323414036344869454615746120631612540232802308434717032264015722906507341524504648216253938558501084217631259903186440692772417446698161626212396548457788341828895191136853608921347728044293 (-40113281060771080308937437/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3213019976266677851709091793364950583356041437580761210263417141781811047483048540829546657309808110069824465282240856220740864085168976435246014484960002145477279535061018611005704659426875303841273325088585957290513207735539290222765810973487234 (-39521102175052884153346251/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219476437522902278837869136227047094599849313600450725688583055615298884145032781882451627712428603585165893143983466476874535051649256839490780463350412026716169933776911459532358979340669688654473674885235340505237702260014327153511631051288706 (-7920103630935113947733133/2135900000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 3208408914051684417728121583455769165755499204304900380797974422956590988926790868211395678510495701261176616437602731800879299772736902358974597156019724226777337448357544640488346251766740746303271098153635522391853353319683361173769010358227074 (-39464384695201510543191027/10679500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3263970795486940283606876676061832447773447318266907827195804316032369011968453425692462515023062052316266481842368712181713506555635534027159937123236814501116567003428412475411140756858922617318570317054737811757593912546412509520922879472922884 (-1605912549277363606892889/427180000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3234510465845222269137021964547768997245134297547311271013598461194767207523507696504927892658046930196601075527763759499091050837136173717951799393835694687071859692968963927812999914888790159082328915892564600287720079518444212807043613909307522 (-9946360337068063983609687/2669875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242646928128423904005496741785369844459172535693473167185321174163018604212255308758989729014951622830977453314366656368957773613075334022654368613204617721026019140014311522074120553232344624228613071573198401999873873118056555219767641167065350 (-1994276163243446631558549/533975000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198855160091387443324636509082927310845500403094734841180382437929241208488758064885747626770945592536745577405726383721685380360107084097138361888357193672336326808589774971363046413682116796867807239693616762729280335510548106909630155599405186 (-19673435638456723429572453/5339750000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3270612710894578736328653206488874262717899312177235966795222199299652570587315622199751613706529070483935902158285193131464395287684591869031782901339981769730243357663267582462485933612549185717179897273146729695596644609348618275146360482132230 (-20114754827217963495386913/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3240716642137830463962347510740157266443093396891606367619165092195247024667771881594604717769429058067383564614474214924194994519815333513964570313122136914585466591633715866162964518018129381567856307089377795507321965706732381335390208325021958 (-155710077344981737509819/41716796875000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3221591760914007411996130643537887615970877780664049411672578496502987269671292191478756861560036159446645291150318492223208486863796774735937412531715345081405548665715617680692010612665988464999420400553616844030119643876364371125391080650813570 (-1238329299306615269426289/333734375000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214139369189597549684183205353918493519263550832980668055429541387056906222172342297463712897107968081099519523024627560031452791437975262654967000236578566102515922706617206863858959997203849787476713857154312344586168378643250411135541889822849 (-395348715961111427697693/106795000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3243524839950534102455113857857617819330496782685300572346618809352894070735374945844559330138608076003138753635733503312026974490995276192372174768315308636392432015798365234603393817275958400042568654780034825456525451812698441112290522213347596 (-4987040295573630674949021/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2633998462915358374824232251371553630255747881309604953886730496694132464054928539665680192534354754116370714540509866460576305201596675941637198513415295359215589937190251690825966252755955317614131838136799711157906269474013472617185624666099980 (-2010254198505141404965849/533975000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2647891270986263980020919969902322273249652804802585766228070395392337264621021776308177549828420429795474627734131031953039512684353528560777501850021767026184091902101863477400373933142285134056297066368948822602987582269004801610332000231243906 (-20094035753032862789946823/5339750000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 784 40 4 :=
  .split 2 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 3191962256452986464718785329226339816707496785667838779824189305188979521447718132886978009350635301732591015326179352271938898652112821923894023052289448010976396813935655752720939248700577649492376009697011502961165822862353149631949706198216976 (-39262085833546182118210059/10679500000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3214032133973112721375018867689792832101315974483199737347821222606741468314237886678130376692020351445161008862044920247744025226555704229169348570223859729536901865521226955695186005558458513656643419376107265266110529413688814927479922630816006 (-9883387970459823984296739/2669875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3181783714749715083447426994183565943068212507402430585729529344098911603406377252621210359621480232082233362305616911807842152324146661007565069156065768238001899793919624299434369013283399860723348738170170715338267390058170008317900921560649857 (-9784221884143621277175549/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3013754647864241517881931326607038956303352642785524149286439961148824955814779235218440926502237056747711355307617040141408167601729118606285027758075791859556393248233296185957179498175104885064436151672035090708932170431306108317356433354887436 (-40215232376271040064050697/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2576997436427581521407754404309039421042315254489313759888319198557396761956408099204236039901606875256689035731491504144101905133102157879659421714809113329549555225520197714342764218584524625409388223571723817004865642125743405035968999024509058 (-20028100714993345246915129/5339750000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 784 40 4 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 3266003185448536916083877881971854338647268219434090577294563021485074260188809000984975272140142218810716778865662762622875015712189205595278892670357735295421939423278785518423061852854569249317057339143674663267567465190352103231291019536859265 (-40172811977385126222242121/10679500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267319362938020654287504409139026774114665354819922998266749102896756225924511981537152160491283973801335804515945137551163634518711479369716058385740913610249373038447187027487638188009226621381126067888873270018233107390786997211584608036053120 (-4018900017247983912376281/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3229858952745797824236447129286807124627311959731004795268351503327453412096802758721951213001374534212667131138786344267710662174720372932382364443023897764355486316371788294495270255081985367090673763950846899832446803119537895866509687610372373 (-39728225750427065505442071/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3189981960354146504923890556360898722804992602455981236455593061821520733990145475061226189720213492027845830522820861463749525920294339761297024289762531797732900750495865112801497822640245141774568783712330663127643891923401944909785935234691343 (-39237727350930037574477973/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3232392615901772845055079446807734329651245847675900541064170927904130338193725311443043572372097576371469354132016370388493305353719016900057970874116520095811327994263687887195248759563654992600452543459260066974390044112515148042570926067249426 (-7951878111790070012659197/2135900000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3262799855686822995971273028691429623081526436187629009690135306687801675837256414700491741688415546633199173129584796728840450157504109268203941380342234805531403307145250231533464310032189761090204439885612121109849769451359496084372761007321366 (-20066704462215133135861791/5339750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3223844247445751810049944505775757200914014772734097664024794539483872139956167444681159179428617641947250249330409987343194503647780419809050446585363693998332115330552070431390172639463644180691506783255595822724380207152087170493244943002202391 (-7930848774790933246375863/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2341156251622534057690256826596105317900865827834192747772187808240506459627725487757243505886827916645933422154506022860538970127725039485852849622032602629252018237547782504753094451359798676075829187853556310218471870454909922104824532296741144 (-39947738809227533053535899/10679500000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3232679965648739275649247911680229007038725272916762775784757651240666360472152279922343503493794036107370270989548799048692846137676954961065089484856197064054289686606537218816738110149427487752474957543739931927992220559435546204037675542868232 (-39762925810939564518215733/10679500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3213194021862148252340938629697698638932988232761036801882623615965300064329933759996954911343926884847252254060711720961625121086938927311818696345487135728111743891952687298227591099807017840727913825860678873874121159901741204045366866761183514 (-39523242859736404971300693/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1617323749734891999435248401897396055753339858666643059369460415726632907509136744593646746410592704815866244455195876746068507542700663439895148619817581189260544694135667500812637787013755884384808372695948396072334152417068166170730541662818434 (-4990777713028931110896913/1334937500000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2834699967020138738962504404926325747959902727677225828552094692943331927081425529762679579315457469287859125598114007395053474258449273730976089396212625357164489184544041391325818949596495620158213139294487809391795421110118818100021587593883933 (-4006854944824480651722857/1067950000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3247421304603159894698539710366745277593552037261780995976332618848024000429291345089775450862569685213373165306460369660510211834881233434376279102954460234666876155150421388504326399381429262149090483374634497624858585463152921374237572141031705 (-39944248704020575639060593/10679500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3221062773784642777317022147986101737923877113385369291669976895266966973828169538179060668636872605530308972601087239259631208450765869278067965563338549040168455310293248851496586760755528890006710999353962324867548217188559041717298170543698203 (-39620031159251385308753973/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1628431802231334363780153137395465263731668210264386333641267360429317532922002983046800420847684440254046251854910664777475079500611800552011452984045177313995196325386255720658190795391961787692731870829625131012977693069500301450501141823045916 (-39965302202095135157449857/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2476271816938792916610598317752556213329600973782246011533032437349562140555887408214055468300673400856536818952509577365922698274698897806482433034901695679025843132321921712948039755725306481762543625494725805092381315696008800099963907306914076 (-20046315852316561799210367/5339750000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2953571519863823442392725579008984112568267422565981121888784521276097917034534228605561371082178003740451035877709887490231050973327636609553054141299370226521697249698783914899825809922964558440772795432939410727177693405686153603234161941070089 (-4006311445962180559021537/1067950000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree30 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3229097653035468928829410144478673658596143717443838987408474657284145275720382807484302412146077399466900248349927352357179944487003872140215864091091942488323716813217103244213909979867154040334341418695047155449596791347648990241673125597741344 (-19859431260590268693338829/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399815347621068314706490948992949873528452884835990218812747493247644002585572362152481500269305311120235276482220189751947284543548844063035863616632765768335730616522202002605087354661376431382228217286037944034980420410081468275893971686777121 (-40174225183315803417444357/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2819431047470647929569541365045486160831909709913500486701692295581379751239696321317188333750415005409588910723846278565210371514711489163111975671149261007437974819893530318499812730934706503268524209514617158274683639240932696059160058688192803 (-20080378720062922867648827/5339750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1800536198047209136856989816947989310011127433925661469765471368464795569216647285533866008929405183480495262734328375698103019470367960932832644432623540571481725335638890256450757962684494451405734801844070346199990665500608501222813028851527972 (-39972725915748209760563241/10679500000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2854158769904233900561677076949363684670610639499223756858336946283645287380359806111283377656274971273607104859913164850235625102571040585798679299203151308132635582669940586350528048243750475282533504088758093114125772358529667958874010055606546 (-502805485547751355499831/133493750000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree34 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree25 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3187223850790483631635106625722454510163217903635864617269526746353183157786316236522229562850501425807781257128380029326361057799341813423558428679230231191278186033411288134135889963094066517359703564890024758404027214954402763776225109112676618 (-19601900954610603583613391/5339750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3270430668891174781861783856521122492980037610465254477726080611176629529960050089163747922924901955049301214357325055975158358130050614338784853783965294137474427131733727600895500239334528739096940649675223253677997414459349400866139109646307458 (-40227270998832078653895777/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2853202665194125674479452539088227749421499085065130598492577038853933789059636880269050803004924208117557090750201607240379770579552742044765404504861453330640467421885430992579150001057815257853942373797719836717489001018501021916835619298648329 (-40131154532977337740172729/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252741807088107736013439220656446306414589684817555508675493799547564603244207805965206583861464201622901034689135883277086395168316335530720481068757566247835056778250173533489632041349734341368598351612577477525048912172214154412138196297097482 (-20004846446551945727611101/5339750000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2567028780897357510663663878842646008204514804428394369107579954939948754614339088234435615508712912015974280839048755303633054503155971947757909610131602177767088362555808028522377239956717729656006286076163055974310455568144856587318712936739090 (-20035460660981130422143339/5339750000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3249851379113043141505813793091918623971345891023418164265716242822684736713537017057688904991306865879459415378736086518790024214598869133320864198671373391126196167829098176855357281503796087020254044987514937829256546311132245801906031071228035 (-7994828044038201435827191/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3239289348439086726785758343593281250528026536690604640416739855549469961785595565806612298009636190211159775821847582363553187355946361524010847427175986884072281611284522615582913949932985927984064580936741707578576434270007847651777739165233439 (-39844223615599711980573639/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268945785427153159379700001701291697271128693089904667435738414163793372424211720752854934710398646930332574600237190365637563410162724485060770414797854637858800644501425812465436411827016341482897005293730501066276864093010415766958977573609759 (-40209006104074199842438403/10679500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2959603989171069420076305174476934735859736375607114983901242902425041666688828245006677073632112703573630006660059786670688139152664228816221904114136876740335670970016258361756249280748050414436580259577420738701470113612775114642535745781199119 (-40195604931060624053016639/10679500000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2999686778367541719001155669246843253849297654105538887163057321957157930246402593005726006530629529865971370665438876883376436365831541736381678301157871494501124589271925952166478786298820103596973721265995057318433842170991742275601933064433795 (-19944110874922553256025393/5339750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2242919286192298023978132386048630161157492283740743953236987693342230785473652713488088830371152386506482453832826928820255442388447899599218081511263983527061117811340231800684291630009925732208620432520053233644645930471726625112022406258475287 (-40214248524843199293339247/10679500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2065733811284706326710115988930680331108543390901503796306845518981067294753256002350941525863123294796021508076835316782431681448499215264637541780408842469499629208921135239276189242293735976485018291155683225769444875538523979749766540808909082 (-80358382717758368804277/21359000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1241553188084743140878177264365798120842841591425971533120385096667745949293990419279370109031674919601946634540366487915901403858866088168868240857608349104639028808053844169268609214380799861359501275802868236085812835277925161030750714846953752 (-40184334070552988936221087/10679500000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2737963461118889388169701016273918672307137442779054057139155896141490555392971418139048142270352081186841616680882548738425842014544364951970160840099166005290760491381285732639767257091471607832661107584960874382516187737700025376201770227233054 (-20102325828122415458353597/5339750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2601273202519215966775172365579833196899024482706943311817877284426571960242827729352979400481830464456408649753422037263433191265708194974324456934136884242075335706947044351319707701591423844071260993235881418111053803197235775025722569114300702 (-40065925943835950816583853/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2177514191248337240635850077148664179156279646612307032410858001503154139404978485087967135055910003131548383223696810408427543622608903485483265915352656460598951189750525982274452184839666356784375515226419338139304422960139146053164096066134297 (-20086611214271350939495943/5339750000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 784 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1950288940639305885407999088214921122577761452784668517954474543800093677200237988149034722197184770211035977134226838286664838971661338778374093932744204287331881697685370756493638485768616709663422595799735174169142312358678596316529240094277915 (-32118823050272492782857/8543600000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1078496584587138875342238641690150345631927289618564550209026997267141278580267479278696322620540752781622773682231149106650499581419477147646237004974545994380356712347161785999900128525026558569328182952061888170801494338162832004045618685563164 (-3084141689785894874035289/821500000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2238494459536660489832123858557193113133248662022212810069305316969425680756692349311784031746011021431668104565344644220618447419434799804996154937356904328415101003475498626943482970994357154489942816896402376473286144151926981055688224004759836 (-39941995222698811414851431/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1199788626669959252404418823307758873150839896193992898922096876733261067385025770636766222454735582056725415791708659744326320929289448400232852517978675598041831794077675159744806911452476843109289111976222625470732710820942668631168305331851548 (-39905032807668747858620979/10679500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2207133719734640289404238311584788980447822579963006022822221533815667759838794165800456536631862602013050249753543031974048433467379252958740956443483257404608445922514023779138435902307544246703827027413734546372535986763143299521399007646740764 (-3085272885508509932833253/821500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1125606575400199841157519379097509714857204411402480196146447864058223420493254702834723974519911612157187227037015485960202100926936974728007875221580271590763874722096289491822055187785348416913483512813895398268441281939720345455617775129202972 (-755367188756064162943177/201500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree45 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2685050604698683378733421365425286297834154635048293497652607465579902751711590809896460351759529975268551207469478348651083522748952193521657798573879518668003217658703038751689105083051041935320912773964108814518367876283557244441404036923486490 (-7944761541094314471925893/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2195379651246149799890577352467519043490096789726347964215871441519317788024053106967280243756685013644032269497289308953790125855712083918848563861142203803241123508532961897881243210442498911792447691882350373785760555385665564829499489093935235 (-40096958651644177399664079/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1884134631761174999428143278408291191377418879524588743925027396223822887974512072583950243122081171729847275428548182379835047626438775320776067934269435314205491098376226901010128464505406779659542861389726762441987087791364601069178389619765533 (-39128634042706346250938837/10679500000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2568874857158803830524705565715718247673412070036447183914774250699906677312617809061188989681793622436853433494886255060499619467765133377620168944897362402596829426598729650090346462492315412729747640503433450350577620077884154931744649922965790 (-39859802654851265472814087/10679500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2044219827374059005989754693699961851800439258557555699068087039827713620047519830266229098982220891539270263901793200839006832219375906047149341856468225214621964934672863215724263011001499145334607330454062844860498775480669418543387462912143643 (-40033983327135849810888333/10679500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2289461427854378016862008732219631687615214804468298326545283512897152831022423178051842496023514341087608204626463435172408053460461398748762735688306385289884091332589300771478819307783564611117889494592747167692200399241159679483169839484850459 (-10000229824936134235425299/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1385769004239068924889634399519869775723516028152048589662282814140436959468305876486949843104098259975793234070156441677438641513281772615455957007439241062717256962001967597728276426340488630918064982181727957955542052710274733475673192479555867 (-4989029106036592529759901/1334937500000000000000000:ℚ) true))))

private theorem packedTree53OK : packedTree53.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 1664210935096942115645454997325380629630409256073572192209530871521157679883560609174537331611897074226527907437188509358087007422253650563030604956308878010928374058874358828843276246433911565012572803388708947948990765907902055185757670533460233 (-39191890391861006429749169/10679500000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree51 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree44 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251522628371077183796533003250179434493417928772273718749230604823798946478279678335974793257450725674287523978212565235898439044087726961273284597428522527325132775595672419220200232914369898083598928635700881276002553950963106979729328458064160 (-7998939250840373683363011/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2874976493292203894174553551745585588113052471515052504332901344051215801480986808969281689656992638566875855344654835437769160983347877736283671841970715968002029426627138303836196728558298998877155823895837372829203426449707900553112763802599713 (-40068368072845873621573281/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1989890096027659893021577630669507087668246594456534723919990433135134461321615063289070500524255636964678189576375875182493131983487368139946536589702575791465093596820851985650438204076417298785355924930056271849044786134422526191474848515551524 (-40007538281071792883318021/10679500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3262008367583026298870991410709672319148575652902327060463756008912585914003968872025644809078835987890526589198213938375722495990481862442299460004795694342940051169730670418606237782275626513490983895414611991802695523345915320710713576850686245 (-40123674541734958147372227/10679500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3253693431726019275986976089860992486311716379561671516389497888923811914745871966031853062941401050079258282570940194509452108425765864356692273395315242518638762637980477719334120756984492078521786184273480450293844440306326094524039214364320038 (-5002674602581534667224561/1334937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060086341670164565682161358295341042632711958033534450097243446027712835037613565734346712058149291244902467695829157481166079073218581761109898957389272376294741343995992852713973331407300988234585768560570780883551618351545402974333093831348518 (-40202580946210516483068053/10679500000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2593590087076655427999574460639423639327398465620101483028698752336934483779217060154348892240676836725646330781553933002024863447643360015103245926854202273920991884741433815651957199901874913582653422244495979406128760831574136289479930904846624 (-4003024284245591498538867/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630137850189690599165322434705870126838732257626559438537047258522321235587378866077780282285771160241159560973679641624745570851355803933734398706334941438077938302029719139484155375357833957434624970317639348787191598400798591610711134788944160 (-10024085348772901865816843/2669875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1824592049897215656757256242182997438448841475547987091073744480890688946598466094195290467702672983970594059172729152369806377264390179687332574537249512589534943860367608405105423555111924704892881443258252466619909012545017696148110640279445793 (-40152474603858554802076053/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 900051558218880016574032452182025877755711453038930705024102310061520661253175075290506665096293442923636605857662001026812013014731470653292500548153523192321936653230152601292373242436994993962589394474366426336537708829073703529494638780117281 (-39963937251883674269269371/10679500000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 784 40 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2553200022230711601553716307233653835113278366207569424671373006978774073398192835533046814245093939404839481745636830712143098475704009367030699932495729296969717349716778361796193790739185135361292493107079427613729208305814688533445261296771360 (-9967683089561614765266993/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1621627275831100267187798350501915032732185129107528487631989113239610796360774792252844667089750112664785770797236224605906688869528647176792610274324345336324333144017523951169008619327329356611100081719788931126588093581365215683743217118028064 (-322723391047545487539249/86125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1450072730736624279686952132336097723968483716369935224578591170822562245566023564281899445638984838635208405366825019745060155480283964874015415167148877997880268382284591338986973466157337849659498232460591594636728487542198889464465502503264545 (-5005151098561047851933787/1334937500000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 784 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2818582959384966220809409194034595760116435114090689855397507402886319451748836928032102609826907445355924497729006090751444956602611771315413691792639809112230585339917123135012257629043720475697848292893245815842104747555037779056680651524411680 (-1542210396129854544755993/410750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1718255270216227206232095910552229132162433949419242376089697953525814243443837655283622668150713704058837525797055405811521688751127779678043990858603724601273029807347723759747752846725393775501276993078370550356450440237500884434575223826043168 (-10038830628455138943468141/2669875000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 784 40 4 :=
  .split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2948546754237746540991503335822568704027274541751357634087303130361099268098425964044250106473491238907117574888066930040318855051153621129818367814086849779503100372040645192575605836273796563075248032407873383001386813587985579673707472923861281 (-1596383934700681675107201/427180000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1451244165428438010054346273095363747701098983744876787715259506715804512097149177838874017883471945150865942675374663741821434812446918605040042460987447530236045339886825041129067681627240890140149142807158806121367534564364359848634430614429985 (-5005117349390375364897127/1334937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1716654816517679017331667332656232652133252410942584918192060501184689246766573357225092467727766096918050678027216923553415672498690780321787819009048627946910118904878953837450605716708822291270351201266739967834263989123826058090343101561057569 (-1544740773443717049613221/410750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 957870223929557678287914521695631416896167979656809700746775230773555284668052479260686603480014162070137820119481229050694995961643745351879672113564201473782242466712692889343866452269750411634934479464375268935147666181048049290191008419934497 (-20107484066707094703916963/5339750000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 986599546442140458882752698566340264078684141719865278467279534294011623949788863175929958145477097625235567948927343884544321132064277529999677318215961120669793528362302901715266377632965675889956245339628379985477101384785807488893239403253890 (-40031085237055708690051791/10679500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1279411647482291038189831770931578287920354345923851058757230731124872773232502603577985641970167098345671315781330909678082135622004944645241380237683051947493624189655707383561141136437577410764617134672581858078482346583593359464120827102834980 (-40126934452250249443259559/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 853167732910977980520807561461966558355980902547552439395005811420212953089510077681175802096656469859398766567880755528074801335349783414297793863408717695037695607716406439515850831905710790130483477061743496173855466159291779460209102230954276 (-19940341355813327357891561/5339750000000000000000000:ℚ) true)))

private theorem packedTree69OK : packedTree69.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree61 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2832713836408670210743727009125406355107622653564462156326063262238091429532529284633566449250568891107545180909647960465879056516645436292930624522845698826655673236264490946817915365798487681028227563826532625622151068017682913225361484216758565 (-19960737796363237780731771/5339750000000000000000000:ℚ) true)

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2952018758096629405611695951910856932437005218126243223772766397195519857713793359248940377286739099767207736911233423800975539212120799196128603098681652737143131017125515718421293885310125705361935795579322404721001950339537972112262117928988801 (-5006699946090183093669141/1334937500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2342051562794805403881587680499677187875248949106391674702979306223408120402467339866988101853152804838328893728831878070365537186610094997881489555356704661510989564150942166454494185421994490632545137018686852001970354388924383070613054533538082 (-40040279288465992271473479/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1412146966068394095754007413274421132688773362244034708513658241900559382075289726279774016627509181067920492737210707642899522166108312515997234399552212780119797480894965037688143784696781444245653062543369866599553655578047199793254804835438887 (-9974000306022391163728039/2669875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1700780097438188548202279646990324743327649898202163250668930671293837201788718829682344958739752482565530774283980980305163290566387247071180155451054108605890619865745544659899909885558954220203566493335466286907122534000919122731566105258586406 (-7911661191317221695632359/2135900000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2324401328590971948387386833071153927827370269436605830098621608084034448376452188140394196576631809495192225040549504949776879180748845544425884495072874976635270642510859435217755257810608792451662220611056629903933221703401359261350270455279745 (-9990561285832869619330997/2669875000000000000000000:ℚ) true)

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1881297209291465359776538877731536436658738221299650548126284767568482111728066872613685918003494933053665091524340194020998632817344242689170105428410951959242278077563168016131091219662665593464979011247329802343907452756343791541786503099150626 (-20097827211259996424644573/5339750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2782620638450974200486240719202851855089736362020685781949461067663926768026684535537838971643545246725561667355186854746386760216634975700706527614685895256480563826342409718114319942302709214989938576688478112579559556069870176844937307539280162 (-10017575885942355792580563/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1826929110815146058137091903613585883276312851348710348830707361485387819340198547317994203072366656546677940309542108148456405460822426282660726921817652648806739703307550863359529517672149399372250077850359373799767684447429610950208041151635745 (-19974900064815203003894839/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1108203526575148692605975517370209396701585712122439488625005463494787214698998473921402483348622470590001910797418913210465760308793809832914388993310382968565814068179448679543292221057558986000463117570317808849164614172486939370261467886870823 (-75896549210159358439399/20150000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 1267103586810312945777748292223044952896421513073583462609334575325691440598070050447917351295124050028701070739931028228056642829999372222595686804821331213967131571195155388325902632211354298110841035604674548309591216466933481150866924407583014 (-4860894785153166607973257/1334937500000000000000000:ℚ) true)

private theorem packedTree77OK : packedTree77.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree75 packedTree78

private theorem packedTree79OK : packedTree79.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree74 packedTree79

private theorem packedTree80OK : packedTree80.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree71 packedTree80

private theorem packedTree81OK : packedTree81.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree58 packedTree81

private theorem packedTree82OK : packedTree82.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3070704283756409490608945395814643765645396127001365702710178905488295225887477317466513852240624000128261433073725500233451633881502871654765643365714831517949027974393919898537750441715991640006867724773833669612615319297070831040134585413165187 (-3983253101350828351252077/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3066282791107988397458909162585013386840422756389864215976198367862387512357627299682607424750306324865474545704624151877729594368614454179222915850880270168794807348896254140122409018744762804440096378879225869449076023803756667496831106228486431 (-2009147961445359833414903/533975000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 784 40 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2702948206609817119313330219314750495665808701349566298391130596788163681554826698550869887796317678388663285882555739683485744057788206889524487812131803330409426818080184264294821571776200670601312663348456442355003391953022500146488652770926861 (-40082237820035569586994771/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2701450143398517887743168973566965354380240543905544728591221935725211167767427674863444863384763680415024298315267704203207520006617272884143275889720169861662197745569809081807791842846499486840291290632052130439727720059194980708973611734470786 (-40038135500128092987587567/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2990661438504119312915107193602312448362895448779942936899103717813218672868755495434522729184615983752739916273894581116959137204395825491072224788610638998539309655707462828550825268529015637219420121844814428330198952753725324125628429474197790 (-20074762783805450708573947/5339750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2231405813208950499312718701356344812869355038595555460598030987345622060133208239849281450978556035379481053447617785700511855026930542957582431452021659332907094814129501546864162717441502642877194927239882147997723033154599138208582939999142164 (-40036820960240309971539617/10679500000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 784 40 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1827322002728058681654010799753181388142972779368748619399537661864098737997338658734062620616422443659390089480031312044463305692159507241364935655565056353917548446351281533443547669019750770493971555418515211737637592294337597844964653312753941 (-8043064979839884498057621/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2021352080251948237344682134881113348659004490029249932849624910522790994019667328497175598241565540052311940342134057800643859876898027285059053266129755140796550881624217985809553202393811284430177649879676095060646430054947541864923090629353749 (-4016918678757845890643729/1067950000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1784424998877733907332566815879402963058895692695856909282078985430091719473749586826581819432390946823341340912238547678973109332415210956897422531531054733980757540049033434550192615720968457548394373083390275405121458776261672880019513207107861 (-8042005553471267456485913/2135900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1708381165046906677481037197751833975810459650580579652500004948190329990872652315913930390226046991937437203219102229627116880748712618392555472841740801718232756805135273789499340009358093164610868803765827379279755509924682510476098034844893461 (-2487312826499274519074611/667468750000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2845001971178143916007452549811147679510221530824944633729303085677947172093946794954490859166332382004893865448292146562238892660546544880559940863341110717396738893831658634701088740686268649649509046632183380497755293518107495993238643441824015 (-40112571611788942389319881/10679500000000000000000000:ℚ) true)

private theorem packedTree88OK : packedTree88.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 2748728657857597142984618963853699669365916152299801350599143137410488899067106534418322660586222156027218943963127130206313922615876030277021098542298354827049864483988312020032214256872935879592348746195932933220493960926592679032216099287187725 (-401405796767802083099853/106795000000000000000000:ℚ) true)

private theorem packedTree89OK : packedTree89.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1893120927274461319358120079586593219218942911206354131878155570622549402490778997507053349640443690003517100521316582326767080602458531222627339148384776155434647782573307780895286241639927136288157398940390227910855601047000695981880352286449943 (-2503619673399733687038147/667468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1944963879941366859989172721098709352587308854904368396733332881482775563155070723572693382731053132254050821323579355125699042303972135207317434882319779698748970742249735114732969045653995200359874055568799960452876685982250027866728528554266907 (-618449507354096624292479/164300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1842511583324570125948652520893624176565692115392143652761576532008996753403381333866530962668975047863898292415682526786354298082487259646984246097235871130638115504628589163810532181507117883179464690155664227052272670994162524112806912316535054 (-39898662438963773544241171/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1024710426651677412396805920502593322023983485996275137316264251709395730024435536097659795271544692787094103169908382450978130423068311735667027367511005811449480437776600715964714000774224081403093618829148445672588449880760428712632911370613006 (-39480404432048941636151129/10679500000000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree89 packedTree90

private theorem packedTree91OK : packedTree91.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree88 packedTree91

private theorem packedTree92OK : packedTree92.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree87 packedTree92

private theorem packedTree93OK : packedTree93.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3010134384871953079665764024310123801049286650960722898648614341237006104079421222271025766537671973810805331101681127784669983667726024785094461972082749707488209451295228953327053712847832719213889381898519041409247172794086680835085390903669010 (-40134082471274018174298543/10679500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3212699599010723101139660511479839989041435667182667172525022299739939108745064694255266842544112917465970798747029234232738792592512692033067661010688983243577418807862591969874720839481954925818408028323199170793700846475524756121357541733691683 (-10047975738672075854650133/2669875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2422113031603030818143441193050453823468825788051802223398141804175978465709836081045984347482019973724001138938976293859743336393032613323065802509928881078242135308553480571452069309328174683280920018084573780954142247318981340674867232445149476 (-7986673147231210414369701/2135900000000000000000000:ℚ) true)))

private theorem packedTree94OK : packedTree94.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2326212267541989413932704234744063454245158173652905323099606417779050663425064298295583463497927075515582608441994197401766319153754888792412668698831594444528601356486056601076820870577564566425024043446901364572819636465498718896907553410330912 (-40037744820731318585121913/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1590460116823084016126753483047274280473770614358383732573041005838928304975286102394726102842644456532353679592757800179986755486074129981063648433548965369714207540642158822984824501788232764691825984451274416546863372401717583093153215187734817 (-1983369110535533800844737/533975000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1214415932158804954446617593174012718709343713084846278760048465537475443749319489655940466014772042023347387923693231917530952407521264000639406193141230585653430209693661992832244575010019946805915513446318970673941923568317422918666645607846180 (-39493676807025897143582307/10679500000000000000000000:ℚ) true))

private theorem packedTree95OK : packedTree95.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2258980292925007531311752125830596419247961691131758571960240583544030226306544383043650667964498740143703683516302738052706089943113221148465327941916957862679965613696097243875037351423170269485599189082441938268599896566549233808724126084669728 (-40229494504327080525920177/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1506870148361815980795181012233215232926757874924237224184881986548932767575194733082345406876548543990706819251909854076150727337259934607640621674087527308265842013936391220178705255262995957690927999896541065890244755057854784684863771828642081 (-5021941330269766277645551/1334937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1316101485256614239003156799475929852385012810499074097035321142555099971973097897626577643234929274101185672076620647397587136442019731240046216788261546871836408593802976892081640449288350029282924119208110860211394360073633126464794130979741988 (-40124559569315522016992793/10679500000000000000000000:ℚ) true))

private theorem packedTree96OK : packedTree96.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree97 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree95 packedTree96

private theorem packedTree97OK : packedTree97.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree95OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree94 packedTree97

private theorem packedTree98OK : packedTree98.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 784 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2746427437517244003036580078847666192781011203615848811724079743978211340886826303751252720858605497602068205669499273787657949704355743042822084591466550960308648101700096665757836821059434629582612673525687054077269618705593016027263445710639233 (-39712355673693038829864601/10679500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2508052250946114027758847008142034991300349523958062402469513369245798699592784094659141616555612454587464021273897148809750546646353402211347471819873098336895139709482509030032476015217694523400474275002959578557776605458083136063563092411085094 (-40214527490091078386739409/10679500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1454560148168364059571598001670181479762859026457352625529780715214890800819986447871305339369366031497231785278892709950001348529878765945548478898461261458099524616756285191722024703562420473253635715317403764508698247177545619253735312847761682 (-7815820516796496616078111/2135900000000000000000000:ℚ) true))

private theorem packedTree99OK : packedTree99.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree100 : ClippedChartTree 784 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2435755502616457664718743453002819078388520505423707754725217691940591089306210100918223493578684575922738494542384730202201883230741343488108764219865197732202661180197445786043134372207641449975777367965839365981821431743374295958971188749185312 (-8012946390315793218382881/2135900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2275824192274158113973181017246864759384281816959430704283424243148464754477737098803441776010940772882593909319485078903346858317300947088921667722354740892706623720998208608313428240809591188373525411506107442699992729655132908264883714467209505 (-7991269259267608258053297/2135900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281036376920884193261496773733535731122869584543115737551429362415591997081828619629540309148445807580791241856621589149597299637637228587812963265015548511977854933916670921682336094605022702409814209394411855891405873443426266106725453764509985 (-2498715995103281097213753/667468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1258823475700558740733280897276682802092552146843454633335442292181320444850496686396233900492397034821788231305178660946937135832464379390420724493695414922983226162803405289220970866051439113794509137542923384883635906308004633790147111652819236 (-40182893703121542156220341/10679500000000000000000000:ℚ) true))

private theorem packedTree100OK : packedTree100.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 784 40 4 :=
  .leaf (decodeClippedLeaf 16 1435735770391853884746824792947361772979958620605035687015014144315250939714331619959364514108460653049104448413150915567042936722270019826980319894300733816559079423723405038591544530005453679025736108026327985799132887214080122829792890477048082 (-19749224702461819161967481/5339750000000000000000000:ℚ) true)

private theorem packedTree101OK : packedTree101.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree102 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree100 packedTree101

private theorem packedTree102OK : packedTree102.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree100OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 784 40 4 :=
  .split 1 false packedTree99 packedTree102

private theorem packedTree103OK : packedTree103.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree102OK⟩

private def packedTree104 : ClippedChartTree 784 40 4 :=
  .split 2 true packedTree98 packedTree103

private theorem packedTree104OK : packedTree104.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree98OK,packedTree103OK⟩

private def packedTree105 : ClippedChartTree 784 40 4 :=
  .split 0 true packedTree93 packedTree104

private theorem packedTree105OK : packedTree105.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree104OK⟩

private def packedTree106 : ClippedChartTree 784 40 4 :=
  .split 1 true packedTree82 packedTree105

private theorem packedTree106OK : packedTree106.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree105OK⟩

private def packedTree107 : ClippedChartTree 784 40 4 :=
  .split 2 false packedTree43 packedTree106

private theorem packedTree107OK : packedTree107.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree106OK⟩

private def packedTree108 : ClippedChartTree 784 40 4 :=
  .split 0 false packedTree24 packedTree107

private theorem packedTree108OK : packedTree108.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree107OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree108 from rfl]
  exact packedTree108OK

private theorem numeric310Signed330TailsG1S1Grouped4Support16 (p : ℝ) (hL : (6201/2000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(6201/2000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (6201/2000:ℚ) (25003/8000:ℚ) (25003/17003:ℚ) supportGrid310SharedP25003D8000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25003D8000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG1S1Grouped4Support16 (p K : ℝ) (hL : (6201/2000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((25723389271/10679500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((7226999213/6407700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2501040854989/2000000000000 : ℝ) := by
    change (1:ℝ)+(((501040854989/2000000000000:ℚ):ℚ):ℝ)=(2501040854989/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14252310062481/10000000000000 : ℝ) := by
    change (1:ℝ)+(((501040854989/2000000000000:ℚ):ℚ):ℝ)+(((109194111721/625000000000:ℚ):ℚ):ℝ)=(14252310062481/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (6201/2000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2501040854989/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(6201/2000:ℚ)) ⟨2501040854989, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14252310062481/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(6201/2000:ℚ)) ⟨14252310062481, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG1S1Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 1 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (6201/2000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((7226999213/6407700000:ℚ):ℝ) ((25723389271/10679500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 1≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG1S1Grouped4Support16

#print axioms solution
