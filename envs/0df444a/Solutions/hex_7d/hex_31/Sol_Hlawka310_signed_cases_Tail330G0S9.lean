-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:27:37.295189+00:00
-- url     : https://prove2.me/submissions/03356b9c-0664-4c59-927d-3ca7867d71f7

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

private def gridExponents310SharedP101007D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229532679352, 10229532679355), (10460708789023, 10460708789026), (10693514927361, 10693514927364),
  (10927938001114, 10927938001117), (11163965213882, 11163965213885), (11401584055169, 11401584055172), (11640782289986, 11640782289989),
  (11881547948977, 11881547948980), (12123869319032, 12123869319035), (12367734934350, 12367734934353), (12613133567937, 12613133567940),
  (12860054223507, 12860054223510), (13108486127754, 13108486127757), (13358418722986, 13358418722989), (13609841660092, 13609841660095),
  (13862744791826, 13862744791829), (14117118166387, 14117118166390), (14372952021281, 14372952021284), (14630236777447, 14630236777450),
  (14888963033638, 14888963033641), (15149121561037, 15149121561040), (15410703298093, 15410703298096), (15673699345579, 15673699345582),
  (15938100961845, 15938100961848), (16203899558263, 16203899558266), (16471086694854, 16471086694857), (16739654076093, 16739654076096),
  (17009593546864, 17009593546867), (17280897088585, 17280897088588), (17553556815474, 17553556815477), (17827564970955, 17827564970958),
  (18102913924200, 18102913924203), (18379596166801, 18379596166804), (18657604309556, 18657604309559), (18936931079383, 18936931079386),
  (19217569316333, 19217569316336), (19499511970714, 19499511970717), (19782752100320, 19782752100323), (20067282867745, 20067282867748),
  (20353097537804, 20353097537807), (20640189475029, 20640189475032), (20928552141256, 20928552141259), (21218179093293, 21218179093296),
  (21509063980663, 21509063980666), (21801200543421, 21801200543424), (22094582610045, 22094582610048), (22389204095389, 22389204095392),
  (22685058998709, 22685058998712), (22982141401747, 22982141401750), (23280445466873, 23280445466876), (23579965435289, 23579965435292),
  (23880695625289, 23880695625292), (24182630430567, 24182630430570), (24485764318578, 24485764318581), (24790091828955, 24790091828958),
  (25095607571962, 25095607571965), (25402306227000, 25402306227003), (25710182541157, 25710182541160), (26019231327794, 26019231327797),
  (26329447465180, 26329447465183), (26640825895159, 26640825895162), (26953361621859, 26953361621862), (27267049710434, 27267049710437),
  (27581885285848, 27581885285851)
]

private def supportGrid310SharedP101007D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP101007D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP101007D32000N64 : supportGrid310SharedP101007D32000N64.Valid (101007/69007:ℚ) (101007/69007:ℚ) := by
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

private def supportWords : Array ℕ := #[809167770128628566633364035748384443809438534459123772582400490540761447358900286841694425820452668005881996896183238477559314160117030547898512349889587572229809846777656936024472390239706763803255714748821175996072493249299242886427071190949820820521053624610114666260640067638164376690471938828005788080325484742630221029622380058535529919749775343627116363434888537146944685832769676092654073793155732374477871,
  990772732927159005704230287286262994136446654204940593192577517014919332413886354196925188517962458894858206273021831931218673674790351237189264146696371448224125253610145011120011396875610728791502217879282733055228258586685123677085078670876382827676527105212583959319299638009056746362103694973417668150591753792485808871749070705258300182539386229493173179827289690036898894632701112454232352278793640253826167,
  775929500872695763772560944706163745770351335607966832340763810816550308596427960692881042447308924102597276585972968041961141190776948915824197823776698885884003258207826279027457814037427866963659326054219824503351428693287877844367854816132801892217732739940991406033934561211261055887773602218417367657393575295215493763501327798201683791978747209586075599129975015867245311645300563400998008952830828063554110,
  482170461429433936184161900416133894888147614030553533401824559278768165109413353728329220768629131183770690906168891289311007345208576323128610008102074260720960766158459068230692187505647444035409151070111618781391888581337760712956865050852430197467704484135151282706869447580974184129337845359637299956446969477797414411286482171762069631478582455135372591849157077466746772862955069529678467936411986134005141,
  473913096111735001426910581100979975630951538967365352244655064921449610682176076840134167815406544978635233748899424640725734262614454897893848850196975328506419682152979605939275522687808597746538294168920571260860098293624255337604663291322611828814546676578780428039155627605567558024308909649294489872457379581667397001363974083796329890721994096351485410244508276172150161679526693593972306379627839864512062,
  832096683413917027860841341510497839108385441901496255188085625050206760650863712330779891090543008321561323555298752331029200393881918059902835823574006317609560211592602571909483361461071149553072374292040859002320828761949659048471095918340432400180870759036403177037183564070668073375040988210938399477974862008410518689855529002810134763420046242927527913846060904533843852946290976381325651351101816724071314,
  464489786804573267119290022562855996818512821534548798430274403525230758816004883269443492392581565829665283386120601298547438522005973567536821932403799288262243278196400248046660495283181733383189246796158756606385337453443205747089576427136314814288752716381221051704066458987927626645497217051868507523789416362199559604755126816824206551845751283152182182098351632785723965867850017213187344275464588647082113,
  956634390963254738501871160321781197560542391905409741497821170777064184669472442142652046036781055171414591789168204866772837466004913945406946178462734158098592349202320219240919320746607289341864314846872269523218490966025725353438304470430597230491857396452419197847830961766587783230062297370108178503630354720811895249130422672410805564662478293012245924251694372597610385042710322577100428820092422420389984,
  996778398733608794681336210676580110503602111069067723834157613790854887577747078977029784561371535770499043622531697756062597957710423712877323663151182960504192595447635411399179029113941887777590443301453759223483947007668578132416162125984926504897278271284651193502571999070304600369019804523046378389691965775924196441095871861355846393879259354677179520512557977893562140895943515325289886217219137607677774,
  1192577163153557298040683577551708134877063199675979223784802838907821705542974284640912980323378240561280233088566471531539889580980388656960686758318717969450143473700809192293437825723607549648472261340839429209011613400787869625347495350559577259085011158202375966808681607883617633889712949533336256734148471630003212961579162435263151039032865657433490066889105038997141963258027098307745999799016890450480762,
  880793184636540500814703715997768637729162843851217518276440340361149475894467862991137827755417660623483904900766556688895969333856242598489228038616043226231154087533458361490511437227111171750755950500001076694502592029599894897233370662396940540421067899759979320040572629696978119365452264125682941254632993836618314569547544301661861663596434470932347676513862534299472678799943277515920475454545615828448289,
  444065444506321519471539487697745416648281370365451290795302882766186742212907737633896003817965409344241069825105576362379775663811051276987236020779161917036638544911598543170263134487610914558582961943539133568031015644569034090937294456066554189456777279437989878430272929380846517809058029396472717528338530120452099161990739520924068629222593155776326427753020428119138084715012785785471500390633887720174786,
  673727501563687183430839394874799660933983375429193394142329119096677846823547057983694830102271504338096147214074946039571884399551567873410980264345163371337453529933387800695684035030554411224391970924972752314004604487791120616579844919836621801525338396333103758180819050917350232803134532886431973381032193001447773502857496471718300435848400029540974318950790042625267609615982190257130643364461606881199680,
  708255611747606363050218855376170334917396750596047501133604497344465398773879636696757655214422286397087392325775836878152074868015673141470610944591879001316626427748834374021841294585006090993968648585754620652030079633653438595923844878169990168029651848272452194349074552955478648887664533689738019690427825835766179679293676523856189195180119922541502513838809756262785630988302934780225425882576148802936288,
  741923778157275977459122779887423848297658673712118370306419554581986620020984032109842858662089436224145878335398189991542239096915789839485798565468240547653085459551047890678831996972030646278216392664904904361410262409365043987934882447721547713213692248714218947456913825951800855041799957187209363462841005197965613736474770895623923891999577328222001251930418135462837946167489090663352055836893445314707341,
  1106198415354952468452026923583186516819686849673682938137334876283994999192684206963002866069535877104784965378040945867078711073303851848700688308258855326798929052877118731626184143968926716035332791317725257505756722037482481205140342384870277280050697996147049757643800510583390580141676598151763484413145389346213647683099137803267792199233170251193680883490696252806091598970340709571905861718238214060690316,
  715007608197718889516051836940585449535869917835258617357194168782900126285168570926002041049625233028407275975024296048726190999385490734647508869005125736871934610298199130413491276833386988737968403906355260659998260492171159769284491689683063777263337140555509188694906665682963644975460278218461635706259741236469840991782210354754620715425906743999007874026874708679103148203635218791599156271157916326921670,
  659748712687176369565412588689097249495765843407837349015902698323757586067447424028064384564307359267395802136137607756442470562427236735949667478169252375388651079235780160995450222140669415921067480184450715171420719945753967598089096613056886608845219121814981885983189885904916001692667012048203833076118064788662602549962514006706776512247941226209120115124289149979504640000682776954569692597905004778252830,
  1122044244660221186283958809158886328973954385650629799431694963492969077005104312191570909974028869270580740935617860824166600620881949887671311979673013939789810579383588775693092269958577120472571838112622265747177626202111109288803454583476241496152721046644174683166112867566450303390101439963033662728188268530549679201025753882325632208978520188001273162309413825159660458241050802779809961888489966459170251,
  1178879173797159987897630525243868951386963572363433903375984004411501153692962818051638976915988681256609850279148331147925380575193840148485358696425841190110456698017918896455433585123647614799525365570129802444722123676088996907108806087833601543732099150102232967880831661498540446054725775970781781053821832799069329770948128381617127228561775561456722775841074608186460616842415434423587647428269285798212208,
  897006305729587596065053720786959005588872996598001352879422623011264517521730386246408791663934913360589065238127475819772728462529868479157571823458017477533099348925622181331519527835769402542517770825351635886273768116438737840915078714951700156360076372809651500221429286103658954915550713300757629965965450951677043645742784062949302373949898500728968060107889394373925481149822541124376186244105064212974792,
  1134874821395880290389265563801474538637453878684406699673242556675453399422676897571477411209597997171810690091653387738859873198095957842506115111120670859142874057295779524388064377247850331315947445173581677575230557605647565407342006718139661097627598626801678890675988848081294750886991723316330575067575523524896776475307820464127967129721742319191254246771959066855806991881448470367850856339978649296111435,
  645347385509229765723249739756894843792185864028573721483124903323647334868493776414227739332398372420860632474330951545559672512553093847937324599809911081365255758676663013361416806109996786490362527839720997346502059609844287476871772781975801049934591794436964279503995053809875300860585552784550637410083112281697613457628621478654740743168224767273132400950865939844948280278565983079805158869207309121607723,
  1167994718832442058817235560733462260445786989110676013708300793970845084368983288156947190912964146799654715286028020505152432660060914164321656169303970858146147852544103685970127096937141258720512373646828441832205745843971155826393815061783271632725679747853452728515465033929886617579251520142130500259058516763454711935915362793324584641105021253228232640854824786803599439932691612658559693328983718437554021,
  409814375995727742146021959910645371678265255500634930853132910320578213572466668574663003510818417576712863035255644786353289117024743143374248062046247511866024974220369621682231549707647248836217518284194303354642712822396867719712949918147515989887321580948502715792695255792602371011292609343877386248475511514673366804182300456670554979327758247730462976774526397913091367888287049786233781093624916736507942,
  419391310048455231750824780724935593831997160987633917916910020619807617439731848693890330181878862094061835786740572931312160682370777571587100889891180191659393635791754673973978591480178396017492424544652995496988150044002324927226606409920858962041651214540143748558595666157396983974106749186153237768836613023351489896878063623438350894350557826566156496768963593155774728140398383851966129800751368076826810,
  983699176771187265839431309751547721945891463456332525351753538188544803174498043989574311500929585297582475030515433074026371111503848545397903808905898792560074044062193147296650526211718475491476455024558184691714981188186888718119742223865042942458141851263388338060605539604558526277757755901385298587016611192787469971031014122205102281744750269594759513451879768347489215489629124480695850201080266880131790,
  627045982141881831535429908882423567423301545010658852171738647692530701045845007947464149703963665366357508021256477411055817270980980387213735036573680097168075438889149059409009595611502947130809625262026708171533640606507089017208183879017028854259427314882528057606991400096610186269575514459776673362002412813748551941566277525448970162916481372284341526360280203610818506477132013982621055441707681300285918,
  584100580315497509666457946835451967526743240074144830864524084096527302073329930634341703525469341905689981650370429912118183303766283146264360421518541132987464524723094020450966975594029042609745853603698391853223244200571229317101492159393144518810877279343903534254693034288740545037979093664148247126709853010650217878915928307022161671744800423153862107727029216762884566995137818545047033653772014217730094,
  1050808258562122754271905535381923618633433780477346312661562482477745639279891862320933865593108211022499120090483001035791662818055013300273431150266127855469460353273443321913077219103232028632436947445629877561349647787485562538940208493140821179789098186160028179810274843435564627151848303907682442704267710071955897693113165325496874620919669262403604831220832403801041885992527021154993007167840702865136209,
  869694435557139129092970937998370983866003510136202665767772506579992965229432672875038189445510963101470302184558501696556030128054707489296543502865684662811889881746925928736362293219569749263389917543202755243129630564528032335184328089623695478118087677126534688017998800401639381608451140482340601778999497868193800501409073184175735777777611871712955417381235022533172895821807489949042326805647758758869279,
  1054802856918760921713014817179889882378155692446450201837012403617780453887358776302664795002963945089567676170962291675479248258810401869961508840763640188658983784447683537116490845386542476340034407846649829438217545484784829866730886443790779866230413512112747123709242446716834186489880823340745842899894465868121421389152402198985826475240200803726933828221935737968966303258819870253945787002770324545823603,
  1042432964749052592286868870816268330809797388216576656947893699546546462841120543002588798164263180391208570658496151696723119335112629810402224831026545320998736813995041090841189844513766023384968878055673962409410503938380438277900431601575282073106404329777473933828858430049229167588138749204014285179078242996297616448550159090101948861463682831886403809376412220329203116460675917353227247017694151537532353,
  389964340097080102322818403766385404434683095081443662388852811569528403649978167781780594098465319408501298082990227321472504505466594735745518972578196117347003973040719221371106843150295106001074617013028811520255824951453541604620019976843634757179551561140148452178350789191857141879138606191664975942041271073549756677919435356431275822166026580666628714320400241595022489986972857691599189924580179889746714,
  627111628180906703157099172055902484322289628031201637223066273611469623266989366371734666503694600509396358143013198416832868345171461859287854237168629800290374758249470240877604730648993591796823104346435151732285938292689350511341734979272098707245142325150516483565378712553941544106539559474110136190002422683910333352879369290444211932080733796784786628972545430342680189288246454209077413173988262982573989,
  1024814095332384599890928027504352515190896982625812245876369415155242668396536196719932503161086536427339067789530956649949159660396658703552202390543470970414327707873355059718602828357250184909259818084724368896852957187635385039528856252839513365983733451221259285667694334178322604992843035841576194762550100158757571944388139941813925661966022680366366503674529858471588847018102321105058889503220533612502499,
  1107107581485873177311347576287974328724506022298769601330073313416421768900423718662223024116546449975867132070652919644101928858108916919784451979270235755849718234516617217476008944027534747808181502007746216287147021509088168479815735679959809012858988847194446265278662979912890443270256143451932534825631663463365067633096758476218980040742025574991289738890416301000494533220202500412814686723166188920962135,
  1075995611695590728165764541509850868550835504329883944603844279918906979523236050777337198634216321217067818671709438856108371103423916957729200057095671183326914586934684595204236864875385035333473286336689334027952301238453833527704730183750745576581222778536958615750027952008276775070161807512729707539600546547867171894470854739715330736557803665849839695538648153492522723610235553529251879876762395837439860,
  920867196716923729756125976220715854670069686148837003271473937314955881324837909931894595456384793511459443995112886020963426932676476165130139124009409951039787852910220818387091373460573403561144735295814204445420071138878302925386648897599901918498031846666582785572330803917534720667273951383664390389810356170647692380685190976271695168958846584157165447099106704148021762809561494014758660245013683578028129,
  552649684430604618183865907329085656998026022021925551232330994779819414813644071660737394933547298887504307754435516036236555039011132915678641451122676632899237776744001494506787280008392643358026096219687467487313911402097804151799799948347217649927071527582526291899376969063173658163756872347680223246014298866512863029542242090495127999056589164641914862450947332712088697473269644916128937702664369659783079,
  1028065040583336460226175176425429705646172782680798656150452862390944140731312470263013863140768026736014560186381444092968538630943532563811892603692140422981520763789110122132614481570668950130901045823975263179261191555167160208488840109760606444181337388853256261590947645434997710809669419696119010104500962923352805242559423946145499178642759314057005604272859276605297067427746557121433798990491067091600843,
  598975781662808285527113309514162889489384426253209414830298702699485482179850043063341840814176836593798717327833284526943432988445932908933839098656166511318208577165401028248308964127198117445104455462300363169157783907551199261181070498281469794192569573667527358905910264757247898489364147459436168789238316594560479968092170408326726318885765635926552955422249086945996334774141946274431822682275142040392837,
  1069515272847935115643040669166505466789077167576012438057406140549854432036606262041265192208345919029183341066895565715021852050535777094026009801824224645221748382116451377761198160942667433329503193480844493274979855559128491012692392114403458945303946141637947589817102223477299548314239459771048873896101682047878093841258590591741708610563886853486368630465756698202477042564597760216874275576061166484731665,
  608692412815516918343662770935663025863824771875807795801262886136381513444144650286597559063685195140385814014960412876937748298678735577819303267678646821032574149096481294137265074583767397845545171199521923236588488219030299700186729398544917123627463576272567167802326320664819453952636392788866528671936672229534878317590675063492710942569671213660787083606956515830356363286641916947515107810628162382144220,
  840091348371825743139282981742498150885578711806302661979181368175726841692567591274287870609712502101261688540559928126624118448693916065139465915819404515194086832635536904508486493609872713617207667666988052102433117351513036295524189454714542783895389206909055238884856535987476389965982136068494017609896259342665390773732727709764632790129612029432690108365507793934655227583694096593326715796525195438435155,
  859667531866816625731699504292795757804634937977397814776757853218442619186306684501454425492405297227459755436046984432476378053151764808959530175943892487232333079871514877842354095930391672398110906677743599883836099841255295692882493097083849570390795122699931782243041145732832873556406276188637714868661078336728035453438506433471456682260232596608701475067993023411185647827419177343935450425108244139560644,
  396291852489938720414204456005529564500327991133719081531406153035391984332732844739197833492755357226723748643484538774564136624315618808515703383611603692357001939944879022815345626339021952923383081631254959961162593762553681195667745867982606028374963814363798326723972408355250837412417352860608273095442130062432864796832967774137567094998705941405258139625100949127179370315122052750155280718241684659152795,
  754530255201874596424675154674154658537259041392957279030592892500866218354416943700079561976455457913708486453933409521570683916236776595231461968076819141739929028026999970681570907408966663012205929693630548294203070973679598383293420317802504773886276422309862621455473163932213978577839599566029285343722975856626036190665767901394515080333014533430013877475550735462098230032699296110750673789865311713119753,
  541355010604532709362652028951989255343898448239678852762867227975745687823936803882699734744043988165923396539039457714897826028220777580403785445165745758751456907688682197285253561537985963698473163507760601610861053629986130104064796965140917946746309724416976598109763269243421977299517247854607582931921788453731817519529563089235424492145510926539151898523402927379147807114488663079704965043566335410645519,
  595209633441831841401382426444266821939566213957294405613043989501318295782419630398202738993038601075271215310491213451812426601099751239889249698941533320613792182845643029060952255060569338713845612257937787011733720255852671746416920057904971492409695876911943627743242971511398453553011007884821233023608977827955960115737963663313323150281851150619496525351612894642983437771908936919555463192007759760662283,
  440345926351270346425334447685492781907195977871530015084824976657090659099835987856881462680029411492589639639736113743142424818654703317542326537776230350924351859593902286903303400210022283902949977024039979394786541312998414146102146925831163748599086959748080892352340679505844169314408243554427260762761846247862543896686401737417348997233984409979061444583151846817550280322411358223955864827072656677768713,
  30271560912083829681493471475853332842199540681978351565393462202790422745507623437780465985716733600398626844989626411774083167804910339203749199183226666197506585964440860841655018849018848070243251949922049737603508776089550460872338721937601662133547423678389398553030685154772337076196254458615850528187359]

private def model : ClippedChartReplay 64 828 29 4 where
  core := ⟨⟨(44714367239/39063100000:ℚ),(461496993039/195315500000:ℚ),(877/1250:ℚ),(615282982513/2500000000000:ℚ),(85582401867/500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP101007D32000N64 (by decide) (101007/69007:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(401/25000:ℚ),(401/25000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1947117613613/2000000000000:ℚ),(12180477/100000000:ℚ),(795171/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003099/5000000000000:ℚ),(3446119/50000000:ℚ),(401/25000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9735588079687/10000000000000:ℚ),(1709053/25000000:ℚ),(12180477/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003099/5000000000000:ℚ),(3446119/50000000:ℚ),(3446119/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(52913/125000:ℚ),(6431051/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003099/5000000000000:ℚ),(401/25000:ℚ),(3446119/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9735588079687/10000000000000:ℚ),(12180477/100000000:ℚ),(1709053/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8759115066593/10000000000000:ℚ),(31709937/100000000:ℚ),(6431051/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7166045541593/10000000000000:ℚ),(3309429/6250000:ℚ),(5523789/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(6431051/100000000:ℚ),(52913/125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(23351417/100000000:ℚ),(52913/125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(447362791199/625000000000:ℚ),(14947707/50000000:ℚ),(20135891/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5817856113853/10000000000000:ℚ),(50648151/100000000:ℚ),(35941647/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(414936641199/625000000000:ℚ),(20135891/50000000:ℚ),(20135891/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000007513/2500000000000:ℚ),(3446119/50000000:ℚ),(24611319/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000007513/2500000000000:ℚ),(24611319/100000000:ℚ),(24611319/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7676623038853/10000000000000:ℚ),(14947707/50000000:ℚ),(14947707/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1261065083429/2000000000000:ℚ),(26192261/100000000:ℚ),(50648151/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1261065083429/2000000000000:ℚ),(50648151/100000000:ℚ),(26192261/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1042940273429/2000000000000:ℚ),(45691033/100000000:ℚ),(45691033/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2057022982513/2500000000000:ℚ),(52913/125000:ℚ),(372987/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1598679427139/2000000000000:ℚ),(42085193/100000000:ℚ),(11370153/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8759115066593/10000000000000:ℚ),(31709937/100000000:ℚ),(372987/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7166045542903/10000000000000:ℚ),(3309429/6250000:ℚ),(254787/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1704612107139/2000000000000:ℚ),(1259677/4000000:ℚ),(11370153/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1743495767399/2500000000000:ℚ),(52678461/100000000:ℚ),(9773643/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(447362791199/625000000000:ℚ),(20135891/50000000:ℚ),(14947707/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5817856113853/10000000000000:ℚ),(35941647/100000000:ℚ),(50648151/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(792940371/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(792940371/62500000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(792940371/62500000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩],![⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(17599498073/156250000000:ℚ),(17599498073/156250000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩],![⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(808056523419/2000000000000:ℚ),(808056523419/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 828 29 4 :=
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
  (.leaf (decodeClippedLeaf 16 3350580931688469336434410089949724064957515757848209645052011005822999730904493781864970604470543265988474031065853547843909890133323261902781096886427285288056057021648564024620677245560432801601774186902440907963245875177293190322158730549715200 (-376869972999132491685131031/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345069921947420049967508764575107549543010780741278998769680254283617774483354421933063157975205827654640193407672533281865476085054741460097986186931973316900955479266395413942380781722319486771319246291080914367721142815046192953855616412868864 (-376250090877400461873493677/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350664412103537166513592689412065425465901589783964640496656515818372598350501352936604145479024832988611051038078390151368416369392629074010510248865642941989450305425234125491684520084605794082812552787811806210006877466890034986921506573705472 (-376879358499395225760071277/97657750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350564730497151950467678067971171187200420477068567981467548007427193232186823329293667738881815116328776880479360331581535721159414838228213323528050332136287763906777801554334432132722315350545318768210692726128574818501525024536991716190670976 (-376868140493300275574737641/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345225734690926014478146684804744749809455499342031276083289050517404285844276290512269861944599867579949266543327515054076649255215437910032286383954728137241119445562296925785836216825858840231522359509560637961648515935861511824645379693797633 (-376267614802598509330406313/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350638417266021488138862062256327875001105786553943126964910443060640976546347022503385415785799720608946536643265147157020949691166518805349614211814917920447891088584240296727081905372635121067380210434255720369747188003360222739676655726866560 (-47109555185949086923704993/12207218750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3336510822155671751226893263682211980357986070890341554753591928561601813091530892558401155263291245404233951881707060878187820863335417702132312090305207464324058373002080390286053336247291851406409127320881085810677781905179087063790604147024130 (-375287377856941952175070947/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355820897061595569720421633944034631399445783122683433369852701300020579245993124065827068695144329114099089413633246550416945497682808744942755948738090472514072826823179289172345975890646120460661608174644944162715657452034878929757516795273474 (-188729674451310584923594977/48828875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350574992988114951087521301959235606639214655523795326537343639605596562628999778151715705615935334968920043674482117617545807445864691223838006831342168405347424698675226591196822747925193310961349262451391750468184708303165685169151124462788738 (-376869293655412102663223547/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344485585088875829713497397748224557578322190217895046549609054162016570859971295117567790008274228781918159454558750270452301133242016202313912201722066952020082244242538805060735002046212425951322646439331769858597449727489112928000401987498114 (-376184362833712037257317219/97657750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345779205935786102823782620573780459261005149582166765209870376255776003155369036416933786076944683113014176600949120504025128715696510644188931082797155441760155381389769549253968594894202862898376636553460490914396076913246119285752189716250754 (-376329883575181077419882781/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3341194711590798642685182242462726344836140555535948175976183913507768911876475757556341510079265733013361135875704306148537564165179505617008762792875651178413422864536610362594325758221142845099363531745807306754936813627942244456003409068511362 (-375814216891096093719264099/97657750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3329009904998103016553259626787197998223404759898285997059190393534867509401046278467162720265335498181350375867545292521297813453317092483594367397305205215583617646076757520452303239203091338402100248277966663423298202682778968357331397040201987 (-14977747424714137025163/3906310000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341495110850386294343838311078731762022047390908184744426454782288769941042281755271559033095658715551057406555890715240876855853707930788710247038265748613226775330922198268691830915135871764525933940511786030428781198778565491836043595811139714 (-375847996461423126626104053/97657750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357469094785359703872677113763510985379446830956329857368626803216579566105792263672857472967668776154416480916439184423751718496776562507093206613047067831444461861236278777175785075094874099931284443397934862302587620972223324367653746594603268 (-302115796444351693556793/78126200000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3352639446722238627195272635861788703608159714102922915922347018905668868188372089110101104648918934055867539747809277147005042355591766553315105726337322579491226468334915501787268917338872722172590876524792648627822985884734592460458520296087812 (-23568843667342137058068669/6103609375000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314319696169978622774642143273340634399171798574644045198717887057553391165724484982480288245617356246556184577884954799411538016849426409567322537577335530305111806230750831580663670684082699010578834006746294710137311514702064589243628134498433 (-298233073076437967234007/78126200000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3321312724212598449411938086788382453252943169271964613919309630207951700906653124778740708616444878266505279816039309795322245969784659952847328284996205899964855515287285126980170367438480912151915740672457487660967353501065831092754163264446727 (-186788955910031695969634181/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2632245217917344317545613473616022600028967048763611185099167784554834534352112469497615598233758939937831482723303706837609297339017573051686285322079588223051945037937537148023398560582488424632142304212234665834728554401232802922226337492820231 (-376488419638944545222393703/97657750000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280061860378459996376102734035260749923956377729417870196473472090062600456680408077121157029484404169094603807378813362383327989715133859834179328083051916429898820220310296058709700149251818143156902815537020116647488174852383159470759445778562 (-23058627843049411023360243/6103609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270626411580484397516074536346997765513586305341665364536334734859516094938910944928082049275593601720287826167530072272002816333316677333659365594288031713950334443393986558806283746751038298196604132894829149350161612254780945120671166488682625 (-91969190063354824842073449/24414437500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296359529529673743093969572345602042263461086199229047759569326799636453205160505367400446738351324867301721997505075220895675940839526735906178269051545506337807303792436196568969357686437437428962443209919914854629990780300443124463819807932545 (-185385600859026824442013773/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2523493835603712572988764804320753503438663825485684872031592270157825731653721984469975423314688182981056234530941674277459148875445613226303349870935385825623297176500049301029073890023784315273711616576881532210579141582412778210419158881071233 (-187998208577648602166633379/48828875000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3336281843581923912117755335457452483349552294654419428471955721782581722015721301299404522717429164103052220714932959751658747536536196217882351815573608623475117425895683380077753421765230778730722782962920647521590014739774077101071707765793028 (-93815404597654127138119977/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269971513584836406777316814612945998118765345507112286158835284026777245428003281863869698290282650135846214547782372839832533857740119253880242642675030289878700206378763706518817395129607698827898052108245082731489779522396888318778469803319425 (-296099050651638212383527/78126200000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3288429489177645652131268766789798220143936171432587266504717622829745004320958458935866525988612888439409262618776828714309387099243152950377866026574436747013963067042508694442387456037423255856989405444984383002679212039120702273977477315223812 (-295903386660283740834507/78126200000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3340958491970128115676888573332736518089460480485253844031660985140748670058243929478691736834139369651859910805235985391329535677851175182430796079651772062993533967022421628666919103457310285754437272696537689978679281946897138060894491205656836 (-3757876486329844261143/976577500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279920816245046079537801060711044741991601869856971132428585141791294789145684963834060365308400934593986075487083388727104159585521889320762109236680298186537442734095302614049767721723286427123152042937133728431173925706849572035148024487850113 (-368922186870790659906151269/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2747417481378938481070888019284285597244562667053295995870098190949564306893454553621075231736330207322064377165682499648910248867466395189045154501216136700912775348562769145294938203262608249892717605790209452882737175521980975653146069751763207 (-188727870109925792069947119/48828875000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3270529334667236859783651736398653249168487700961115498254668130090047749864303700584911771359315442088753201563248812272584513051213436229257800311296587944461232179210412988867463476748554543329927370994594683990882548091883337036137472118206593 (-45983230584185303893629699/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2318836245420381062281543598543826174378010501587642770733910066805820599224251046790406801022572303626596992748605836720418891067873730300086787379023710262450445875218421034399902194945590889520588187239962623278379998785621962257160664314077313 (-187881715320110494193929827/48828875000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3319963727589578025247934318735034015119654562023948663941992026781213190578389586929880832661246071513611958725682530130790730754562043882215716644794226712882140391092845204301356295212428900978970892064060274415580909596291120591873418661257476 (-186713089318659836874850863/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237627892827250093525960192259172939058374863042664767999716655781743501847038638294704890207614053608912444450966897224321653805411698920667752053661239495413176855691759538509513615322848214746096440490751077921476414059402561653086291414585473 (-45520640316953015859020997/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263603377472915886069032290966412191697706857017344763932182146024013499587529896239660805362843851731142614081926039845151837668300767481957582285565457619226985243342850833218041306963027877125606901261153581440074072252771566704079008105918593 (-45885852226531189273798449/12207218750000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356565526735841905091697514418137256795608911257269365442171635743316316635625710389595603615538449942539922048280359199639164844903023611013872780466643285396842364390197219187400157421088675413591615778738469001145123980089088932108235138646145 (-188771552603329772480357733/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3097131083582069031705730084650662064128899837161144293494998414187141451699373355495160281883188211860320090276757162287776394438392980077097448238545742989478535429211173628521604882850791918129976953808706348153739030506109375013811968090263681 (-93832599069418095045860949/24414437500000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357317840254845382569699112194226479748500051025974357339371182204043546002830737143230790276753252909397870049427883494911394832155760041683947522631911881181378595104460576413795265610731371607526735579495120068635707662081380927613694055866629 (-188813862468602452566207477/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267211632829839260233833074869579428055432453893574324355260117866269658112629709616630537842189893652389689887614908470176025026395829202002950309129762437866345119915208396051199228120015794112733431656920348646340712566264614954040311916847365 (-183746339670440736958180023/48828875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355583922079913897703737693223649204957283113017277622556817566896222628043864907678042214729607306023474256494679949976154821356902930989771989684995058527198520326556033349851155674394385526798404043354120572955385926291658520303684173085597960 (-75486538711411145774697267/19531550000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3244483783776162776067746126971946668664845456262677401252505489110642281305755160005191749242128320433570522309339887844640859271699647872134619936232174760960508137377461209342035685144055190346610881892033414529894426507118953070960233851310209 (-373906793534088251624392539/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1340475239904094633563621351495772161988490367743799343099143618120632927764173611278749238604680331816451752042892242891459329006279550835738016018134151618247214471527061053401183528120387501141059433217165434952563989386807314999973652826005769 (-94123077960055933919087379/24414437500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2846627664353198303555409193082199899375906175573048493820186511054837834979389236785765351790838044090093954718587163382546582304624183222684045920893750478239397235316100538028040552483201389519252336595734258295307032506308253181502925258416389 (-940354473894042004233/244144375000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355323062062159018555201250856912412370992862256874812875601205834092702996516220381848279449311193217622562311192661802254926516938819962711168135942752905571760523151910660153216818720322574412187572733314087973931925259414837940466369982972174 (-47175419242813381460327139/12207218750000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3208045455171230099414885224517262238921470425653936980079715052051147080104869356913395372543321246706713624734684225984548726572940209670655182237547944822723868865816252101992749992254911145548243455527363587668244712781393752077197844802728209 (-746577662955175198430934243/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2761946772265007147565876888903994272520676460574532917686045824397694495938687158030689379792620836579511614660883266754913881896339293039572153514129973667899710346468070637443844551323242475339959676370804185953923916360015194724231647439913089 (-185429601125501789611957689/48828875000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1819415560895859223249810052186974690027651894655918336853278673236046837733820881018558473707738695135607977525911066856275653014032950768137370946238416957128677988601336247090773557605773741226571558753419434133384530759019241120538128607920403 (-188218701009891698944491423/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1534188690930148705337441666760096009409596001330996340256542683904178395196416617477927925135414525726985643010567025323282647822915370431322915127150146489259282979372185835007031278498743372909620399490391594840574045655623379866552102542373140 (-751568547012793186499075073/195315500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313064885250822423952859473337688648828763999730054119913907850344591245310705792637031678928741762244949178793950426367610059647866601929420014723167066176640208725186822820521696675517859940388311414440325988779145108020719686673328366244815118 (-93162548033597570325804699/24414437500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2850495321099719560858370842743000443818760040346498243851734017077081174719341302266983023266392773448708813356749479119865767332266394201244239538492163353610834915007476002542329285949088292617167784057462942170952190302399142833873827589034113 (-46010651903417194770013071/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905821269430549538086431721169080169233551386484297400840744101898857889813453708145105007552312510635344394523569576716777248306031566796674051768626815441495488919824761987938406146780061329254742945330927894713382831459050681106549221728669825 (-47175284064404649655779699/12207218750000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2671463561555229260444609212591381745443472096403448801250627338631662080685377235628173245629693496093041361156689778055895195385733394830122338501366481781594538296367500322252612728752613684322395316106876662258335110429213296668599488051208453 (-18760293100891152163576629/4882887500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330052902271290092206679551074978151657385059284097665192667999289655329667264360000251332737777676892861921911939748961978561743623506936221471964438896399238327007881396087472341704599122949268312642625584428887232998920262227070246111848517893 (-93640250075289608451252363/24414437500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3029033256872205590830503047036974429962875603942277306907263691070641517131708553209261410667955291605331136636635183514073216855563169998793554265294229671242459647420113521479062454301449964205882744416630170360182061721522965636156902206087298 (-94369522489724921488573503/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396378324791027145835555825518514190516808742703886252806186034525316079402648963221801442764790507953915049004306461168950622073918044051748389355205454277837974745899258836277554403343609383069869780288107257628466321890175092778013978470281494 (-750819365194088669822308203/195315500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3340464199353359531018257202368555906099887998641337592426092912740602820798260345606515663898906571279205840991038547767618509675659261509436367693389262683083686867450599470554298837576656112184423912061469438680102386255222655320262298853253381 (-46966505439706165801426179/12207218750000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3327330945848380325878804424194062675692920727884520615046561352609335845060707606959123961038721220937279376292391195501511875716500636859996467023682903940268242418470812310053761435544017624633444870395377155585612265534626229883657684452098318 (-37425482840973853599695907/9765775000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2528579603143077900277496668374507398327465351635017164962840296294674811834713881389929546345449299810718884411267992035913375599298113015012990665252447943575991646233009489213171999104778810251852830355782405067156830981418180817442113519075596 (-23466478003329316650512691/6103609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1959618091910326773570305584516592633106281713285702261837755615931000954345244876436298856983476183951509759401406745201826283686567505093367646215744929909986654193892526809819495382704269083998733549269236140929039394196658663037961913615720717 (-376457396434707579087781359/97657750000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3264308858609301222147516967246462691605925657665248329330607404252333472426857577257365102686820591740813105922453589366298159640175489174440440209420796842542782272374567380098451495990062061036651118801078858126207098247461454456963376952238350 (-11473942806697414102122021/3051804687500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353175414429213297293847785096910107029392560878557092504951557274221353330400991562775641996497487370045466490841865685848310555079616761937482673056140312204174458534653776036355137317262450428573699634537570728512422394949702603247095893209358 (-188580897040049582709009861/48828875000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3326639946805842120163121447444439971388660273273076856258120191123772863520215369435238776167480335344663094664617252402033806296282854918529494522062489910886936114455742502595485180843468533937324285527388587025516536473038635144997684986908803 (-46772138161588204265773449/12207218750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323737980040176246775244495248605787500688068915857904982501324133726591936845441122492786645804413623443920279978796221375989350754790648254772832541561588981164472466136560531747295655216683303726069548766389296196016464911132670144099445678211 (-3738506939502136116086469/976577500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357710107041404456074265188839586455384903995360511303074821682783783748620029129568567808929412519787134890705781418110143173543568271153587903388881311425472634169860030710896583083813179471669105155803412658329833623423522142699573326268375318 (-94417960955867508438487347/24414437500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2866580264962364837225610218523289983096623535256741117361106627947708946795756720095419676851153321347825120209233818680979614238477230255860781000335183144030282362198664040773503951138390859837184170837715635651329871083434926813089069798318359 (-376322500243361763060302637/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1839165646613558805468194987150679348963759504831872271702869627202117923295115095916749457280272522005734938741037598450035927506194110470773335149569385734539282450060183872330067340758192947314242690895981426506475435447800391022595778741592344 (-377586721283909758894955379/97657750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2465971375596669813510373748037341121657636375105978699393117140791672043362950125749336927265169917260354738770595003991585905684956914810966700222532887459910524552743073322893283873068360292554085823235697277563711001683148728468785050791948567 (-188809576138670177943492003/48828875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1754074541403088835251386232436610093369871824225373742467602668321061969928352146619600867119804698694422545812505882650318125267340181223864558538017022318381839115803034287698069171766233771793356130117653455918904502489022297542062158364598552 (-187330222708836440888546571/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1146899342722650921812958496996289988264039890941429267698012634087368757023297256889449012422146419784392606644807098069362271520254743311421509792195225007958291247435875612953755005953709309930597340692234932071152334750936062671383464294445336 (-747415522932358831576335603/195315500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2732528690745984361066120010435411397142892155302551891418670593950684154416393356756881951977497954588735143656763095513858862417841681035374545845481087627705378906336634767447967522236440968655417591141629117811507586347404845261944606235091225 (-75383640456300513659809233/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1905577872206198779015067113973410293931258840534349617384489097361488855522756996159669519618278628007461631325115294026290546489683228681965462612155174434407684443418860313953791761927278731116235162424722860286837995419498260389225555405308185 (-377390582187010672666080999/97657750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1590821726371410832125971925005704271153597757929569298190646439638810591578445614400757897702283604427351583122267720383285885341592675608768378679574237580949552422201653619098656184784297644084291587280413986095827958253371427131226352959324442 (-377249872987637136888145791/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 878811744307921866459960184259145280978847956190338002278874859080971204872940668116846893063229523658654865067368981835667782212503402571707917543915278980764237087170895765043011540046641258817462381514563459847533877328978647580292937643802906 (-93884125438513776693952323/24414437500000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3016032191543972532202669707156942267421093925791146855028074864774612561255802153557044503599105744718114208886957466602463710580981737474512601371189530559620314429730028031108987957999632207054851180003653126386025560102202971073217840065343619 (-93304917203961722453154699/24414437500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2911363301066870451041981657718326396118089900040505459133530671558980306559654601348357803931523946609162399484585152257683760624900133626310655029333710432334393374591194571004311874301173886810499054108718419747169262896981334164843538781503619 (-373446715039709573021920947/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2705431833610613902899306053085273522133915744363193203315931953666329090526963621607753547675819792655453233446642162417652989752617638456728512666905848828978265874582542121270883711293513022788659308402046161216598392543684809984210908752195715 (-375659311105762396426359531/97657750000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2202788153891187393848307329116928438568323818082593546144665092678337721513162986072177030894379817161735015505137759587424827755832686063393526957226099154713517725772806478492218443266117822661580482825128147571702159012757454580068137674006805 (-11763137934244334500537239/3051804687500000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2431378940924663962680039113687174039646513059417230522091804482753799239883474985040747155690874119465422139668543760900602113268720819370696165204085749032245690588870585270434728336417705342857233161577394929124137710119593092444901844385063193 (-74364123605812981382060103/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583502668888727179645969457468664071479477385253586691967589225717245905875310291507457245253308608222492737267301741014865655398263189704122052200321123301310226265581036575261233026274672673102610774701663227079379120089390877967866873347105050 (-23484280071216970617781239/6103609375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687447871424410273566041068730573465651843835525219308741667311434421970669719286729579684185897944803328386410355875301922434491333556392589889612987159522180208971021721404289702456690057405124784615971472773925642868227387400547966329436299542 (-59187619940277462216159/15751250000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313759114112851768987816811960487372714832886387601391535501155588748263244664191628836255960129669361544839984585065585717957560169583239953305418500859921473511293526942598192006032481001005252004121864010184563695395200749325959468988768145539 (-931820714514282853941/244144375000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2875452605150871073092526314381308464590053459769751281476710854578210495765263574575928253081430178295204017673492181996723879995267540069819240246411162749818443051102926231644506570150901028644340039845547381209176050232844948246955366978797699 (-754749056048525965468941123/195315500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3319296691723907760595082244829568033444218110706719722652237337494604590299178785755630927538868161629202623358345052679578791764673903134007612921736623009912117829138176546682293578729597851581817989813454518188716560317028533143718664341160200 (-46668893064195422615375571/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2867097921676580005172039971251341859112216282351138059038996905863485180687414158199550634429443217408439277350693787481536448238417364830775120226427103670735128856586781981860061974526192886337979211089612445570329351666921982403676427469701384 (-188087173850166886776709629/48828875000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2118692354022550210293771077424953838578434652113009672590851176327665490358230662173200945004706941820290298096427969240262246039789465446926978464707636112692827193925848289123340353648297622508621271603246183453803914045795705727816289776521480 (-755367876013148349881511657/195315500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2749005041846453995004643208659671541331973837931183745104236294678617374945854499706617883257670071266403408706484846611413759010776312753857329270304982329660953291657307001322017807579501419454901922776060069642923098942220329840506058320802056 (-93739642627867608751838571/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2018042296681690084246571052346333690460044835372146642972840789550927062619765194898670728079166096431618887834961845490479478208396346544666741312150742741633873150770573631858276961679937159381963489278836213944323223961728360768987717819728136 (-376156252045989956220656229/97657750000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1919108159086179195487165315635548554167057354913889332332263581163890311372639472738080684850902142600336729836583052247637907538225511063656637581261218074940732402718888913864519379142250441604220869937113774774472869149321021515350458220749065 (-75344952943058056308406287/19531550000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2306477236950626113173052753725179347269632092935566704655077000318380012255838170962415097410796167729603744280918901721547226831226742084541524972958659994481229725485774165357615141592160301882409841499744849105649716596489949209017024538362121 (-188201833913836822354562451/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1714020039174093161853527746147535053907643355176906934412935126357098443025071113091739113770964989252365523171391364356969052361890305260770563615533938064256839406857207165095107356280008534463919873018171223997520188422192880217815246412120329 (-11753413119460699553265933/3051804687500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2096308168181480293930669022388598172794881841743312239157712685568700631988877284950874676086804663030038205548070566316880469975553893708031095046270062538252613200246616118486223246813110926618557894951409498715433998173651658545230977535226121 (-751183238511259898525970213/195315500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2449088171428069320725558777102626529195870906049479060677299318236716446319588033600793026763520640427363363940402762894040102346733011013070209095437926022008001577709836228957298193729179527495114823572338512721009028587471224321892192252387589 (-94174189469394348917439051/24414437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2775629954632178680206640149092671217708546023165966791320154277453122417573042765932469156456291620521934794241055117052828635962588121518426820921634804465985805312519162741564133878482040578826810786622667031589193970070140350392253428735238273 (-369541049610980970587527893/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935964821431705588381760111360507022216798584133218309804392649565359471791402864487175983442003798344192296216505956471438106010016749730286171143214538487536492043747588313241099250374131969545431367376203468303470143172940651916714815009910913 (-751957159351653129999358179/195315500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2304720788180052673510471514395001251031981158383857554298522628996954970108176071665690648022012345604330943662448993750728634848473498166065794552383885740328229926883244398753976978033637549218305804149431551371705586308659425988240545995546753 (-745213836899273638414308411/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1592256052741627905021791878842475061024006231306982546313581227177893218773045573034874533689288039599521345723918696330085465739262678339944739446586219228845169280372577901735103169432855022436176035159350211605044248577942405201401313188278552 (-749874202761552592541456421/195315500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2687711845724549603534766891631261725810611164938053328438187078967711975149989930817090441464880076027226265701291126141796427863717315012139596286808272153370891294510627836373572351094012478800307430159846082199867762121201999496618776880705817 (-23544790366066168661613993/6103609375000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1928106983173458073294631773883374189129991319504508549678358904459181265419386489951459130172094507274364592780645837173900333718693558889960647116542537092190418370179061036230245895331484239995107796327703055771338063643772173872141564008325402 (-18805320880439047829103759/4882887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1489962121467611546952742836383459697156929453517166457195108626556509983670728104580126381244127560119068250028513064590786026816731144474025345015862801439963116787885932616593092113917316586642698366440730669129616657149216522508100827412775194 (-751136412006433831307338593/195315500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1422095565461457015865490809622405054591774272811864474285835499916174961458402075804347599327132241679015031692944620119190955772762177660758232089850968953991090568655137507134551500735847330102392350184784645520597842596384640260269828140228869 (-374830544808774579994529679/97657750000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3339337122585682584688288191580281440196691966271955538218759956428450806949401539133375141383380709398626744343833253996567565973396713194076528076537996484824457719686632092328107269696273863201889634667146620474679791595662578818850346736443665 (-187802637311847317230182477/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2074094329271625728450618160936810424733895839958186153470840270034611645277322733716909190891031922889591740156628775029140809039093292540526555520029586368622739421344137227890813761316121089343731235561459218599386852953952217799511931012542593 (-149112960272577398898167151/39063100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3341853803142398527478365122343011917040430474310018833720656769203047102318411982571766517689004193919557812787216658069520230867276064986532842903160525533623345039306395463938646996631545466645187675551462415917058726193639814811650917167456385 (-375888345814060968426694917/97657750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2304559792097202679254885800922045982968998468151859071922055341943321415726831219531164379147365609045147458407899250439688312027940509707291130141631387887485046169915010410934759002868719303346882283654189458691005203309945246966238237561336081 (-749304874501093684022490579/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1909589386154723787116594414249087850336982581220182696779779140565943625974407233255142555162338810885041105697191206575235173332227667853384393696556188005459265122482224664795522522264491261463937513097612726240033875997180711461918425508819073 (-92902151639150633903726013/24414437500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2125104092697597459799226547965202414241066509377349774532204088651125600699233388297837299097128149979771693648012949265982403046608698061214756662141810718008711249352511498202508283641499191153026831523486328475935350278432707867300742137991443 (-37499824390921768771149717/9765775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1395035460546261123633843092195451165027583604912649236005017639838255655082266548057141931037513757152419040551995878110842095515692546759706403905811793361946991071734232815906359668726894546113667932101788244339733766945631205634190830133481748 (-149999234044009955628032721/39063100000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3315240637522726012186989645817930639875332718950947943183003463677767371814839078443880084691587905909239021511781923656885812062132537775521303923012597567479487989227669096981673507571778501963027885376261638154660845423452231314599910821556499 (-746388490255114567930437513/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2299373066651814457114662840422058653358667722924715785038390207257934714421683996292873433123433318333210111875844440731984741402173744595540893587198017061906122208317560563841616737688846358473364662887117282882693890656255144199846027652231443 (-29993488367159207847770187/7812620000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2495095595635881422917419377783322408483275764647020876022996206436403616692588093261509908849473172359005680920268296836091092443034882672797821070302222356086258901838186995934636183118449531497533407686891670919122871140108122195722128343482644 (-75023373767052936601881627/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1246703552013927014304277229541338791200180617952514353125079708608408285025819588940722195499012360780493868014989433491187869851744306348614907045426032852940950893864039194240283163887572002052014956077316297092922528651663477349575980967391508 (-749274086608312845192072753/195315500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2216286950031131216920966014687382348873161414458037209153458711710762306242446002129977467706005610366642647520983114029318057703439829896863146795733204562656874325489400592082092783812792870108043431408121114605396759589003347518188470237622545 (-751135000526451797140581393/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1640103223806561338622692149208213262948821944215178840718341082791702045365084751063753749185631968562296013193495038085085440469156342016775153403337582171924426490710319974776469186084244675265832212935765895014501642108857043218741725168996625 (-751005995839269227175927357/195315500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2379789841650973063299818588886790082478320957014669468649172169254058563710751923372205179463103423654161220084981061266490375378511135996700125286513020113303106375573920961493053572063632321099991286404918733210479053809820791786070161862529297 (-187080857574170776612402209/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1663393608437217760988406488344948753899460031332356450645116550145526877087950041659660163237539327614973263624380457617314362771231748762922924228355086855029618542723821076105573933276744948320755030273088140705088207147351345193950006358602001 (-375003709048831541645261607/97657750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1065851372435398554723856690492660356980829657035285457880552548347433389152175053008508093238787648320179262620753622487164966180388857114959068342679263073571573099870704236848555705833145825805632799495114560438186655399353207762745947709390978 (-748636225250316062612046579/195315500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2302333274356042775459591730646779488177716922005562261836248504707771815111468242534782265897055832150760980998807645872836138118946621152146168829403663041145770719378684514665650777140864547490360640341523795238312105172290464355710745974022417 (-375890032243118699515808151/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1704447453282409820233929661874721992435017099032762370140805421554053578737980656373171996580797084270401541089091573461271787965617694569560392087792096928314920410208287162696189254456796481955628601308227265997008436032258982914156074217034001 (-46980897226737592533381111/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 989637426095738753124853461978355174553476111942273835223544207031260812221561710470765879206049431802589389632716516329365324303438201527223995779793962891736199903921898681274881513921365266174085771733638290899612981755265239863797222563258497 (-37571046369641924275742619/9765775000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1088775563257805707857039293972253082044081998307201701891178603272022857215555445209644139413316136443104710426521366133895524205695101817574788696979854304742751825418884910677278006983422070894064549592246654374333638353878705200515070381297939 (-755266753374870835002475083/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908680229364340388391632736257930196695188680404727692692081557063430263747748572695471102925074330612648484905105879672511792490699071487952454307002636453346336107675635368003666853787060951864732501912982188155251919616288372883879632615710996 (-375125212387626024042319761/97657750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1484990048783713012069942110976430179625364568649581254638186463087484020808157722348944892258323053117842879092200065334267535987048138864128397648745001993415772487582558403636622879603420354820996400124512460253517111315267227136598090535121171 (-754370490546062940779139279/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1127033426301110933948271113342655643727806706681075214705454018333314255844079474716386912517508727573317260287392488180914166821537661604260123676233896934891786905546354028081194791308924204140810842964658996020325191324945384815515380653207827 (-187655208922097735724904767/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 785002626977363266945859644252153642916773925324383248968852116997080436110460309563228549109092103769211096586898070181067840889860897152326679088258372265193473780620898735970864397064700208812542578590639257200769637262442547755662599514919188 (-4873385590014148347282267/1260100000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2893240523433970462761420566183020314950219691558829543408780919322238539417345667537761101952210143856162123628866462005085357322290426082373442801495319939819763443243164546316579433069078043447066878329729855866233154791534653652546489121804556 (-94063685524188710978424741/24414437500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323100898145591254610004379890891920795185442869720799810461511259071703800217938254463862811045091340236453078662187381458979043432529780808776244153864574040282264571261342120292336149502837120237602021065167356081832201488970391319086809886849 (-93444759770406978998982801/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2784868045831100014763209582603398252535857155598065971695661129646060361489403423082136554910506403626435439571106683577679223151480180314374410592342813085679539500468859879312440905220177901058066774756718815601458119062302616998871504460341516 (-15055036405329214954017/3906310000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2569125350497870643911134488928643478860376809091067508359002028914722749623833742950124244066642248073842905556520626180502505371228034199065862189634161609205303919991147592121668549695631281697254949708795705393084972548324150836617319684796685 (-744867503576911830649777671/195315500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2370638564874335577582400260452560183764637576990542386128647518225023489622981242596663222861494448571005584233912582690936572695633327724388773899439055483271366998519918627180660938095991592646111184198931567598616964333161355838382495020716307 (-749311886498015787375465837/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2195085841860201325556892446442149130491521471273019612862515943781081200346434945576368671202392529281892351354119639203448196925121823521218925112126573135276298867137478041400732268037171002883814907813119920950862228624631293581557810144563476 (-37565842528086093497514873/9765775000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2253095223202431527216012329235586407627148791678745973720462649576793085628463394857781730765855011128888969190035383232850167354851052949178991190469928105707548365271024846364266111325894778069201712739977469588314349912635940241112186357453073 (-753350687259641402280654849/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390979771002119064311520847187983492961305281229443850254448733603076397172045008132216511860235047598340409711787161575112709786672038752076662605239191578391677466078447394673750151922341810273807227480355192733024576418169307275125121491275906 (-92227466538530570432302101/24414437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1558874800378718892314480772107355007053545357101846596223082878708639154349938561164468485025530503734871019152567244084552767632793191987468689087320528119893381408937574859080596089282836363932951563315093802831497578708445123872372499305709696 (-373827575984532236155324917/97657750000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2613119972036482265210991178913428347273903150763544906227517495822068376643992516923293014817754163740074366501212779602357056206670127127054099179339080111929974149439419823719794215059474724791856318680492440587634619445688712187907729449976081 (-187207436231522981107558011/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1824895184084597615884655470164893062347519953438320873375449678392804212082879649780940836199247795888625516134921327863099537935025296946238600307985136446128372293580104913049228142099099699381698062566617442616093055019784861315853639964332305 (-750441736853763698816640393/195315500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503632775260790048877968288043800311018016915274467833543295618574810441533578444194243182597905080592507604673705147901579701251348588784244185545443409411165650072145631924645414324291926664277972351344239014761510611422418138691328072791072897 (-750373282217820403083929799/195315500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1411748968956931510190875511216528194298771718770176299492187235379704064258262392745368363899388388026681699844821750413336818303686434026766458192043840924122500111836458865555439935040080572089557062134064221404298368181189552512811255939834131 (-3772758984029945405649/976577500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1096354308646332614636817179308816977351546103259844128588261817444809206495976098246824602662398172008136506395376687133013011893538508345960714161339501714069518765816406105580425859955251915093609154497570093153709915765045273329407867171852564 (-150728307061052778360058131/39063100000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2825117587482257085257633505746812911327900401692403883037916986884846890170786620035906800007273367685390180689707811188516953696810373393583003240185494800169260452841942024724433752895600065584385475529925709173088803946116512218125741719347473 (-14956844202362761319571/3906310000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2759252451636289574363950202666394498690046599039468988489819306830960824748338384285444508089648955716247911051787024836505132143362045397559640440448790696912283307453109298055800185596766011125829897614872967958448870258476457109331217322500225 (-371611320852938278749406779/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2383902521880971603767203927010799112098313694290184365324400942015019076700629666192806476875756019541313976976965755282967024848755738287077647319815882940155257151568243396640010588645022369093377913233638721419367582342662207795958796218327308 (-37466584022681432000797821/9765775000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1963819956833364832387952329257402372650916862482765400922730641803163268277369447623229790615412717801881951601843892945273845722653461207957561237783409011615646212904502139186040632909909989148117101837717814095836595401323134980580634329407763 (-377491599196966823677343883/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1016993346010599007884996470507102326930180855226664891310580844490229923010028231329067586164945469202527949567024141436311037528785282096216441026033635372574521068292018004032221852304469309229138661524389107331647124826507381707028640874422548 (-75523451696097566552531871/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2114655626644451764492285068053629188772198324295350430486001700610355609944737675755504356339503075908138515636245651054026927320989001028568495034333060134723789774089056488922734583734395666563817358188509871792275717770102888924048443000860801 (-74810820679288678126019487/19531550000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2372455598807295472428477441832495917337885343198807167984177604587903333114297558596898160091698674975698217378113315070595095216389640722611774498015544205490765233801787309999239900862458044995984402178140395015647761028619730324561494977294465 (-94178529067226300344325409/24414437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1980593555514725228796669159145016164632060619672407243067265685193908916715750763325821146547086958974156336484703577507116695606321762106835955266051068499884003038482430655263810623959450989824027594108603342473264973094446470886909177293386003 (-149928276127425427032180867/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1892677556408537979902269783868879637578071300160924060067779155570207325986260430755871349719944993499553350383876186311543047885315168091877560720823193167620496871511610136129602928136654970111048096122625804396661612328793271163438192284410132 (-3001452767074550483942373/781262000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1325130862394400481480994756592658386985426016194302554260158511755142128113663903368657819525379982840511958420260567565500434085870631764779703570273009288101716978927680587649576212897673902968018623719914561358427021611491664537875593212768525 (-732137354989463013238775529/195315500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2196856095504405029820995030259934695422881320634081797934435736153668643249863949360498489079774051488506067227589941387186922377841708112860631700387334199999867200688053013999264134633697605652499102182877947590200059751597016306902807455182977 (-94352109540559381033719483/24414437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1209615847362798340006896970837328718498125214954586118381515167119894400043219834742743824703148922631258551034112027294925600736492131842026591916796052370730257341705847326089558552767555943482217060696950198166627173422484945592906904876830995 (-754582476998797728224299029/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1243534526060838154048915327001260708629127500161763305653020046913745184274112159207109314532798067863266131739590715831978744143749040596793885164257744870045959301015095685584607023712850613248166097138224900488848679155860648259379477604540692 (-75193821728296754271301749/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1326798048331140085720363245796970204184515554034064682255171666373715156838507401776693427493530620374893619135719192198301017512138346907111331325629924879014101396049882175299546218117980856954745739400037161828166943476489320001938311290544397 (-91518168541207987361660061/24414437500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2322445282185245802396321174942557450477639027512414415350306542255546822711994864057244415985305519051919959283294535786283590307505799519287430380520884631992946727026962383242214509272974770639548409436363227917164615033760947642499502952624401 (-47150523025914187561439331/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938411487836876110902466291591801533266888763178115405073614039430092188597615184713342548503585314449533995890012600874174959165526481153501701190409784719753722312891009357824710089162154525423770577045784478546524157009338441783970392142217345 (-46753430903428012729518771/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2020984349674747198827117818069995082352944639299171614260858233381162247498445348751115761704189523576954324075861910540046605028820137629252928188231761554361836014415021531074143190091587354537251600031725945052062831545434369555251950235058305 (-92290024482250138665587097/24414437500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2083639097040596687760852090204366102314055988924124442337176617877452693060898867445844308601066948024123099273302071694954534540770664976799468728381520913093583860517681468728142572963897611608096415527357388213152619124779407472304193111011603 (-150277631412057163158009291/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776271137244371154545903455603333155589046666414317229229752064348402000519974426782210882182477609030766089602926708717443161331894379849330164566005472891630041743017119772032030386235673888680407198655383919048223526241476688347234499751100692 (-46881137907012898407662439/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 718324931060114399632245567379672847236392168333354589046179951402299103236111752213582632146159828965837404326771813608351812742955199256335112108510753346453195104163720924069702070093475090406632870503581070465557453240601771995351106878173453 (-150684111066819715734255519/39063100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 345993059243615497103350173818115579255493620832642085569094665047111206156806757239015058406029679332929997300128913654886764495324963426924667335305930538629014081100845118204591495282167535223329957643947785775833285174281252211407503282200845 (-74465914920513832660028247/19531550000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (12601/4000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤828) (j : Fin n) :
    Fin 828 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem supportThrough828 : ∀ j : Fin 60,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP101007D32000N64 (101007/69007:ℚ) := by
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
  by_cases h828 : j.val<828
  · let offset : Fin 60 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough828 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 828 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350580931688469336434410089949724064957515757848209645052011005822999730904493781864970604470543265988474031065853547843909890133323261902781096886427285288056057021648564024620677245560432801601774186902440907963245875177293190322158730549715200 (-376869972999132491685131031/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345069921947420049967508764575107549543010780741278998769680254283617774483354421933063157975205827654640193407672533281865476085054741460097986186931973316900955479266395413942380781722319486771319246291080914367721142815046192953855616412868864 (-376250090877400461873493677/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350664412103537166513592689412065425465901589783964640496656515818372598350501352936604145479024832988611051038078390151368416369392629074010510248865642941989450305425234125491684520084605794082812552787811806210006877466890034986921506573705472 (-376879358499395225760071277/97657750000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 828 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350564730497151950467678067971171187200420477068567981467548007427193232186823329293667738881815116328776880479360331581535721159414838228213323528050332136287763906777801554334432132722315350545318768210692726128574818501525024536991716190670976 (-376868140493300275574737641/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345225734690926014478146684804744749809455499342031276083289050517404285844276290512269861944599867579949266543327515054076649255215437910032286383954728137241119445562296925785836216825858840231522359509560637961648515935861511824645379693797633 (-376267614802598509330406313/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350638417266021488138862062256327875001105786553943126964910443060640976546347022503385415785799720608946536643265147157020949691166518805349614211814917920447891088584240296727081905372635121067380210434255720369747188003360222739676655726866560 (-47109555185949086923704993/12207218750000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 3336510822155671751226893263682211980357986070890341554753591928561601813091530892558401155263291245404233951881707060878187820863335417702132312090305207464324058373002080390286053336247291851406409127320881085810677781905179087063790604147024130 (-375287377856941952175070947/97657750000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 3355820897061595569720421633944034631399445783122683433369852701300020579245993124065827068695144329114099089413633246550416945497682808744942755948738090472514072826823179289172345975890646120460661608174644944162715657452034878929757516795273474 (-188729674451310584923594977/48828875000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 828 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350574992988114951087521301959235606639214655523795326537343639605596562628999778151715705615935334968920043674482117617545807445864691223838006831342168405347424698675226591196822747925193310961349262451391750468184708303165685169151124462788738 (-376869293655412102663223547/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344485585088875829713497397748224557578322190217895046549609054162016570859971295117567790008274228781918159454558750270452301133242016202313912201722066952020082244242538805060735002046212425951322646439331769858597449727489112928000401987498114 (-376184362833712037257317219/97657750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345779205935786102823782620573780459261005149582166765209870376255776003155369036416933786076944683113014176600949120504025128715696510644188931082797155441760155381389769549253968594894202862898376636553460490914396076913246119285752189716250754 (-376329883575181077419882781/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3341194711590798642685182242462726344836140555535948175976183913507768911876475757556341510079265733013361135875704306148537564165179505617008762792875651178413422864536610362594325758221142845099363531745807306754936813627942244456003409068511362 (-375814216891096093719264099/97657750000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 3329009904998103016553259626787197998223404759898285997059190393534867509401046278467162720265335498181350375867545292521297813453317092483594367397305205215583617646076757520452303239203091338402100248277966663423298202682778968357331397040201987 (-14977747424714137025163/3906310000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 3341495110850386294343838311078731762022047390908184744426454782288769941042281755271559033095658715551057406555890715240876855853707930788710247038265748613226775330922198268691830915135871764525933940511786030428781198778565491836043595811139714 (-375847996461423126626104053/97657750000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 3357469094785359703872677113763510985379446830956329857368626803216579566105792263672857472967668776154416480916439184423751718496776562507093206613047067831444461861236278777175785075094874099931284443397934862302587620972223324367653746594603268 (-302115796444351693556793/78126200000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3352639446722238627195272635861788703608159714102922915922347018905668868188372089110101104648918934055867539747809277147005042355591766553315105726337322579491226468334915501787268917338872722172590876524792648627822985884734592460458520296087812 (-23568843667342137058068669/6103609375000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314319696169978622774642143273340634399171798574644045198717887057553391165724484982480288245617356246556184577884954799411538016849426409567322537577335530305111806230750831580663670684082699010578834006746294710137311514702064589243628134498433 (-298233073076437967234007/78126200000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3321312724212598449411938086788382453252943169271964613919309630207951700906653124778740708616444878266505279816039309795322245969784659952847328284996205899964855515287285126980170367438480912151915740672457487660967353501065831092754163264446727 (-186788955910031695969634181/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2632245217917344317545613473616022600028967048763611185099167784554834534352112469497615598233758939937831482723303706837609297339017573051686285322079588223051945037937537148023398560582488424632142304212234665834728554401232802922226337492820231 (-376488419638944545222393703/97657750000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 828 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 828 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280061860378459996376102734035260749923956377729417870196473472090062600456680408077121157029484404169094603807378813362383327989715133859834179328083051916429898820220310296058709700149251818143156902815537020116647488174852383159470759445778562 (-23058627843049411023360243/6103609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270626411580484397516074536346997765513586305341665364536334734859516094938910944928082049275593601720287826167530072272002816333316677333659365594288031713950334443393986558806283746751038298196604132894829149350161612254780945120671166488682625 (-91969190063354824842073449/24414437500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296359529529673743093969572345602042263461086199229047759569326799636453205160505367400446738351324867301721997505075220895675940839526735906178269051545506337807303792436196568969357686437437428962443209919914854629990780300443124463819807932545 (-185385600859026824442013773/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2523493835603712572988764804320753503438663825485684872031592270157825731653721984469975423314688182981056234530941674277459148875445613226303349870935385825623297176500049301029073890023784315273711616576881532210579141582412778210419158881071233 (-187998208577648602166633379/48828875000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3336281843581923912117755335457452483349552294654419428471955721782581722015721301299404522717429164103052220714932959751658747536536196217882351815573608623475117425895683380077753421765230778730722782962920647521590014739774077101071707765793028 (-93815404597654127138119977/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269971513584836406777316814612945998118765345507112286158835284026777245428003281863869698290282650135846214547782372839832533857740119253880242642675030289878700206378763706518817395129607698827898052108245082731489779522396888318778469803319425 (-296099050651638212383527/78126200000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3288429489177645652131268766789798220143936171432587266504717622829745004320958458935866525988612888439409262618776828714309387099243152950377866026574436747013963067042508694442387456037423255856989405444984383002679212039120702273977477315223812 (-295903386660283740834507/78126200000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3340958491970128115676888573332736518089460480485253844031660985140748670058243929478691736834139369651859910805235985391329535677851175182430796079651772062993533967022421628666919103457310285754437272696537689978679281946897138060894491205656836 (-3757876486329844261143/976577500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3279920816245046079537801060711044741991601869856971132428585141791294789145684963834060365308400934593986075487083388727104159585521889320762109236680298186537442734095302614049767721723286427123152042937133728431173925706849572035148024487850113 (-368922186870790659906151269/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2747417481378938481070888019284285597244562667053295995870098190949564306893454553621075231736330207322064377165682499648910248867466395189045154501216136700912775348562769145294938203262608249892717605790209452882737175521980975653146069751763207 (-188727870109925792069947119/48828875000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3270529334667236859783651736398653249168487700961115498254668130090047749864303700584911771359315442088753201563248812272584513051213436229257800311296587944461232179210412988867463476748554543329927370994594683990882548091883337036137472118206593 (-45983230584185303893629699/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2318836245420381062281543598543826174378010501587642770733910066805820599224251046790406801022572303626596992748605836720418891067873730300086787379023710262450445875218421034399902194945590889520588187239962623278379998785621962257160664314077313 (-187881715320110494193929827/48828875000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 828 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 828 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3319963727589578025247934318735034015119654562023948663941992026781213190578389586929880832661246071513611958725682530130790730754562043882215716644794226712882140391092845204301356295212428900978970892064060274415580909596291120591873418661257476 (-186713089318659836874850863/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237627892827250093525960192259172939058374863042664767999716655781743501847038638294704890207614053608912444450966897224321653805411698920667752053661239495413176855691759538509513615322848214746096440490751077921476414059402561653086291414585473 (-45520640316953015859020997/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263603377472915886069032290966412191697706857017344763932182146024013499587529896239660805362843851731142614081926039845151837668300767481957582285565457619226985243342850833218041306963027877125606901261153581440074072252771566704079008105918593 (-45885852226531189273798449/12207218750000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356565526735841905091697514418137256795608911257269365442171635743316316635625710389595603615538449942539922048280359199639164844903023611013872780466643285396842364390197219187400157421088675413591615778738469001145123980089088932108235138646145 (-188771552603329772480357733/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3097131083582069031705730084650662064128899837161144293494998414187141451699373355495160281883188211860320090276757162287776394438392980077097448238545742989478535429211173628521604882850791918129976953808706348153739030506109375013811968090263681 (-93832599069418095045860949/24414437500000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 828 29 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3357317840254845382569699112194226479748500051025974357339371182204043546002830737143230790276753252909397870049427883494911394832155760041683947522631911881181378595104460576413795265610731371607526735579495120068635707662081380927613694055866629 (-188813862468602452566207477/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267211632829839260233833074869579428055432453893574324355260117866269658112629709616630537842189893652389689887614908470176025026395829202002950309129762437866345119915208396051199228120015794112733431656920348646340712566264614954040311916847365 (-183746339670440736958180023/48828875000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355583922079913897703737693223649204957283113017277622556817566896222628043864907678042214729607306023474256494679949976154821356902930989771989684995058527198520326556033349851155674394385526798404043354120572955385926291658520303684173085597960 (-75486538711411145774697267/19531550000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3244483783776162776067746126971946668664845456262677401252505489110642281305755160005191749242128320433570522309339887844640859271699647872134619936232174760960508137377461209342035685144055190346610881892033414529894426507118953070960233851310209 (-373906793534088251624392539/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1340475239904094633563621351495772161988490367743799343099143618120632927764173611278749238604680331816451752042892242891459329006279550835738016018134151618247214471527061053401183528120387501141059433217165434952563989386807314999973652826005769 (-94123077960055933919087379/24414437500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2846627664353198303555409193082199899375906175573048493820186511054837834979389236785765351790838044090093954718587163382546582304624183222684045920893750478239397235316100538028040552483201389519252336595734258295307032506308253181502925258416389 (-940354473894042004233/244144375000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 3355323062062159018555201250856912412370992862256874812875601205834092702996516220381848279449311193217622562311192661802254926516938819962711168135942752905571760523151910660153216818720322574412187572733314087973931925259414837940466369982972174 (-47175419242813381460327139/12207218750000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3208045455171230099414885224517262238921470425653936980079715052051147080104869356913395372543321246706713624734684225984548726572940209670655182237547944822723868865816252101992749992254911145548243455527363587668244712781393752077197844802728209 (-746577662955175198430934243/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2761946772265007147565876888903994272520676460574532917686045824397694495938687158030689379792620836579511614660883266754913881896339293039572153514129973667899710346468070637443844551323242475339959676370804185953923916360015194724231647439913089 (-185429601125501789611957689/48828875000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1819415560895859223249810052186974690027651894655918336853278673236046837733820881018558473707738695135607977525911066856275653014032950768137370946238416957128677988601336247090773557605773741226571558753419434133384530759019241120538128607920403 (-188218701009891698944491423/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1534188690930148705337441666760096009409596001330996340256542683904178395196416617477927925135414525726985643010567025323282647822915370431322915127150146489259282979372185835007031278498743372909620399490391594840574045655623379866552102542373140 (-751568547012793186499075073/195315500000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313064885250822423952859473337688648828763999730054119913907850344591245310705792637031678928741762244949178793950426367610059647866601929420014723167066176640208725186822820521696675517859940388311414440325988779145108020719686673328366244815118 (-93162548033597570325804699/24414437500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2850495321099719560858370842743000443818760040346498243851734017077081174719341302266983023266392773448708813356749479119865767332266394201244239538492163353610834915007476002542329285949088292617167784057462942170952190302399142833873827589034113 (-46010651903417194770013071/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2905821269430549538086431721169080169233551386484297400840744101898857889813453708145105007552312510635344394523569576716777248306031566796674051768626815441495488919824761987938406146780061329254742945330927894713382831459050681106549221728669825 (-47175284064404649655779699/12207218750000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree31 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 2671463561555229260444609212591381745443472096403448801250627338631662080685377235628173245629693496093041361156689778055895195385733394830122338501366481781594538296367500322252612728752613684322395316106876662258335110429213296668599488051208453 (-18760293100891152163576629/4882887500000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330052902271290092206679551074978151657385059284097665192667999289655329667264360000251332737777676892861921911939748961978561743623506936221471964438896399238327007881396087472341704599122949268312642625584428887232998920262227070246111848517893 (-93640250075289608451252363/24414437500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3029033256872205590830503047036974429962875603942277306907263691070641517131708553209261410667955291605331136636635183514073216855563169998793554265294229671242459647420113521479062454301449964205882744416630170360182061721522965636156902206087298 (-94369522489724921488573503/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2396378324791027145835555825518514190516808742703886252806186034525316079402648963221801442764790507953915049004306461168950622073918044051748389355205454277837974745899258836277554403343609383069869780288107257628466321890175092778013978470281494 (-750819365194088669822308203/195315500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3340464199353359531018257202368555906099887998641337592426092912740602820798260345606515663898906571279205840991038547767618509675659261509436367693389262683083686867450599470554298837576656112184423912061469438680102386255222655320262298853253381 (-46966505439706165801426179/12207218750000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3327330945848380325878804424194062675692920727884520615046561352609335845060707606959123961038721220937279376292391195501511875716500636859996467023682903940268242418470812310053761435544017624633444870395377155585612265534626229883657684452098318 (-37425482840973853599695907/9765775000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2528579603143077900277496668374507398327465351635017164962840296294674811834713881389929546345449299810718884411267992035913375599298113015012990665252447943575991646233009489213171999104778810251852830355782405067156830981418180817442113519075596 (-23466478003329316650512691/6103609375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1959618091910326773570305584516592633106281713285702261837755615931000954345244876436298856983476183951509759401406745201826283686567505093367646215744929909986654193892526809819495382704269083998733549269236140929039394196658663037961913615720717 (-376457396434707579087781359/97657750000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3264308858609301222147516967246462691605925657665248329330607404252333472426857577257365102686820591740813105922453589366298159640175489174440440209420796842542782272374567380098451495990062061036651118801078858126207098247461454456963376952238350 (-11473942806697414102122021/3051804687500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353175414429213297293847785096910107029392560878557092504951557274221353330400991562775641996497487370045466490841865685848310555079616761937482673056140312204174458534653776036355137317262450428573699634537570728512422394949702603247095893209358 (-188580897040049582709009861/48828875000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree40 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3326639946805842120163121447444439971388660273273076856258120191123772863520215369435238776167480335344663094664617252402033806296282854918529494522062489910886936114455742502595485180843468533937324285527388587025516536473038635144997684986908803 (-46772138161588204265773449/12207218750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323737980040176246775244495248605787500688068915857904982501324133726591936845441122492786645804413623443920279978796221375989350754790648254772832541561588981164472466136560531747295655216683303726069548766389296196016464911132670144099445678211 (-3738506939502136116086469/976577500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357710107041404456074265188839586455384903995360511303074821682783783748620029129568567808929412519787134890705781418110143173543568271153587903388881311425472634169860030710896583083813179471669105155803412658329833623423522142699573326268375318 (-94417960955867508438487347/24414437500000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2866580264962364837225610218523289983096623535256741117361106627947708946795756720095419676851153321347825120209233818680979614238477230255860781000335183144030282362198664040773503951138390859837184170837715635651329871083434926813089069798318359 (-376322500243361763060302637/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1839165646613558805468194987150679348963759504831872271702869627202117923295115095916749457280272522005734938741037598450035927506194110470773335149569385734539282450060183872330067340758192947314242690895981426506475435447800391022595778741592344 (-377586721283909758894955379/97657750000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2465971375596669813510373748037341121657636375105978699393117140791672043362950125749336927265169917260354738770595003991585905684956914810966700222532887459910524552743073322893283873068360292554085823235697277563711001683148728468785050791948567 (-188809576138670177943492003/48828875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1754074541403088835251386232436610093369871824225373742467602668321061969928352146619600867119804698694422545812505882650318125267340181223864558538017022318381839115803034287698069171766233771793356130117653455918904502489022297542062158364598552 (-187330222708836440888546571/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1146899342722650921812958496996289988264039890941429267698012634087368757023297256889449012422146419784392606644807098069362271520254743311421509792195225007958291247435875612953755005953709309930597340692234932071152334750936062671383464294445336 (-747415522932358831576335603/195315500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2732528690745984361066120010435411397142892155302551891418670593950684154416393356756881951977497954588735143656763095513858862417841681035374545845481087627705378906336634767447967522236440968655417591141629117811507586347404845261944606235091225 (-75383640456300513659809233/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1905577872206198779015067113973410293931258840534349617384489097361488855522756996159669519618278628007461631325115294026290546489683228681965462612155174434407684443418860313953791761927278731116235162424722860286837995419498260389225555405308185 (-377390582187010672666080999/97657750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1590821726371410832125971925005704271153597757929569298190646439638810591578445614400757897702283604427351583122267720383285885341592675608768378679574237580949552422201653619098656184784297644084291587280413986095827958253371427131226352959324442 (-377249872987637136888145791/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 878811744307921866459960184259145280978847956190338002278874859080971204872940668116846893063229523658654865067368981835667782212503402571707917543915278980764237087170895765043011540046641258817462381514563459847533877328978647580292937643802906 (-93884125438513776693952323/24414437500000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree46 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3016032191543972532202669707156942267421093925791146855028074864774612561255802153557044503599105744718114208886957466602463710580981737474512601371189530559620314429730028031108987957999632207054851180003653126386025560102202971073217840065343619 (-93304917203961722453154699/24414437500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2911363301066870451041981657718326396118089900040505459133530671558980306559654601348357803931523946609162399484585152257683760624900133626310655029333710432334393374591194571004311874301173886810499054108718419747169262896981334164843538781503619 (-373446715039709573021920947/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2705431833610613902899306053085273522133915744363193203315931953666329090526963621607753547675819792655453233446642162417652989752617638456728512666905848828978265874582542121270883711293513022788659308402046161216598392543684809984210908752195715 (-375659311105762396426359531/97657750000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2202788153891187393848307329116928438568323818082593546144665092678337721513162986072177030894379817161735015505137759587424827755832686063393526957226099154713517725772806478492218443266117822661580482825128147571702159012757454580068137674006805 (-11763137934244334500537239/3051804687500000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2431378940924663962680039113687174039646513059417230522091804482753799239883474985040747155690874119465422139668543760900602113268720819370696165204085749032245690588870585270434728336417705342857233161577394929124137710119593092444901844385063193 (-74364123605812981382060103/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583502668888727179645969457468664071479477385253586691967589225717245905875310291507457245253308608222492737267301741014865655398263189704122052200321123301310226265581036575261233026274672673102610774701663227079379120089390877967866873347105050 (-23484280071216970617781239/6103609375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687447871424410273566041068730573465651843835525219308741667311434421970669719286729579684185897944803328386410355875301922434491333556392589889612987159522180208971021721404289702456690057405124784615971472773925642868227387400547966329436299542 (-59187619940277462216159/15751250000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3313759114112851768987816811960487372714832886387601391535501155588748263244664191628836255960129669361544839984585065585717957560169583239953305418500859921473511293526942598192006032481001005252004121864010184563695395200749325959468988768145539 (-931820714514282853941/244144375000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2875452605150871073092526314381308464590053459769751281476710854578210495765263574575928253081430178295204017673492181996723879995267540069819240246411162749818443051102926231644506570150901028644340039845547381209176050232844948246955366978797699 (-754749056048525965468941123/195315500000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 828 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3319296691723907760595082244829568033444218110706719722652237337494604590299178785755630927538868161629202623358345052679578791764673903134007612921736623009912117829138176546682293578729597851581817989813454518188716560317028533143718664341160200 (-46668893064195422615375571/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2867097921676580005172039971251341859112216282351138059038996905863485180687414158199550634429443217408439277350693787481536448238417364830775120226427103670735128856586781981860061974526192886337979211089612445570329351666921982403676427469701384 (-188087173850166886776709629/48828875000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2118692354022550210293771077424953838578434652113009672590851176327665490358230662173200945004706941820290298096427969240262246039789465446926978464707636112692827193925848289123340353648297622508621271603246183453803914045795705727816289776521480 (-755367876013148349881511657/195315500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2749005041846453995004643208659671541331973837931183745104236294678617374945854499706617883257670071266403408706484846611413759010776312753857329270304982329660953291657307001322017807579501419454901922776060069642923098942220329840506058320802056 (-93739642627867608751838571/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2018042296681690084246571052346333690460044835372146642972840789550927062619765194898670728079166096431618887834961845490479478208396346544666741312150742741633873150770573631858276961679937159381963489278836213944323223961728360768987717819728136 (-376156252045989956220656229/97657750000000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 828 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1919108159086179195487165315635548554167057354913889332332263581163890311372639472738080684850902142600336729836583052247637907538225511063656637581261218074940732402718888913864519379142250441604220869937113774774472869149321021515350458220749065 (-75344952943058056308406287/19531550000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2306477236950626113173052753725179347269632092935566704655077000318380012255838170962415097410796167729603744280918901721547226831226742084541524972958659994481229725485774165357615141592160301882409841499744849105649716596489949209017024538362121 (-188201833913836822354562451/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1714020039174093161853527746147535053907643355176906934412935126357098443025071113091739113770964989252365523171391364356969052361890305260770563615533938064256839406857207165095107356280008534463919873018171223997520188422192880217815246412120329 (-11753413119460699553265933/3051804687500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2096308168181480293930669022388598172794881841743312239157712685568700631988877284950874676086804663030038205548070566316880469975553893708031095046270062538252613200246616118486223246813110926618557894951409498715433998173651658545230977535226121 (-751183238511259898525970213/195315500000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree57 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 2449088171428069320725558777102626529195870906049479060677299318236716446319588033600793026763520640427363363940402762894040102346733011013070209095437926022008001577709836228957298193729179527495114823572338512721009028587471224321892192252387589 (-94174189469394348917439051/24414437500000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 828 29 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2775629954632178680206640149092671217708546023165966791320154277453122417573042765932469156456291620521934794241055117052828635962588121518426820921634804465985805312519162741564133878482040578826810786622667031589193970070140350392253428735238273 (-369541049610980970587527893/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935964821431705588381760111360507022216798584133218309804392649565359471791402864487175983442003798344192296216505956471438106010016749730286171143214538487536492043747588313241099250374131969545431367376203468303470143172940651916714815009910913 (-751957159351653129999358179/195315500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2304720788180052673510471514395001251031981158383857554298522628996954970108176071665690648022012345604330943662448993750728634848473498166065794552383885740328229926883244398753976978033637549218305804149431551371705586308659425988240545995546753 (-745213836899273638414308411/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1592256052741627905021791878842475061024006231306982546313581227177893218773045573034874533689288039599521345723918696330085465739262678339944739446586219228845169280372577901735103169432855022436176035159350211605044248577942405201401313188278552 (-749874202761552592541456421/195315500000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2687711845724549603534766891631261725810611164938053328438187078967711975149989930817090441464880076027226265701291126141796427863717315012139596286808272153370891294510627836373572351094012478800307430159846082199867762121201999496618776880705817 (-23544790366066168661613993/6103609375000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1928106983173458073294631773883374189129991319504508549678358904459181265419386489951459130172094507274364592780645837173900333718693558889960647116542537092190418370179061036230245895331484239995107796327703055771338063643772173872141564008325402 (-18805320880439047829103759/4882887500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1489962121467611546952742836383459697156929453517166457195108626556509983670728104580126381244127560119068250028513064590786026816731144474025345015862801439963116787885932616593092113917316586642698366440730669129616657149216522508100827412775194 (-751136412006433831307338593/195315500000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 1422095565461457015865490809622405054591774272811864474285835499916174961458402075804347599327132241679015031692944620119190955772762177660758232089850968953991090568655137507134551500735847330102392350184784645520597842596384640260269828140228869 (-374830544808774579994529679/97657750000000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree64 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree63 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree56 packedTree71

private theorem packedTree72OK : packedTree72.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3339337122585682584688288191580281440196691966271955538218759956428450806949401539133375141383380709398626744343833253996567565973396713194076528076537996484824457719686632092328107269696273863201889634667146620474679791595662578818850346736443665 (-187802637311847317230182477/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2074094329271625728450618160936810424733895839958186153470840270034611645277322733716909190891031922889591740156628775029140809039093292540526555520029586368622739421344137227890813761316121089343731235561459218599386852953952217799511931012542593 (-149112960272577398898167151/39063100000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 828 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3341853803142398527478365122343011917040430474310018833720656769203047102318411982571766517689004193919557812787216658069520230867276064986532842903160525533623345039306395463938646996631545466645187675551462415917058726193639814811650917167456385 (-375888345814060968426694917/97657750000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2304559792097202679254885800922045982968998468151859071922055341943321415726831219531164379147365609045147458407899250439688312027940509707291130141631387887485046169915010410934759002868719303346882283654189458691005203309945246966238237561336081 (-749304874501093684022490579/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1909589386154723787116594414249087850336982581220182696779779140565943625974407233255142555162338810885041105697191206575235173332227667853384393696556188005459265122482224664795522522264491261463937513097612726240033875997180711461918425508819073 (-92902151639150633903726013/24414437500000000000000000:ℚ) true)))

private theorem packedTree74OK : packedTree74.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2125104092697597459799226547965202414241066509377349774532204088651125600699233388297837299097128149979771693648012949265982403046608698061214756662141810718008711249352511498202508283641499191153026831523486328475935350278432707867300742137991443 (-37499824390921768771149717/9765775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1395035460546261123633843092195451165027583604912649236005017639838255655082266548057141931037513757152419040551995878110842095515692546759706403905811793361946991071734232815906359668726894546113667932101788244339733766945631205634190830133481748 (-149999234044009955628032721/39063100000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3315240637522726012186989645817930639875332718950947943183003463677767371814839078443880084691587905909239021511781923656885812062132537775521303923012597567479487989227669096981673507571778501963027885376261638154660845423452231314599910821556499 (-746388490255114567930437513/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2299373066651814457114662840422058653358667722924715785038390207257934714421683996292873433123433318333210111875844440731984741402173744595540893587198017061906122208317560563841616737688846358473364662887117282882693890656255144199846027652231443 (-29993488367159207847770187/7812620000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2495095595635881422917419377783322408483275764647020876022996206436403616692588093261509908849473172359005680920268296836091092443034882672797821070302222356086258901838186995934636183118449531497533407686891670919122871140108122195722128343482644 (-75023373767052936601881627/19531550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1246703552013927014304277229541338791200180617952514353125079708608408285025819588940722195499012360780493868014989433491187869851744306348614907045426032852940950893864039194240283163887572002052014956077316297092922528651663477349575980967391508 (-749274086608312845192072753/195315500000000000000000000:ℚ) true)))

private theorem packedTree77OK : packedTree77.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree75 packedTree78

private theorem packedTree79OK : packedTree79.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 828 29 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2216286950031131216920966014687382348873161414458037209153458711710762306242446002129977467706005610366642647520983114029318057703439829896863146795733204562656874325489400592082092783812792870108043431408121114605396759589003347518188470237622545 (-751135000526451797140581393/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1640103223806561338622692149208213262948821944215178840718341082791702045365084751063753749185631968562296013193495038085085440469156342016775153403337582171924426490710319974776469186084244675265832212935765895014501642108857043218741725168996625 (-751005995839269227175927357/195315500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2379789841650973063299818588886790082478320957014669468649172169254058563710751923372205179463103423654161220084981061266490375378511135996700125286513020113303106375573920961493053572063632321099991286404918733210479053809820791786070161862529297 (-187080857574170776612402209/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1663393608437217760988406488344948753899460031332356450645116550145526877087950041659660163237539327614973263624380457617314362771231748762922924228355086855029618542723821076105573933276744948320755030273088140705088207147351345193950006358602001 (-375003709048831541645261607/97657750000000000000000000:ℚ) true)))

private theorem packedTree80OK : packedTree80.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 828 29 4 :=
  .leaf (decodeClippedLeaf 16 1065851372435398554723856690492660356980829657035285457880552548347433389152175053008508093238787648320179262620753622487164966180388857114959068342679263073571573099870704236848555705833145825805632799495114560438186655399353207762745947709390978 (-748636225250316062612046579/195315500000000000000000000:ℚ) true)

private theorem packedTree81OK : packedTree81.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2302333274356042775459591730646779488177716922005562261836248504707771815111468242534782265897055832150760980998807645872836138118946621152146168829403663041145770719378684514665650777140864547490360640341523795238312105172290464355710745974022417 (-375890032243118699515808151/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1704447453282409820233929661874721992435017099032762370140805421554053578737980656373171996580797084270401541089091573461271787965617694569560392087792096928314920410208287162696189254456796481955628601308227265997008436032258982914156074217034001 (-46980897226737592533381111/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 989637426095738753124853461978355174553476111942273835223544207031260812221561710470765879206049431802589389632716516329365324303438201527223995779793962891736199903921898681274881513921365266174085771733638290899612981755265239863797222563258497 (-37571046369641924275742619/9765775000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree82 packedTree83

private theorem packedTree84OK : packedTree84.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1088775563257805707857039293972253082044081998307201701891178603272022857215555445209644139413316136443104710426521366133895524205695101817574788696979854304742751825418884910677278006983422070894064549592246654374333638353878705200515070381297939 (-755266753374870835002475083/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908680229364340388391632736257930196695188680404727692692081557063430263747748572695471102925074330612648484905105879672511792490699071487952454307002636453346336107675635368003666853787060951864732501912982188155251919616288372883879632615710996 (-375125212387626024042319761/97657750000000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1484990048783713012069942110976430179625364568649581254638186463087484020808157722348944892258323053117842879092200065334267535987048138864128397648745001993415772487582558403636622879603420354820996400124512460253517111315267227136598090535121171 (-754370490546062940779139279/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1127033426301110933948271113342655643727806706681075214705454018333314255844079474716386912517508727573317260287392488180914166821537661604260123676233896934891786905546354028081194791308924204140810842964658996020325191324945384815515380653207827 (-187655208922097735724904767/48828875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 785002626977363266945859644252153642916773925324383248968852116997080436110460309563228549109092103769211096586898070181067840889860897152326679088258372265193473780620898735970864397064700208812542578590639257200769637262442547755662599514919188 (-4873385590014148347282267/1260100000000000000000000:ℚ) true))

private theorem packedTree86OK : packedTree86.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree85 packedTree86

private theorem packedTree87OK : packedTree87.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree84 packedTree87

private theorem packedTree88OK : packedTree88.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree79 packedTree88

private theorem packedTree89OK : packedTree89.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2893240523433970462761420566183020314950219691558829543408780919322238539417345667537761101952210143856162123628866462005085357322290426082373442801495319939819763443243164546316579433069078043447066878329729855866233154791534653652546489121804556 (-94063685524188710978424741/24414437500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323100898145591254610004379890891920795185442869720799810461511259071703800217938254463862811045091340236453078662187381458979043432529780808776244153864574040282264571261342120292336149502837120237602021065167356081832201488970391319086809886849 (-93444759770406978998982801/24414437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2784868045831100014763209582603398252535857155598065971695661129646060361489403423082136554910506403626435439571106683577679223151480180314374410592342813085679539500468859879312440905220177901058066774756718815601458119062302616998871504460341516 (-15055036405329214954017/3906310000000000000000:ℚ) true)))

private theorem packedTree90OK : packedTree90.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2569125350497870643911134488928643478860376809091067508359002028914722749623833742950124244066642248073842905556520626180502505371228034199065862189634161609205303919991147592121668549695631281697254949708795705393084972548324150836617319684796685 (-744867503576911830649777671/195315500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2370638564874335577582400260452560183764637576990542386128647518225023489622981242596663222861494448571005584233912582690936572695633327724388773899439055483271366998519918627180660938095991592646111184198931567598616964333161355838382495020716307 (-749311886498015787375465837/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2195085841860201325556892446442149130491521471273019612862515943781081200346434945576368671202392529281892351354119639203448196925121823521218925112126573135276298867137478041400732268037171002883814907813119920950862228624631293581557810144563476 (-37565842528086093497514873/9765775000000000000000000:ℚ) true)))

private theorem packedTree91OK : packedTree91.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2253095223202431527216012329235586407627148791678745973720462649576793085628463394857781730765855011128888969190035383232850167354851052949178991190469928105707548365271024846364266111325894778069201712739977469588314349912635940241112186357453073 (-753350687259641402280654849/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390979771002119064311520847187983492961305281229443850254448733603076397172045008132216511860235047598340409711787161575112709786672038752076662605239191578391677466078447394673750151922341810273807227480355192733024576418169307275125121491275906 (-92227466538530570432302101/24414437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1558874800378718892314480772107355007053545357101846596223082878708639154349938561164468485025530503734871019152567244084552767632793191987468689087320528119893381408937574859080596089282836363932951563315093802831497578708445123872372499305709696 (-373827575984532236155324917/97657750000000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2613119972036482265210991178913428347273903150763544906227517495822068376643992516923293014817754163740074366501212779602357056206670127127054099179339080111929974149439419823719794215059474724791856318680492440587634619445688712187907729449976081 (-187207436231522981107558011/48828875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1824895184084597615884655470164893062347519953438320873375449678392804212082879649780940836199247795888625516134921327863099537935025296946238600307985136446128372293580104913049228142099099699381698062566617442616093055019784861315853639964332305 (-750441736853763698816640393/195315500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503632775260790048877968288043800311018016915274467833543295618574810441533578444194243182597905080592507604673705147901579701251348588784244185545443409411165650072145631924645414324291926664277972351344239014761510611422418138691328072791072897 (-750373282217820403083929799/195315500000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 828 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1411748968956931510190875511216528194298771718770176299492187235379704064258262392745368363899388388026681699844821750413336818303686434026766458192043840924122500111836458865555439935040080572089557062134064221404298368181189552512811255939834131 (-3772758984029945405649/976577500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1096354308646332614636817179308816977351546103259844128588261817444809206495976098246824602662398172008136506395376687133013011893538508345960714161339501714069518765816406105580425859955251915093609154497570093153709915765045273329407867171852564 (-150728307061052778360058131/39063100000000000000000000:ℚ) true))

private theorem packedTree95OK : packedTree95.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree93 packedTree96

private theorem packedTree97OK : packedTree97.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree92 packedTree97

private theorem packedTree98OK : packedTree98.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree89 packedTree98

private theorem packedTree99OK : packedTree99.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2825117587482257085257633505746812911327900401692403883037916986884846890170786620035906800007273367685390180689707811188516953696810373393583003240185494800169260452841942024724433752895600065584385475529925709173088803946116512218125741719347473 (-14956844202362761319571/3906310000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2759252451636289574363950202666394498690046599039468988489819306830960824748338384285444508089648955716247911051787024836505132143362045397559640440448790696912283307453109298055800185596766011125829897614872967958448870258476457109331217322500225 (-371611320852938278749406779/97657750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2383902521880971603767203927010799112098313694290184365324400942015019076700629666192806476875756019541313976976965755282967024848755738287077647319815882940155257151568243396640010588645022369093377913233638721419367582342662207795958796218327308 (-37466584022681432000797821/9765775000000000000000000:ℚ) true))

private theorem packedTree100OK : packedTree100.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1963819956833364832387952329257402372650916862482765400922730641803163268277369447623229790615412717801881951601843892945273845722653461207957561237783409011615646212904502139186040632909909989148117101837717814095836595401323134980580634329407763 (-377491599196966823677343883/97657750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1016993346010599007884996470507102326930180855226664891310580844490229923010028231329067586164945469202527949567024141436311037528785282096216441026033635372574521068292018004032221852304469309229138661524389107331647124826507381707028640874422548 (-75523451696097566552531871/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2114655626644451764492285068053629188772198324295350430486001700610355609944737675755504356339503075908138515636245651054026927320989001028568495034333060134723789774089056488922734583734395666563817358188509871792275717770102888924048443000860801 (-74810820679288678126019487/19531550000000000000000000:ℚ) true))

private theorem packedTree101OK : packedTree101.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree102 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree100 packedTree101

private theorem packedTree102OK : packedTree102.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree100OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2372455598807295472428477441832495917337885343198807167984177604587903333114297558596898160091698674975698217378113315070595095216389640722611774498015544205490765233801787309999239900862458044995984402178140395015647761028619730324561494977294465 (-94178529067226300344325409/24414437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1980593555514725228796669159145016164632060619672407243067265685193908916715750763325821146547086958974156336484703577507116695606321762106835955266051068499884003038482430655263810623959450989824027594108603342473264973094446470886909177293386003 (-149928276127425427032180867/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1892677556408537979902269783868879637578071300160924060067779155570207325986260430755871349719944993499553350383876186311543047885315168091877560720823193167620496871511610136129602928136654970111048096122625804396661612328793271163438192284410132 (-3001452767074550483942373/781262000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1325130862394400481480994756592658386985426016194302554260158511755142128113663903368657819525379982840511958420260567565500434085870631764779703570273009288101716978927680587649576212897673902968018623719914561358427021611491664537875593212768525 (-732137354989463013238775529/195315500000000000000000000:ℚ) true)))

private theorem packedTree103OK : packedTree103.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree104 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree102 packedTree103

private theorem packedTree104OK : packedTree104.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree102OK,packedTree103OK⟩

private def packedTree105 : ClippedChartTree 828 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2196856095504405029820995030259934695422881320634081797934435736153668643249863949360498489079774051488506067227589941387186922377841708112860631700387334199999867200688053013999264134633697605652499102182877947590200059751597016306902807455182977 (-94352109540559381033719483/24414437500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1209615847362798340006896970837328718498125214954586118381515167119894400043219834742743824703148922631258551034112027294925600736492131842026591916796052370730257341705847326089558552767555943482217060696950198166627173422484945592906904876830995 (-754582476998797728224299029/195315500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1243534526060838154048915327001260708629127500161763305653020046913745184274112159207109314532798067863266131739590715831978744143749040596793885164257744870045959301015095685584607023712850613248166097138224900488848679155860648259379477604540692 (-75193821728296754271301749/19531550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1326798048331140085720363245796970204184515554034064682255171666373715156838507401776693427493530620374893619135719192198301017512138346907111331325629924879014101396049882175299546218117980856954745739400037161828166943476489320001938311290544397 (-91518168541207987361660061/24414437500000000000000000:ℚ) true)))

private theorem packedTree105OK : packedTree105.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree106 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2322445282185245802396321174942557450477639027512414415350306542255546822711994864057244415985305519051919959283294535786283590307505799519287430380520884631992946727026962383242214509272974770639548409436363227917164615033760947642499502952624401 (-47150523025914187561439331/12207218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938411487836876110902466291591801533266888763178115405073614039430092188597615184713342548503585314449533995890012600874174959165526481153501701190409784719753722312891009357824710089162154525423770577045784478546524157009338441783970392142217345 (-46753430903428012729518771/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2020984349674747198827117818069995082352944639299171614260858233381162247498445348751115761704189523576954324075861910540046605028820137629252928188231761554361836014415021531074143190091587354537251600031725945052062831545434369555251950235058305 (-92290024482250138665587097/24414437500000000000000000:ℚ) true))

private theorem packedTree106OK : packedTree106.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree107 : ClippedChartTree 828 29 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2083639097040596687760852090204366102314055988924124442337176617877452693060898867445844308601066948024123099273302071694954534540770664976799468728381520913093583860517681468728142572963897611608096415527357388213152619124779407472304193111011603 (-150277631412057163158009291/39063100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776271137244371154545903455603333155589046666414317229229752064348402000519974426782210882182477609030766089602926708717443161331894379849330164566005472891630041743017119772032030386235673888680407198655383919048223526241476688347234499751100692 (-46881137907012898407662439/12207218750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 718324931060114399632245567379672847236392168333354589046179951402299103236111752213582632146159828965837404326771813608351812742955199256335112108510753346453195104163720924069702070093475090406632870503581070465557453240601771995351106878173453 (-150684111066819715734255519/39063100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 345993059243615497103350173818115579255493620832642085569094665047111206156806757239015058406029679332929997300128913654886764495324963426924667335305930538629014081100845118204591495282167535223329957643947785775833285174281252211407503282200845 (-74465914920513832660028247/19531550000000000000000000:ℚ) true))

private theorem packedTree107OK : packedTree107.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree108 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree106 packedTree107

private theorem packedTree108OK : packedTree108.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree106OK,packedTree107OK⟩

private def packedTree109 : ClippedChartTree 828 29 4 :=
  .split 1 true packedTree105 packedTree108

private theorem packedTree109OK : packedTree109.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree105OK,packedTree108OK⟩

private def packedTree110 : ClippedChartTree 828 29 4 :=
  .split 1 false packedTree104 packedTree109

private theorem packedTree110OK : packedTree110.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree104OK,packedTree109OK⟩

private def packedTree111 : ClippedChartTree 828 29 4 :=
  .split 2 true packedTree99 packedTree110

private theorem packedTree111OK : packedTree111.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree110OK⟩

private def packedTree112 : ClippedChartTree 828 29 4 :=
  .split 0 true packedTree72 packedTree111

private theorem packedTree112OK : packedTree112.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree111OK⟩

private def packedTree113 : ClippedChartTree 828 29 4 :=
  .split 2 false packedTree45 packedTree112

private theorem packedTree113OK : packedTree113.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree112OK⟩

private def packedTree114 : ClippedChartTree 828 29 4 :=
  .split 0 false packedTree28 packedTree113

private theorem packedTree114OK : packedTree114.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree113OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree114 from rfl]
  exact packedTree114OK

private theorem numeric310Signed330TailsG0S9Grouped4Support16 (p : ℝ) (hL : (12601/4000 : ℝ)≤p) (hU : p≤(101007/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(12601/4000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (12601/4000:ℚ) (101007/32000:ℚ) (101007/69007:ℚ) supportGrid310SharedP101007D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP101007D32000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S9Grouped4Support16 (p K : ℝ) (hL : (12601/4000 : ℝ)≤p) (hU : p≤(101007/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((461496993039/195315500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((44714367239/39063100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(3115282982513/2500000000000 : ℝ) := by
    change (1:ℝ)+(((615282982513/2500000000000:ℚ):ℚ):ℝ)=(3115282982513/2500000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(442899373981/312500000000 : ℝ) := by
    change (1:ℝ)+(((615282982513/2500000000000:ℚ):ℚ):ℝ)+(((85582401867/500000000000:ℚ):ℚ):ℝ)=(442899373981/312500000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (12601/4000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3115282982513/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(12601/4000:ℚ)) ⟨3115282982513, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(442899373981/312500000000:ℚ)) (y:=(3:ℚ)) (p:=(12601/4000:ℚ)) ⟨442899373981, 312500000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S9Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (12601/4000 : ℝ)≤p) (hU : p≤(101007/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((44714367239/39063100000:ℚ):ℝ) ((461496993039/195315500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S9Grouped4Support16

#print axioms solution
