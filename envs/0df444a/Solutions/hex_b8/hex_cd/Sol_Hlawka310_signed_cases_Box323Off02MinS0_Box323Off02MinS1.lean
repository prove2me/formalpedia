-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off02MinS0_Box323Off02MinS1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T15:43:49.875651+00:00
-- url     : https://prove2.me/submissions/a4b2bd82-1895-4870-a756-e32a90e7bf00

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

private def gridExponents310SharedP249D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231063560610, 10231063560613), (10463816071566, 10463816071569), (10698244006902, 10698244006905),
  (10934334149981, 10934334149984), (11172073581951, 11172073581954), (11411449670808, 11411449670811), (11652450061005, 11652450061008),
  (11895062663576, 11895062663579), (12139275646751, 12139275646754), (12385077427024, 12385077427027), (12632456660648, 12632456660651),
  (12881402235532, 12881402235535), (13131903263512, 13131903263515), (13383949072982, 13383949072985), (13637529201857, 13637529201860),
  (13892633390848, 13892633390851), (14149251577042, 14149251577045), (14407373887755, 14407373887758), (14666990634651, 14666990634654),
  (14928092308118, 14928092308121), (15190669571874, 15190669571877), (15454713257799, 15454713257802), (15720214360984, 15720214360987),
  (15987164034973, 15987164034976), (16255553587204, 16255553587207), (16525374474626, 16525374474629), (16796618299492, 16796618299495),
  (17069276805313, 17069276805316), (17343341872969, 17343341872972), (17618805516965, 17618805516968), (17895659881833, 17895659881836),
  (18173897238661, 18173897238664), (18453509981757, 18453509981760), (18734490625431, 18734490625434), (19016831800891, 19016831800894),
  (19300526253254, 19300526253257), (19585566838662, 19585566838665), (19871946521495, 19871946521498), (20159658371686, 20159658371689),
  (20448695562123, 20448695562126), (20739051366145, 20739051366148), (21030719155117, 21030719155120), (21323692396088, 21323692396091),
  (21617964649529, 21617964649532), (21913529567139, 21913529567142), (22210380889727, 22210380889730), (22508512445162, 22508512445165),
  (22807918146385, 22807918146388), (23108591989487, 23108591989490), (23410528051844, 23410528051847), (23713720490315, 23713720490318),
  (24018163539489, 24018163539492), (24323851509988, 24323851509991), (24630778786824, 24630778786827), (24938939827801, 24938939827804),
  (25248329161969, 25248329161972), (25558941388118, 25558941388121), (25870771173317, 25870771173320), (26183813251505, 26183813251508),
  (26498062422105, 26498062422108), (26813513548694, 26813513548697), (27130161557700, 27130161557703), (27448001437143, 27448001437146),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP249D80N64[i.val]!⟩

private theorem supportGridValid310SharedP249D80N64 : supportGrid310SharedP249D80N64.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[400451103294876022953902215169342148225978595878542004724736946858452552989255989504177861681668100881241697779649937685086051426293646125117478504169606332025308124344759583379003521808956832906168056271381395373009332845659457324367945936529256835910884307967050839012582175464984007614715923516641609503612993623743107839420534609415385602699007697133665069267905697806230407753397193827506985296765905469956195,
  878875194905694586443663769794810379573927623176184768903498475389512760520191348357749622667966466865855960256797711483550189275095243192815938042445176507997843814225635024794894972558253233572600615995638980434078187049674464206408688577390633984312469829058460173159810176095336884561141891761692874142873108979317777877586169780801534904222864502248868754560159898612966789912188293187053137833430107360262987,
  878779174100029460949715008737699535233269869217546545934800065849871331035660167845962009469871404971708964424952412610777113096334224454262543286550344954954797989274782614886633599461749653982865408595591955264322088249897782620353848662044344560002234755275369099319236162883957119603676603416130074231392375138582868671887229093318788552399408952482558316086615614698342397127660613705220175574261941574552145,
  956464476763591251371451683000087349442773025150185262430511703580012168099566650920970891435541115846304637205420286359104258394285285985182077818233771571482175749222127682671784171327808289555129602674809864088973043659514002449243593399359102121496218744758978175341498326498791687177614906113291239848975083182323487138240671819871424619534055516652127552220818907829786583599776488614678334355190028282327448,
  878689051295050136720770604908711385117304454353493864476242801378403778744106289092050630202380575779898810645104703582138337788637268531138309293576404123613372946286011166778936214259213935147400533962816234229242699491553871692934622472674318689062865959703949543349496532856088275705459559303842643964880564409594535488837343947922695601145633019192509195467693437095827981245506411350340232213920263693272899,
  957761147769351798512185068396683718165442350433336670299448283224995225048868956934754464793257455495888458689855915138655832465610442605452794253078342255091058677231343568399640659450700679758618078528319915558273946862730447905245240074925785677396480912858875627886206747350596830358171895020545427315604579417620923873364310608511654276867311478561401494114233462391268202881198342506451379728392879087910524,
  920331558960160863453474505375673316039284106353969930864544941579736683208030535123599949851217413774698024076500081864490487231876764113163116858786535618226542857554580787714511905581108267238400683053327831490700858339615290447927914286669540515591760241367855200076792328952123696245488033294041126068103445536820633833658660019230974111321492682504763731869368211573016614750407522953151437962590564350653233,
  878089623151317293451753651632359332047010945235947842632118244192338058060675200865449491359710077934274989704611920096406884956402348263904109304234199548711342419734602359746551399389883537267557682606393446655334966977673898083785588884683170474601570536739837866527548036442001863252705569473202084230821643247381380041570321730650620625679169312757239315208038662515277155750970471600183658818578613956784463,
  398041269246463658370610361747765678724541158281519809483325523062291075320326029764964326543027870696154460882663166152936783859035840819593465918931037438332981476202082899739161512236270098167084096060152936995151153118153938342792260603533823916521638906842283082729535068282901067697585401177870033330037026443423138918743612973756294870909770543856988508874027571106541074274392304669134215122454361412387642,
  409733984893725388414852486527921966388073341665879943898347839594219518556443348744082822990084906506972922783005738051294566943471315684751551562120685792044858289472630275053150349097931992732179561146586540182762381555849894202302959825408639519200512032670679989299804018032185894426489982343066888274689850082820186167968296238897135421560154774139996541174827420740074559119073327934441664047488137932757473,
  888772274197364034937663628641789728570052580750864250000503069795547710325615662709776609957053871672721319377176233259004731144147658859118526187074855004833104481703634658252187839295762561471326266330265565920857927446333528997370977688680932815832558495873256692352186461782999135984301181591875065083811365217503446668957989603819256728899551935159420376297915500832358576102541222969303547832935729597791828,
  933252670062347354855808721832868272721321147280857845514092639467649064193335850999430526911929422239678848856376301372755355961466001074470178177806427723882296847093183844610151913104208091422954790509642103121326036491112392475795319709593966676119978759174944776320588808978720090647258546433951406810061420467980563910888921711528005487585607039702557457394732199448224304066732612126870755574403575803753430,
  21015718960216872443170878622339195231108213647377779018439587841897750503414853145120701481870514327190]

private def model_packet0 : ClippedChartReplay 64 196 39 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N64 (by decide) (249/169:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(8433762317/625000000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996079989557/10000000000000:ℚ),(564673791/78125000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498798360207/2500000000000:ℚ),(150026439/31250000000:ℚ),(93737/19531250:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156032848031/156250000000:ℚ),(2265326669/156250000000:ℚ),(93737/19531250:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9997595909501/10000000000000:ℚ),(375113087/78125000000:ℚ),(69601047/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(2499398993819/2500000000000:ℚ),(1500430423/312500000000:ℚ),(34789561/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(1248830357023/1250000000000:ℚ),(1508562969/156250000000:ℚ),(93737/19531250:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9993044931781/10000000000000:ℚ),(377182451/39062500000:ℚ),(34767531/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(4994394863869/5000000000000:ℚ),(1283829777/156250000000:ℚ),(1283483933/156250000000:ℚ)⟩⟩,⟨⟨(7/64:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(1247814875289/1250000000000:ℚ),(435929539/31250000000:ℚ),(1283483933/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9993044755541/10000000000000:ℚ),(754375917/78125000000:ℚ),(34789561/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(3/32:ℚ),(13/128:ℚ)⟩,⟨(4995014532691/5000000000000:ℚ),(17337949/1953125000:ℚ),(243430379/39062500000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9994390897781/10000000000000:ℚ),(642197397/78125000000:ℚ),(1623001/31250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(13/128:ℚ),(7/64:ℚ)⟩,⟨(499367191691/500000000000:ℚ),(17337949/1953125000:ℚ),(86677129/9765625000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(13/128:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(9995011438097/10000000000000:ℚ),(73810713/9765625000:ℚ),(946447/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(9994390899573/10000000000000:ℚ),(642197269/78125000000:ℚ),(946191/78125000000:ℚ)⟩⟩,⟨⟨(13/128:ℚ),(7/64:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(9993666934079/10000000000000:ℚ),(69390909/7812500000:ℚ),(946329/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(0:ℚ),(1/128:ℚ)⟩,⟨(9994390897781/10000000000000:ℚ),(642197397/78125000000:ℚ),(946447/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(1/128:ℚ),(1/64:ℚ)⟩,⟨(4997192338603/5000000000000:ℚ),(642197269/78125000000:ℚ),(3584279/39062500000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(7/64:ℚ),(1/8:ℚ)⟩,⟨(2501690230927/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(7/64:ℚ),(1/8:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9991249922829/10000000000000:ℚ),(1733105923/156250000000:ℚ),(1621973/31250000000:ℚ)⟩⟩,⟨⟨(7/64:ℚ),(1/8:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9991249899221/10000000000000:ℚ),(866554437/78125000000:ℚ),(507051/9765625000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9993044755541/10000000000000:ℚ),(754375917/78125000000:ℚ),(1623001/31250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(9992991616449/10000000000000:ℚ),(377182451/39062500000:ℚ),(61425197/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(9992991421849/10000000000000:ℚ),(94296829/9765625000:ℚ),(61464117/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(69601047/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9995621386849/10000000000000:ℚ),(4517890031/625000000000:ℚ),(131784591/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4997811442979/5000000000000:ℚ),(564673791/78125000000:ℚ),(526638661/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(10486872907/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(1666876723/2000000000000:ℚ),(1666876723/2000000000000:ℚ)⟩,⟨(1666876723/2000000000000:ℚ),(1666876723/2000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1666876723/2000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩],![⟨(1666876723/2000000000000:ℚ),(1666876723/2000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1666876723/2000000000000:ℚ)⟩,⟨(1666876723/2000000000000:ℚ),(1666876723/2000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1666876723/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩,⟨(1666876723/2000000000000:ℚ),(1467639/5000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩],![⟨(1666876723/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1666876723/2000000000000:ℚ),(1467639/5000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(1467639/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩],![⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(10486872907/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(10486872907/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩],![⟨(10486872907/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(10486872907/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(6502958117/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(25167617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6502958117/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267180975591607513970329957825716694957445062179628290902836597797026789424553045413779586854476997296530288385589949189105231095755550892702772883220879419677820647827225167899653104456466030204810709146761452084420145707246036369969743737245825 (-1881515886314663907/500000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269618186960687646803168680574749184898113433798228104525720138029688668481346206846904086177222760243973905048064822571492807941545477416302536719252215682036796816447018640090082590893331206761521250655748950250530501769408096864100221720625410 (-1882919450763092751/500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269598443386702646019701349969084331215416160418198500084654243205370160005587487715637549898152217541880516315628619110516307585994535945459722900169342317183821145474245046695384116109163728427255595707107222260193317535490008112069823757713666 (-1882908072279558117/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3266518732361310122424543763838924520381769847854050168821218862241093534050031520358746717978828126142956632680758505169275761319686189082911891132262847670084518119419414551793565838067641428717764762672440030377433688845332053346835817168814208 (-188113451637109677/50000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269818774379232890127436536166789441272978775383647365117984702540359325499174942966318341780898918922464437222007836705262213498985842549641769118942994900729874115548795569099021390965376428183173231716224450954087638893708118920503732176220289 (-235379371608653007/62500000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269843753386425021329166869582598238117000196003976792366848086318082898441861849858279784857900728846185743211227782019126870348292168456674808783082372713313417969310234898172911273261670779523411363254639534695498417398130313040845672080638216 (-1883049404836035111/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269686455967830446219102282718003908022105284328009064839019362670730987557396111832826152790311815275878859371706309592726798235866115837746910836653596669214305083406745274826238485046217369290457416873620805529614540508102063917245723826389120 (-235369848028429443/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269852869812407376823391862045298606399827145133251744710781153630277809104089555922183529817894833823626779823013105307310507398723711755188733544994258104948054199500957418890508054188752864532621334599877464879779782960394883408911025896849677 (-188305463536090923/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269747562068844448258243490207518878251192547579935526298932352671368122382512764376554598932843971470640733144076492615460715125818799675551113653258863739462758098049129180802749793675871334839432417038526890447681885335833627921140499514720384 (-470748491182224663/125000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269676323711524542824210050978877581705301386718133009168660285909340960745608611521163396500671447318882193560722469738469227240151731990209851011742318167344716690496306188760389157480096130602846375356975978225822323339208105677287567684219008 (-1882952935606456881/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269859928530811178359864790787438146473527003762765398616764443626519274137103381066614270117399494674031496274398722324332506609622969108407548401248039426226988063640547383201502728016470030734436313819598962530918865532827119605192359371768077 (-1883058694645926423/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269762851617563211343046693792476988158728598501960927695839919574106647010519453916617987916303841664240033039170778574434576753452699099635439122130919268475658599173517175915215376929965974975238116866799539177828740161549210187121529350475904 (-1883002789971720039/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269712711274659541880691844090262050437195049658130647714370138704895502888912705828641593860584335241569976901081771731704880852666988259244254233730288531636059835821920499019934767987225651847507711672220751472396269232382984611999300034510976 (-1882973873074379217/500000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269868107267263330743431481381388865966730421001064372740147823526613149252755579998676847376257588625391301218251071684289733025116662810955869136501409411074047936340231947393499673111569034425017552690451136591435110865864351374253576515326083 (-941531712079844517/250000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269873056184225386760365651126688130405331339360214701482855934678349666263990628107051435937914575347154697086852316551707985407110569090080548294821937404869068798312173668709193922868167191681402187075487574399786727885832372385872119058039058 (-941533116838203843/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269873160371950703000540910510298334429299673940372121235148098647264456148374398643704577148820910790739149035058833266357144349244015625985537711474479841513482534942340346691034635653164631418072803045716811163031537388986712196865702015959314 (-376613254396023297/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269812262646388191165386084386546314727015255184675528187031263896605794014814222359565367265587221910893325965896610063371588120037055155875281069920183991721396439109673749676133323438148230454333704051562899375740743040276522137056214794535186 (-1883031269565538557/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269337166618045584943205915649159096049732093683924019179036728057542525385904061154809239874575458767784024620091057857788938664218404220788177057738104064143167721896843939114914906762306798842025643967524665994981765458718152023296019405898002 (-58836175632339339/15625000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269828099180666457247036909571527935323597319058957885588973500083807539313969733981731090072060084656492512553783659613809065067558815762111274367713000000957786053980074343362176813123118912605519817689356692267772411588589577119031102803083394 (-1883040332719733103/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269836564433364433519518447536903178817936008348260482492915578757968799086922310140040790182377035106662823259674004000470654344940278705704587684111313489465517145988871163652670331544485632509563570194720859093014322518899948874573220253958413 (-376609045135618791/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269861960191458696440915118614449306209770240201289010206076342262622866450927751776290182598866866826617970343220937529002057932249072688539765339788609043562577570281531985984434377562455901580035228729551812055383877729211423793488170470768909 (-1883059852610671269/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268768327683671996537740295671312416570311750185956801421573007802393931264872569244003759623473710191092102965616791473177388277158946312383167627946604415703416896017497388415589617567182182144915608411419501690844875693449013136012611069837581 (-235303755068163207/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269552392412025584243772165339266480887728820232267061353353462725943881669336456538525797620503809628260416374883140404493943494919070078564372179032817816277281685640746900878860494680002314704773263536887864896391317726242130948763222712533121 (-470720388776211249/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269873837592166824728481880900899194957069918557035128861161986616235265977088734672780793623365584698691002677269384100488126387321549914990973346412796267524215779634548976443923127563772754938471660433920959773517960966002118510037454485913728 (-470766672342201369/125000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3267592803623631856194257861546368337556902793754462818866918544341785928659965463601329764947724011153486717886409332516264270710878092557359608966881035116959432027107785779612870426478126566668759608293159452835738536899901061491283267921281288 (-1881753097943684817/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268529868026902143105581315379282433434951040971695296614762585507102457031242408961088797031264493446645203521383689092015421003665047165038761410391800025259691995056370583633331766862420053393534685656035754669780550284597663834358621207953672 (-941146367321938089/250000000000000000:ℚ) true)))))))
  (.leaf (decodeClippedLeaf 16 3264592561785875177657768131870610601731633292632532661855299576478174788912932601567905250586915188198011127094043037290599662335853637957570805771919755921465233389249042603236239289944033661467531709344066662455637813859070875492073734261342466 (-1880025268756707057/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265043616496555131088802649084577629351946756361158542063270204386619035631301139599036743793553184805737961106480267468186661572528694048550077787877805947273884257792617922057165475595012620510130379461004491599951231914992720784102799010091139 (-23503563026290371/6250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269777802556174539250800041328347827561988559885482398469398221154271225872740019144374618198876600562762874527780276675222767384367882039435500561964419505877337793140050983964280380748267782307769149052241299042204379736006933733768722088550528 (-7532045553583809/2000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264799113951705951052966148839333285215610505908014306027227817578138867694398268954741537700674379728750979953809250035290250419324487389514281245175223416005873604303985683697377754940168384255643727563950583143784731262081541146790641442967681 (-1880144212849487271/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269845159920719162415089354414334300182803190768471268162313920576306722842373082391831644832439879570074219002475817420161668173301831736628904606317468280357358035187129393479637569637641015903099983444444986138291409682659202164858183850295554 (-23538126792782169/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269222273603734995375461764640337791137696215467757096627186746371442709173481768357170279818363161075971852404350727780759911551928632107352432664123420982600771896318878432688761224730242178056088477828995193729025333333652296408598414414352512 (-1882691431474446657/500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265816012199651342694347420649958777171323403960749899702163654162344929629406484502323307310744169326180444741649870057324833252738729012009163795204389087337304647939589369427168040785035480990738010310354312519411553538503577249032264871149697 (-1880729843578848579/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269868367736577367856500594825677389540172730198904502127445346093791728659881785800875749599817159390516162975084118403948588800533639478750612323955611852876850627756345568937825012864889353575049640701319656817373418553844348087190572792447234 (-75322540958111097/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269507774018574087287866845656026467279742533955938446562936598423732997248150788770009108886874376552264355266742289143134331200016650286175055184980622293623038312297269860253453889792227209493331538112830301727170937068483504774236694115299456 (-235356982411170903/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269714378278268082810461852117159958032516681294698860541248199719591281696294823906082998422419497618850699100601248069266047524295906056191256278082080069816468154249069788945279935611222124477781839776349086405442461475452205651066419087835427 (-1882974874589270409/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3257900271612950831451248711222762905254651662022217295483768300808276259671923837992257560826539691297874343833273900907106456562574929646532335713674951438041530514131711116571338973805662581022293314799638951009022855644289813853661990824804644 (-11726070690263535591/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3256903820206137128560927481203862254075018680361785729770168233507699505104328738463918320461254907958391663224818047891176449992201437143902801731776141001530470309712649224327634818416426500927752050539319203760749113223926534708369630809079939 (-58612420286933931/15625000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269443229722618471902291769874655279674706795430989685639809763730544623641194909628659782677810726664218152237926887355637705641009521791151450209654405472277377703664432871349778798927034742499487729249158564217543367896973723753628315140227202 (-75312747505168959/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269088652845763850374776903778471450465696090380339468981458280328283782125012615303631543310146327386590936817474322121380179599892357971016532228795455359183294025878056867106118695596992538336865507065818522049049634586781415582803779532935298 (-941307266386784823/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269239360390719821424219830711132799582475354848878621054251369019465880424741703074533894327440706754316976103669748237099324600503567489468205366939877894925831660452054809444692158084629339164260675699097766033960030551385621190925713088815234 (-14708603949074811/3906250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268828782611401616916051970592185767566378044380897959255704445107622685062720631110531325635039324449944947034679920841129032391557202111730101126643183221652257254944538349270550253380635896733435181211844401549903632486258450797772577852784933 (-1882464839664098409/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3257890972858448247928575846331034987490084173375549900666112589979038017885159928934681857868956844586673444656654592970357288248923703783449176604490062931318425187654739706970773594135387874887469444500155656618222267436697504556347365443666213 (-117260373024970863/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266260555177487207738878085256063335739766546655814962471142263132213727613279445716344474437310826985813851795017007301070842627496983601366547743435030910897613730220829515066042208039071508691884924037870646435418240355722575992529551993241893 (-1880985836644410069/500000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤196) (j : Fin n) :
    Fin 196 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough196 : ∀ j : Fin 4,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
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
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h196 : j.val<196
  · let offset : Fin 4 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough196 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3267180975591607513970329957825716694957445062179628290902836597797026789424553045413779586854476997296530288385589949189105231095755550892702772883220879419677820647827225167899653104456466030204810709146761452084420145707246036369969743737245825 (-1881515886314663907/500000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269618186960687646803168680574749184898113433798228104525720138029688668481346206846904086177222760243973905048064822571492807941545477416302536719252215682036796816447018640090082590893331206761521250655748950250530501769408096864100221720625410 (-1882919450763092751/500000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269598443386702646019701349969084331215416160418198500084654243205370160005587487715637549898152217541880516315628619110516307585994535945459722900169342317183821145474245046695384116109163728427255595707107222260193317535490008112069823757713666 (-1882908072279558117/500000000000000000:ℚ) true)

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3266518732361310122424543763838924520381769847854050168821218862241093534050031520358746717978828126142956632680758505169275761319686189082911891132262847670084518119419414551793565838067641428717764762672440030377433688845332053346835817168814208 (-188113451637109677/50000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269818774379232890127436536166789441272978775383647365117984702540359325499174942966318341780898918922464437222007836705262213498985842549641769118942994900729874115548795569099021390965376428183173231716224450954087638893708118920503732176220289 (-235379371608653007/62500000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269843753386425021329166869582598238117000196003976792366848086318082898441861849858279784857900728846185743211227782019126870348292168456674808783082372713313417969310234898172911273261670779523411363254639534695498417398130313040845672080638216 (-1883049404836035111/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269686455967830446219102282718003908022105284328009064839019362670730987557396111832826152790311815275878859371706309592726798235866115837746910836653596669214305083406745274826238485046217369290457416873620805529614540508102063917245723826389120 (-235369848028429443/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269852869812407376823391862045298606399827145133251744710781153630277809104089555922183529817894833823626779823013105307310507398723711755188733544994258104948054199500957418890508054188752864532621334599877464879779782960394883408911025896849677 (-188305463536090923/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269747562068844448258243490207518878251192547579935526298932352671368122382512764376554598932843971470640733144076492615460715125818799675551113653258863739462758098049129180802749793675871334839432417038526890447681885335833627921140499514720384 (-470748491182224663/125000000000000000:ℚ) true))))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3269676323711524542824210050978877581705301386718133009168660285909340960745608611521163396500671447318882193560722469738469227240151731990209851011742318167344716690496306188760389157480096130602846375356975978225822323339208105677287567684219008 (-1882952935606456881/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269859928530811178359864790787438146473527003762765398616764443626519274137103381066614270117399494674031496274398722324332506609622969108407548401248039426226988063640547383201502728016470030734436313819598962530918865532827119605192359371768077 (-1883058694645926423/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269762851617563211343046693792476988158728598501960927695839919574106647010519453916617987916303841664240033039170778574434576753452699099635439122130919268475658599173517175915215376929965974975238116866799539177828740161549210187121529350475904 (-1883002789971720039/500000000000000000:ℚ) true)))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269712711274659541880691844090262050437195049658130647714370138704895502888912705828641593860584335241569976901081771731704880852666988259244254233730288531636059835821920499019934767987225651847507711672220751472396269232382984611999300034510976 (-1882973873074379217/500000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269868107267263330743431481381388865966730421001064372740147823526613149252755579998676847376257588625391301218251071684289733025116662810955869136501409411074047936340231947393499673111569034425017552690451136591435110865864351374253576515326083 (-941531712079844517/250000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269873056184225386760365651126688130405331339360214701482855934678349666263990628107051435937914575347154697086852316551707985407110569090080548294821937404869068798312173668709193922868167191681402187075487574399786727885832372385872119058039058 (-941533116838203843/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269873160371950703000540910510298334429299673940372121235148098647264456148374398643704577148820910790739149035058833266357144349244015625985537711474479841513482534942340346691034635653164631418072803045716811163031537388986712196865702015959314 (-376613254396023297/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269812262646388191165386084386546314727015255184675528187031263896605794014814222359565367265587221910893325965896610063371588120037055155875281069920183991721396439109673749676133323438148230454333704051562899375740743040276522137056214794535186 (-1883031269565538557/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269337166618045584943205915649159096049732093683924019179036728057542525385904061154809239874575458767784024620091057857788938664218404220788177057738104064143167721896843939114914906762306798842025643967524665994981765458718152023296019405898002 (-58836175632339339/15625000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269828099180666457247036909571527935323597319058957885588973500083807539313969733981731090072060084656492512553783659613809065067558815762111274367713000000957786053980074343362176813123118912605519817689356692267772411588589577119031102803083394 (-1883040332719733103/500000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269836564433364433519518447536903178817936008348260482492915578757968799086922310140040790182377035106662823259674004000470654344940278705704587684111313489465517145988871163652670331544485632509563570194720859093014322518899948874573220253958413 (-376609045135618791/100000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 false packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269861960191458696440915118614449306209770240201289010206076342262622866450927751776290182598866866826617970343220937529002057932249072688539765339788609043562577570281531985984434377562455901580035228729551812055383877729211423793488170470768909 (-1883059852610671269/500000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 196 39 4 :=
  .split 1 false packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3268768327683671996537740295671312416570311750185956801421573007802393931264872569244003759623473710191092102965616791473177388277158946312383167627946604415703416896017497388415589617567182182144915608411419501690844875693449013136012611069837581 (-235303755068163207/62500000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269552392412025584243772165339266480887728820232267061353353462725943881669336456538525797620503809628260416374883140404493943494919070078564372179032817816277281685640746900878860494680002314704773263536887864896391317726242130948763222712533121 (-470720388776211249/125000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 196 39 4 :=
  .split 1 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269873837592166824728481880900899194957069918557035128861161986616235265977088734672780793623365584698691002677269384100488126387321549914990973346412796267524215779634548976443923127563772754938471660433920959773517960966002118510037454485913728 (-470766672342201369/125000000000000000:ℚ) true)

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 false packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 true packedTree7_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 false packedTree6_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 196 39 4 :=
  .split 1 false packedTree5_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3267592803623631856194257861546368337556902793754462818866918544341785928659965463601329764947724011153486717886409332516264270710878092557359608966881035116959432027107785779612870426478126566668759608293159452835738536899901061491283267921281288 (-1881753097943684817/500000000000000000:ℚ) true)

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 true packedTree25_packet0 packedTree26_packet0

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree26OK_packet0⟩

private def packedTree28_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3268529868026902143105581315379282433434951040971695296614762585507102457031242408961088797031264493446645203521383689092015421003665047165038761410391800025259691995056370583633331766862420053393534685656035754669780550284597663834358621207953672 (-941146367321938089/250000000000000000:ℚ) true)

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29_packet0 : ClippedChartTree 196 39 4 :=
  .split 1 true packedTree27_packet0 packedTree28_packet0

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK_packet0,packedTree28OK_packet0⟩

private def packedTree30_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 false packedTree4_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 true packedTree3_packet0 packedTree30_packet0

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree30OK_packet0⟩

private def packedTree32_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 false packedTree2_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 196 39 4 :=
  .split 1 false packedTree1_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3264592561785875177657768131870610601731633292632532661855299576478174788912932601567905250586915188198011127094043037290599662335853637957570805771919755921465233389249042603236239289944033661467531709344066662455637813859070875492073734261342466 (-1880025268756707057/500000000000000000:ℚ) true)

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 true packedTree33_packet0 packedTree34_packet0

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree34OK_packet0⟩

private def packedTree36_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3265043616496555131088802649084577629351946756361158542063270204386619035631301139599036743793553184805737961106480267468186661572528694048550077787877805947273884257792617922057165475595012620510130379461004491599951231914992720784102799010091139 (-23503563026290371/6250000000000000:ℚ) true)

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37_packet0 : ClippedChartTree 196 39 4 :=
  .split 1 true packedTree35_packet0 packedTree36_packet0

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet0,packedTree36OK_packet0⟩

private def packedTree38_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 false packedTree0_packet0 packedTree37_packet0

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree37OK_packet0⟩

private def packedTree39_packet0 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3269777802556174539250800041328347827561988559885482398469398221154271225872740019144374618198876600562762874527780276675222767384367882039435500561964419505877337793140050983964280380748267782307769149052241299042204379736006933733768722088550528 (-7532045553583809/2000000000000000:ℚ) true)

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree40_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 false packedTree38_packet0 packedTree39_packet0

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK_packet0,packedTree39OK_packet0⟩

private def packedTree41_packet0 : ClippedChartTree 196 39 4 :=
  .split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3264799113951705951052966148839333285215610505908014306027227817578138867694398268954741537700674379728750979953809250035290250419324487389514281245175223416005873604303985683697377754940168384255643727563950583143784731262081541146790641442967681 (-1880144212849487271/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269845159920719162415089354414334300182803190768471268162313920576306722842373082391831644832439879570074219002475817420161668173301831736628904606317468280357358035187129393479637569637641015903099983444444986138291409682659202164858183850295554 (-23538126792782169/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269222273603734995375461764640337791137696215467757096627186746371442709173481768357170279818363161075971852404350727780759911551928632107352432664123420982600771896318878432688761224730242178056088477828995193729025333333652296408598414414352512 (-1882691431474446657/500000000000000000:ℚ) true))

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree42_packet0 : ClippedChartTree 196 39 4 :=
  .split 2 false packedTree40_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK_packet0,packedTree41OK_packet0⟩

private def packedTree43 : ClippedChartTree 196 39 4 :=
  .split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265816012199651342694347420649958777171323403960749899702163654162344929629406484502323307310744169326180444741649870057324833252738729012009163795204389087337304647939589369427168040785035480990738010310354312519411553538503577249032264871149697 (-1880729843578848579/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269868367736577367856500594825677389540172730198904502127445346093791728659881785800875749599817159390516162975084118403948588800533639478750612323955611852876850627756345568937825012864889353575049640701319656817373418553844348087190572792447234 (-75322540958111097/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269507774018574087287866845656026467279742533955938446562936598423732997248150788770009108886874376552264355266742289143134331200016650286175055184980622293623038312297269860253453889792227209493331538112830301727170937068483504774236694115299456 (-235356982411170903/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269714378278268082810461852117159958032516681294698860541248199719591281696294823906082998422419497618850699100601248069266047524295906056191256278082080069816468154249069788945279935611222124477781839776349086405442461475452205651066419087835427 (-1882974874589270409/500000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 196 39 4 :=
  .split 1 false packedTree42_packet0 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet0,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3257900271612950831451248711222762905254651662022217295483768300808276259671923837992257560826539691297874343833273900907106456562574929646532335713674951438041530514131711116571338973805662581022293314799638951009022855644289813853661990824804644 (-11726070690263535591/3125000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 196 39 4 :=
  .split 2 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3256903820206137128560927481203862254075018680361785729770168233507699505104328738463918320461254907958391663224818047891176449992201437143902801731776141001530470309712649224327634818416426500927752050539319203760749113223926534708369630809079939 (-58612420286933931/15625000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 196 39 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 196 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269443229722618471902291769874655279674706795430989685639809763730544623641194909628659782677810726664218152237926887355637705641009521791151450209654405472277377703664432871349778798927034742499487729249158564217543367896973723753628315140227202 (-75312747505168959/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269088652845763850374776903778471450465696090380339468981458280328283782125012615303631543310146327386590936817474322121380179599892357971016532228795455359183294025878056867106118695596992538336865507065818522049049634586781415582803779532935298 (-941307266386784823/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269239360390719821424219830711132799582475354848878621054251369019465880424741703074533894327440706754316976103669748237099324600503567489468205366939877894925831660452054809444692158084629339164260675699097766033960030551385621190925713088815234 (-14708603949074811/3906250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268828782611401616916051970592185767566378044380897959255704445107622685062720631110531325635039324449944947034679920841129032391557202111730101126643183221652257254944538349270550253380635896733435181211844401549903632486258450797772577852784933 (-1882464839664098409/500000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3257890972858448247928575846331034987490084173375549900666112589979038017885159928934681857868956844586673444656654592970357288248923703783449176604490062931318425187654739706970773594135387874887469444500155656618222267436697504556347365443666213 (-117260373024970863/31250000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 196 39 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 196 39 4 :=
  .leaf (decodeClippedLeaf 16 3266260555177487207738878085256063335739766546655814962471142263132213727613279445716344474437310826985813851795017007301070842627496983601366547743435030910897613730220829515066042208039071508691884924037870646435418240355722575992529551993241893 (-1880985836644410069/500000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 196 39 4 :=
  .split 1 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 196 39 4 :=
  .split 0 true packedTree48 packedTree53

private theorem packedTree54OK : packedTree54.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree53OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree54 from rfl]
  exact packedTree54OK

private theorem numeric310Signed323BoxG4S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG4S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Signed323BoxG4S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩

private theorem supportGridValid310SharedP25D8N128 : supportGrid310SharedP25D8N128.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[406028868283836988708903474240755174010666020539581570354228174830367843109358296651837267645236609537919149525330971965103282092234479103436731426016572837681229948620818582130272387554560767679001014422793127329160604455850757573576864771257550275090101960378844481247947484415158591961186175999009139088480709114614698828991543420738065056596112934830928779163042815516299296718652360248252842262670479800302980,
  399110381557871980493323536113279005976125798581892375513998585585031629098993309030427111577294425894564025793032912284957112100486367238970718324854997216532776194148495995265438542094651184661909244077959490270469983109792585561395381572522299974421668970198989701521093350072786046717510204185173017751408794414750334940313445114299099246585665431591585398516524624227469133266279024745513345972664861002509513,
  877983262427680782968575116537410595755303759567976809598450257489237537602591756311271216404534301691589693232410265908578242014949589905004705558506568846859966481275981955232943942934315332826323486913064942059372828699203994196483187702995272247755580515892166248232433714663555191106829654523181993121104125202233626208290789938857290637338839590062929877239002781672570370366351096341446326225386940447674913,
  917196816645591096301887933110246296977490007328519525284129548677557239604421830833364689122782169565798544416714393647730267304011320874089561482859788431394486597583053002344410673369441967384938536433911636749925261908327374393706897684532550102726918620488461164964810832356574495147346106220008140061742508789304680951336622085976181394329544648155191143009853564275677750009346041909514291768623557159722861,
  878601926647917620963231413401974198785056905389811386091326665536575599863947499448774660288509156800042955067993648460418686064951236699830679233682258638425485634097814351589359296406501660964007729637632017616060686557176474312663234871432640444311450191781614112866976671436218707778706411985426242766605954704360585135003183501656616514075332969081832359006608229077038744409540812737780148603505309571749389,
  408018137538051714866119130309092223644938763234079676112551029035097381826475680729599567193863285130964888318183331862431290477733577534889869551662195669739901700874860503816944702924504712663778815516454762238011765635374091892581544277442154594158485586148314611424141518465773685792267396434368022525628400415517984583856124544994867742507764507325748926500116677442141308211207968967631315736174080617045693,
  964744205484424097536683332942071291116242454651326208911347824693190885458220108657351859742547651138956868262440238206577798525704216846316929028589314743692444810550112103203828788048077519418430361736687309272269230161614116189367200247162639013833895188456899640260637033517774157968896028431216558150311464337092392549840872253479623258945224442282467637681509015845129495713176208378181774871447092309513189,
  958663512365697378465503617426717723658582428844748463092336454536902680969146315586875155584392122202439870812649046504109562417305592217761659446157835638182446814605542149525996632812714201307088910234053570807894473630446123724551065044955497027529661688448693861382359329029546428154587586457855334794693849700948272768359210012334452624155296363843213829834165376509206682182870903947631122266843054482082084,
  968717865770127383355089817705897141995796552431590200920315764920895698944312554976091233635698168918317713965154170767137156876858514608955577441112178119427427235131961329698148222858430882055918991955819689030790552481025286789433181042843499207541539016933949429196325052816241701982226399751456750635227559435079802732897342760215287890695734999969282521969198311884257862210048297594790336228303242390783568,
  968893192133193044296260874718662548291152653833733660218877638558691225771972045222874089246555139113681869768628952025478900117822992168574958355877783077929010940715115784135421074039803974292863028328663029607822056576716326467413884743010882053404957893818783352571932774761241436169669789533829687995197240016956917077123323375456516202763618122943716240724544744711655084239520229069451435966465802329523189,
  44110272237296535619186296]

private def model_packet1 : ClippedChartReplay 128 161 30 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(287085237/312500000000:ℚ),(574100843/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996187285537/5000000000000:ℚ),(8199599401/625000000000:ℚ),(574100843/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(287085237/312500000000:ℚ),(574100843/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(286784471/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996184756881/10000000000000:ℚ),(2194706797/312500000000:ℚ),(574100843/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996185820683/10000000000000:ℚ),(4388881693/625000000000:ℚ),(286784471/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4997667366151/5000000000000:ℚ),(1453607811/312500000000:ℚ),(1453161697/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4993227124309/5000000000000:ℚ),(4413769039/312500000000:ℚ),(1453161697/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4998833331751/5000000000000:ℚ),(1453763677/312500000000:ℚ),(33181213/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9993221230433/10000000000000:ℚ),(2935588409/312500000000:ℚ),(66321299/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(399728842637/400000000000:ℚ),(91738423/9765625000:ℚ),(33181213/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9990889734089/10000000000000:ℚ),(1467636941/156250000000:ℚ),(1453161697/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(7/64:ℚ)⟩,⟨(4994542128199/5000000000000:ℚ),(843099983/78125000000:ℚ),(202232693/39062500000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(7/64:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9994538371541/10000000000000:ℚ),(156032979/19531250000:ℚ),(7673069/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9993221084949/10000000000000:ℚ),(146781239/15625000000:ℚ),(7668313/156250000000:ℚ)⟩⟩,⟨⟨(7/64:ℚ),(1/8:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9991464658437/10000000000000:ℚ),(210920713/19531250000:ℚ),(3835523/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(399728842637/400000000000:ℚ),(91738423/9765625000:ℚ),(7673069/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(1998634012781/2000000000000:ℚ),(146781239/15625000000:ℚ),(58689357/156250000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(15614328509/15625000000:ℚ),(2935588409/312500000000:ℚ),(29326493/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(7/64:ℚ),(1/8:ℚ)⟩,⟨(4991473785789/5000000000000:ℚ),(843099983/78125000000:ℚ),(52675001/4882812500:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9995744894339/10000000000000:ℚ),(4388881693/625000000000:ℚ),(507247643/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996184879897/10000000000000:ℚ),(2194676043/312500000000:ℚ),(66321299/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996187285537/5000000000000:ℚ),(4388881693/625000000000:ℚ),(4384818551/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983584513339/5000000000000:ℚ),(37794557391/1250000000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4388881693/625000000000:ℚ),(-405076297/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3775525021/125000000000:ℚ),(-27833278649/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(103321499/5000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(103321499/5000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(103321499/5000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(789170079/1250000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(789170079/1250000000000:ℚ)⟩,⟨(2550189711/2500000000000:ℚ),(2550189711/2500000000000:ℚ)⟩,⟨(2550189711/2500000000000:ℚ),(2550189711/2500000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(2550189711/2500000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2550189711/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(2550189711/2500000000000:ℚ),(23892679/10000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(23892679/10000000000000:ℚ)⟩],![⟨(2550189711/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2550189711/2500000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(23892679/10000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(23892679/10000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(103321499/5000000000000:ℚ)⟩],![⟨(789170079/1250000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(23892679/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(789170079/1250000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(103321499/5000000000000:ℚ)⟩],![⟨(2550189711/2500000000000:ℚ),(2550189711/2500000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(2550189711/2500000000000:ℚ)⟩,⟨(2550189711/2500000000000:ℚ),(2550189711/2500000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(103321499/5000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(103321499/5000000000000:ℚ)⟩],![⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(357442797/2000000000000:ℚ),(357442797/2000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(357442797/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290410644825221183898416377901276772850056846291763699424897181403028818945608623262357293482964808278271498149332316130488231968254351813996064999681525663895015159620046403361392537501131798263661065485487610332084192959375681026260677752701057 (-4875561120000725810479731/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291761881484340553005005509212739559200109772371021979334471967071317520546156346029676219667773675620226487829517979615451371214614628287100564851650312761856670816865465353907142302964828614908663458622839335099114757971139931984800233010647298 (-4877563263067300903310361/1286500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291635293397841349493412822871438689577398598566420206123773243114960302828685793166963490204267105682055003068339690568786291782478352096366188514717444775494228442947347580499516932076191038318063586887945252990244092189547949231116388549939458 (-975475137584197212835653/257300000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3289948129464734022002180969264253184076688770265382098758011821848962687525046746663990280088105260650633112265764466126707293262374352946087073568491545987995730418290003632643421520015055137033476099173675856223632299586868817973144380148691072 (-974975142741775954356747/257300000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3292017740491270792148440793967433559612861624793912437894988774703640167010802039434422162381675561863601748398161917641545475857657272883695827101471234975023272526157402698130143705131357493035603814616885903581839419593293565128486250532331649 (-2438971197527862942997797/643250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292046287928061402463886958462362279151317425521058466161434855348955950576783081299717326420021855685579714490192964364833885527899271204789811292083645037736553682848562081337527103313808355329383329895497459947567539951745551974523451584958728 (-97559693335847273821737/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292105466556153183120238280869673816620245023659484897383987955206751877146315394925790809170740805429597604441743810497807287771622229112813831346101314553569738268406365282093601968782873862737102417019040900127719041263361092101778301945532680 (-4878072492387856533993411/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292118984913538655335233972592564591558262703588624535188379711692850424695789734741250962777229895405794914453094976755342198804440208971212516840926296816273878490806044530252504682791573972847298406627456620682410346769150146539032643565932808 (-4878092426443601123992599/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3291834422188228977641094140494661876258213502579963285015274762029633666420364045533683243411020397933651492614010832887295746027348153453436898876885475006245837590316742995018602238217166583973454669611803988722125092539687042885154671206723712 (-2438835390289640102625591/643250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292139874552503941453572093632819805222370290349244805718431970223949587966416768055147911216443846984568245715198101334052938474011014669255986044300562579533200830162194413270224683056165724097208720551203987642847861095168233666326834351853837 (-121953085913598942559641/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292115338343145724532135862665385902194980057103240294107629526683146183237311671042130080893818113978363454709237559088154876504905832864309993085762340335990940114329994122423385706776691298449427597929123726801403406565810802113038102361428237 (-121952175162452766179487/32162500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291829108614228146163384734595552583967412131335362932328685534379676478803763342281849020103075538398189964822243468865310082358361065902376753900348217189060993124877978411655332056809040361615998626067312159059968181439361649851730048975016067 (-48776628362411428302039/12865000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290962501160335777534926112345050119436754721492075593593676442505985946140420431118227445704999786848634741220593708035611565229139784662404224858881463954417855488764091564835854969460400348532225802900979698852512949354480275457969841852272909 (-4876378792244372644657389/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3292124298487539971899666577015518437922351834391194099703799623575168732293902188942507452293157429123223190352230258522673635029616537233263894680596682386237399615973928598307881824124873092288036146957693327341516092033081130659498318603186306 (-4878100202745957130628349/1286500000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3290972763651298833436800428915858107452326329651999800112133950015090133940303998644717067184103220913983760413704790699271075928201467227425170764501490259428136449657077237569513139574007229418661721822080582768962252537192360502466170935202056 (-2438196981417593607486897/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3289632492750289961993047679628053942254930238478833236208564162559682564472377321020033318015424862504152735297347625489586704150014180013338526415446255364186542214413235772583700320114433319979647149877909789859826463923925287158691354931777800 (-2437204037538552588884727/643250000000000000000000:ℚ) true)))))))
  (.leaf (decodeClippedLeaf 16 3286535799125639299017206156295540350314542122849183874156483894166903758772778571703468763707449878947025015486094438822954203862345414907328894540316678815909585564142199155762536203329697848616791278887136437882335375406646607034969689625088258 (-4869819561606541954022607/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286292833349740827200234740117894313902129479935929757574288157990900221064818897047173403876895891643156211020910878584363759690460789195630276649115398045520556281608195390099559681466805858254699092869898973154193056625930305766204834935066755 (-1217364882053420156841057/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3292035817061647048134635689904609543918031164827895757638821551005250014717178038570656564189158586196397154500710930242452046231571910726466808352181630182833037710059882554819729327178496244443074488273245068248555702648398537134278660025626752 (-121949229784802547110241/32162500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3289202405819369424100358404839832671208530782426162830776435022461154955713904324799286809081614352377717989970644554955051120177191853030607249616595067209201962606546291462739556247945692193215876463086310771351389582719619301019927137581879427 (-304610672741842940092599/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292105935400918183793745417945112641771655060813215597542695263426469981933754506630883824926490005324214578727400442080298657160992876955100438015756146315151697150327921993205117881356774877557956341023318884221955014518194681793246691457913111 (-4878073107142336725255387/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291540821177731046802306061091265432757128972639796360291760590947055417904660027136695002298667043441016852287207795066075113004186470215432394614841334422351186455520877015002990949873686978658805098577413766388134499337422422243895871884030080 (-4877235636396824650832991/1286500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3288780940422735122756870368871403849615577650463015668426105626566252160018628740869182049834266465645627394308462634176972842818655444594367674879493265518924173932914526485468583871979915014149373733268402792107971924632275158408587238992191617 (-97462924832416780830423/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292132737693306222768287661293059601680217915593153675754016083102692789309534283963230995542745264668294815042548275102037380399084587254785198654332221529777402503792991684267385858990009792413844522918337665942421431761366429534564354432585986 (-4878112821264965422871049/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291783370202727451000469334165814933146212757038976875698019672547974005551644561173160451788661066931701557119350271917355144782452713096452979755590210817703003924092306218042717086789143460958931954733545896626739054088894706731677548473909376 (-975519030049030495325457/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291961322837904653771919990470266976057455810263756391288047137712453705382878209079972057988781811819606113168787518929047579188859768742422469309650271682867719847755305725700397490686709177336901466846626839819461707551424556799367588653977882 (-975571755188089818533187/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3280309410414280902076550681615855117967868816876922009541517867739107975159103326287498007103823578474064418084818434990981825621649591000049408900406209423444592878390971827872055944904468178564221649694829510115048423375062910900486136791978266 (-2430296788983935022618093/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274145482244367773469472363860700933505057580869686485377655151628702108411108271932246288714967507900469652568611243153511098933974600487607617417670110156483341338447770399296517431714392056446720464510587478930742019585467470891681958579683459 (-2425730087688880203968787/643250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291697832080080382500010665286891807180941999389242768548623997479637522438731452555926119574101695079958773145252391410932247992714104609865962335950381811939052249701719921513057972613465719156209643727879423320381178071036148618924991147073666 (-487746835071492649488459/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291463592026194172223050968509034362002209590172972196663058692043248807009141404711832626906347525753162572252387742691807105947446117478518609057113546332535647212250350417015074960938536043571676547913402534418712909063544421697074018646548610 (-15241003857217445943021/4020312500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291486513325807188939651156015769349209161124706584109453076769350259705548072821591270406532520208975957430510827341265803768350767680799647164306980076492193611667657927694259743564737126137722441448468163150358290187322217830191965056797294722 (-304822203062832617684421/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291200908723242940269907077102443219274990927219164865338938317211029659712238634670658010946742287368283769908631337886253131651541092365670230508742427768831815759344345423891869097450703831659472755169249078847649806819463245438581239789277468 (-4876732127233308356083149/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3278021031211097174627921550595784587554164009693414587447840472802911274631427911093817950022160875871196174259038054400141750546282113159868487554551931825307443198496628749691305248083034336049400788759429923101447354013546814560819428959322242 (-2428601405050004097675159/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276195037133742808120066096988136115359102339277114103174568852237840535350970230557724199877695282512812507762856352620686718928862435832260005001852777420096212641419997085884845611877315405570425247542246468439102895937514004852849282864009500 (-2427248597930907685400853/643250000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤161) (j : Fin n) :
    Fin 161 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough161 : ∀ j : Fin 33,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h161 : j.val<161
  · let offset : Fin 33 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough161 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3290410644825221183898416377901276772850056846291763699424897181403028818945608623262357293482964808278271498149332316130488231968254351813996064999681525663895015159620046403361392537501131798263661065485487610332084192959375681026260677752701057 (-4875561120000725810479731/1286500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3291761881484340553005005509212739559200109772371021979334471967071317520546156346029676219667773675620226487829517979615451371214614628287100564851650312761856670816865465353907142302964828614908663458622839335099114757971139931984800233010647298 (-4877563263067300903310361/1286500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3291635293397841349493412822871438689577398598566420206123773243114960302828685793166963490204267105682055003068339690568786291782478352096366188514717444775494228442947347580499516932076191038318063586887945252990244092189547949231116388549939458 (-975475137584197212835653/257300000000000000000000:ℚ) true)

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3289948129464734022002180969264253184076688770265382098758011821848962687525046746663990280088105260650633112265764466126707293262374352946087073568491545987995730418290003632643421520015055137033476099173675856223632299586868817973144380148691072 (-974975142741775954356747/257300000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3292017740491270792148440793967433559612861624793912437894988774703640167010802039434422162381675561863601748398161917641545475857657272883695827101471234975023272526157402698130143705131357493035603814616885903581839419593293565128486250532331649 (-2438971197527862942997797/643250000000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3292046287928061402463886958462362279151317425521058466161434855348955950576783081299717326420021855685579714490192964364833885527899271204789811292083645037736553682848562081337527103313808355329383329895497459947567539951745551974523451584958728 (-97559693335847273821737/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292105466556153183120238280869673816620245023659484897383987955206751877146315394925790809170740805429597604441743810497807287771622229112813831346101314553569738268406365282093601968782873862737102417019040900127719041263361092101778301945532680 (-4878072492387856533993411/1286500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3292118984913538655335233972592564591558262703588624535188379711692850424695789734741250962777229895405794914453094976755342198804440208971212516840926296816273878490806044530252504682791573972847298406627456620682410346769150146539032643565932808 (-4878092426443601123992599/1286500000000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3291834422188228977641094140494661876258213502579963285015274762029633666420364045533683243411020397933651492614010832887295746027348153453436898876885475006245837590316742995018602238217166583973454669611803988722125092539687042885154671206723712 (-2438835390289640102625591/643250000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292139874552503941453572093632819805222370290349244805718431970223949587966416768055147911216443846984568245715198101334052938474011014669255986044300562579533200830162194413270224683056165724097208720551203987642847861095168233666326834351853837 (-121953085913598942559641/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292115338343145724532135862665385902194980057103240294107629526683146183237311671042130080893818113978363454709237559088154876504905832864309993085762340335990940114329994122423385706776691298449427597929123726801403406565810802113038102361428237 (-121952175162452766179487/32162500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291829108614228146163384734595552583967412131335362932328685534379676478803763342281849020103075538398189964822243468865310082358361065902376753900348217189060993124877978411655332056809040361615998626067312159059968181439361649851730048975016067 (-48776628362411428302039/12865000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290962501160335777534926112345050119436754721492075593593676442505985946140420431118227445704999786848634741220593708035611565229139784662404224858881463954417855488764091564835854969460400348532225802900979698852512949354480275457969841852272909 (-4876378792244372644657389/1286500000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3292124298487539971899666577015518437922351834391194099703799623575168732293902188942507452293157429123223190352230258522673635029616537233263894680596682386237399615973928598307881824124873092288036146957693327341516092033081130659498318603186306 (-4878100202745957130628349/1286500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 true packedTree7_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 false packedTree6_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 false packedTree5_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3290972763651298833436800428915858107452326329651999800112133950015090133940303998644717067184103220913983760413704790699271075928201467227425170764501490259428136449657077237569513139574007229418661721822080582768962252537192360502466170935202056 (-2438196981417593607486897/643250000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3289632492750289961993047679628053942254930238478833236208564162559682564472377321020033318015424862504152735297347625489586704150014180013338526415446255364186542214413235772583700320114433319979647149877909789859826463923925287158691354931777800 (-2437204037538552588884727/643250000000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 false packedTree4_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 true packedTree3_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 false packedTree2_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 false packedTree1_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3286535799125639299017206156295540350314542122849183874156483894166903758772778571703468763707449878947025015486094438822954203862345414907328894540316678815909585564142199155762536203329697848616791278887136437882335375406646607034969689625088258 (-4869819561606541954022607/1286500000000000000000000:ℚ) true)

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 true packedTree21_packet1 packedTree22_packet1

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree22OK_packet1⟩

private def packedTree24_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3286292833349740827200234740117894313902129479935929757574288157990900221064818897047173403876895891643156211020910878584363759690460789195630276649115398045520556281608195390099559681466805858254699092869898973154193056625930305766204834935066755 (-1217364882053420156841057/321625000000000000000000:ℚ) true)

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 true packedTree23_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 false packedTree0_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3292035817061647048134635689904609543918031164827895757638821551005250014717178038570656564189158586196397154500710930242452046231571910726466808352181630182833037710059882554819729327178496244443074488273245068248555702648398537134278660025626752 (-121949229784802547110241/32162500000000000000000:ℚ) true)

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 false packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3289202405819369424100358404839832671208530782426162830776435022461154955713904324799286809081614352377717989970644554955051120177191853030607249616595067209201962606546291462739556247945692193215876463086310771351389582719619301019927137581879427 (-304610672741842940092599/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292105935400918183793745417945112641771655060813215597542695263426469981933754506630883824926490005324214578727400442080298657160992876955100438015756146315151697150327921993205117881356774877557956341023318884221955014518194681793246691457913111 (-4878073107142336725255387/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291540821177731046802306061091265432757128972639796360291760590947055417904660027136695002298667043441016852287207795066075113004186470215432394614841334422351186455520877015002990949873686978658805098577413766388134499337422422243895871884030080 (-4877235636396824650832991/1286500000000000000000000:ℚ) true))

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 false packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3288780940422735122756870368871403849615577650463015668426105626566252160018628740869182049834266465645627394308462634176972842818655444594367674879493265518924173932914526485468583871979915014149373733268402792107971924632275158408587238992191617 (-97462924832416780830423/25730000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292132737693306222768287661293059601680217915593153675754016083102692789309534283963230995542745264668294815042548275102037380399084587254785198654332221529777402503792991684267385858990009792413844522918337665942421431761366429534564354432585986 (-4878112821264965422871049/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291783370202727451000469334165814933146212757038976875698019672547974005551644561173160451788661066931701557119350271917355144782452713096452979755590210817703003924092306218042717086789143460958931954733545896626739054088894706731677548473909376 (-975519030049030495325457/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291961322837904653771919990470266976057455810263756391288047137712453705382878209079972057988781811819606113168787518929047579188859768742422469309650271682867719847755305725700397490686709177336901466846626839819461707551424556799367588653977882 (-975571755188089818533187/257300000000000000000000:ℚ) true))

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree32_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 false packedTree30_packet1 packedTree31_packet1

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet1,packedTree31OK_packet1⟩

private def packedTree33_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3280309410414280902076550681615855117967868816876922009541517867739107975159103326287498007103823578474064418084818434990981825621649591000049408900406209423444592878390971827872055944904468178564221649694829510115048423375062910900486136791978266 (-2430296788983935022618093/643250000000000000000000:ℚ) true)

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 true packedTree32_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3274145482244367773469472363860700933505057580869686485377655151628702108411108271932246288714967507900469652568611243153511098933974600487607617417670110156483341338447770399296517431714392056446720464510587478930742019585467470891681958579683459 (-2425730087688880203968787/643250000000000000000000:ℚ) true)

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 true packedTree34_packet1 packedTree35_packet1

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree35OK_packet1⟩

private def packedTree37_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291697832080080382500010665286891807180941999389242768548623997479637522438731452555926119574101695079958773145252391410932247992714104609865962335950381811939052249701719921513057972613465719156209643727879423320381178071036148618924991147073666 (-487746835071492649488459/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291463592026194172223050968509034362002209590172972196663058692043248807009141404711832626906347525753162572252387742691807105947446117478518609057113546332535647212250350417015074960938536043571676547913402534418712909063544421697074018646548610 (-15241003857217445943021/4020312500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291486513325807188939651156015769349209161124706584109453076769350259705548072821591270406532520208975957430510827341265803768350767680799647164306980076492193611667657927694259743564737126137722441448468163150358290187322217830191965056797294722 (-304822203062832617684421/80406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291200908723242940269907077102443219274990927219164865338938317211029659712238634670658010946742287368283769908631337886253131651541092365670230508742427768831815759344345423891869097450703831659472755169249078847649806819463245438581239789277468 (-4876732127233308356083149/1286500000000000000000000:ℚ) true)))

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3278021031211097174627921550595784587554164009693414587447840472802911274631427911093817950022160875871196174259038054400141750546282113159868487554551931825307443198496628749691305248083034336049400788759429923101447354013546814560819428959322242 (-2428601405050004097675159/643250000000000000000000:ℚ) true)

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39_packet1 : ClippedChartTree 161 30 4 :=
  .split 2 true packedTree37_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 161 30 4 :=
  .leaf (decodeClippedLeaf 16 3276195037133742808120066096988136115359102339277114103174568852237840535350970230557724199877695282512812507762856352620686718928862435832260005001852777420096212641419997085884845611877315405570425247542246468439102895937514004852849282864009500 (-2427248597930907685400853/643250000000000000000000:ℚ) true)

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41_packet1 : ClippedChartTree 161 30 4 :=
  .split 1 true packedTree39_packet1 packedTree40_packet1

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet1,packedTree40OK_packet1⟩

private def packedTree42_packet1 : ClippedChartTree 161 30 4 :=
  .split 0 true packedTree36_packet1 packedTree41_packet1

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet1,packedTree41OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree42_packet1 from rfl]
  exact packedTree42OK_packet1

private theorem numeric310Signed323BoxG4S1Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG4S1Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG4S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-3/25:ℚ),(7/10:ℚ),(-3/25:ℚ),(0:ℚ),(-3/25:ℚ),(-3/25:ℚ),(-3/25:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-18/25:ℚ) 0 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-18/25:ℚ) 0 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 2+(-18/25 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S0Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG4S1Grouped4Support16⟩

#print axioms solution
