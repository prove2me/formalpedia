-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off21MaxS13_Box323Off21MaxS14_Box323Off21MaxS15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:50:04.578825+00:00
-- url     : https://prove2.me/submissions/e36fbc31-730b-4044-8ed4-1f04a1af0de2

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

private def gridExponents310SharedP51D16N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114042283633, 10114042283636), (10228489423879, 10228489423882), (10343339727117, 10343339727120),
  (10458591519709, 10458591519712), (10574243147615, 10574243147618), (10690292976015, 10690292976018), (10806739388944, 10806739388947),
  (10923580788939, 10923580788942), (11040815596690, 11040815596693), (11158442250702, 11158442250705), (11276459206968, 11276459206971),
  (11394864938647, 11394864938650), (11513657935753, 11513657935756), (11632836704849, 11632836704852), (11752399768753, 11752399768756),
  (11872345666245, 11872345666248), (11992672951786, 11992672951789), (12113380195244, 12113380195247), (12234465981622, 12234465981625),
  (12355928910800, 12355928910803), (12477767597277, 12477767597280), (12599980669918, 12599980669921), (12722566771715, 12722566771718),
  (12845524559547, 12845524559550), (12968852703946, 12968852703949), (13092549888872, 13092549888875), (13216614811487, 13216614811490),
  (13341046181945, 13341046181948), (13465842723172, 13465842723175), (13591003170664, 13591003170667), (13716526272284, 13716526272287),
  (13842410788060, 13842410788063), (13968655489996, 13968655489999), (14095259161883, 14095259161886), (14222220599106, 14222220599109),
  (14349538608475, 14349538608478), (14477212008035, 14477212008038), (14605239626902, 14605239626905), (14733620305090, 14733620305093),
  (14862352893343, 14862352893346), (14991436252975, 14991436252978), (15120869255708, 15120869255711), (15250650783520, 15250650783523),
  (15380779728490, 15380779728493), (15511254992647, 15511254992650), (15642075487826, 15642075487829), (15773240135523, 15773240135526),
  (15904747866757, 15904747866760), (16036597621927, 16036597621930), (16168788350684, 16168788350687), (16301319011792, 16301319011795),
  (16434188573003, 16434188573006), (16567396010927, 16567396010930), (16700940310911, 16700940310914), (16834820466911, 16834820466914),
  (16969035481378, 16969035481381), (17103584365139, 17103584365142), (17238466137277, 17238466137280), (17373679825025, 17373679825028),
  (17509224463652, 17509224463655), (17645099096351, 17645099096354), (17781302774138, 17781302774141), (17917834555744, 17917834555747),
  (18054693507512, 18054693507515), (18191878703296, 18191878703299), (18329389224364, 18329389224367), (18467224159298, 18467224159301),
  (18605382603902, 18605382603905), (18743863661103, 18743863661106), (18882666440863, 18882666440866), (19021790060090, 19021790060093),
  (19161233642542, 19161233642545), (19300996318748, 19300996318751), (19441077225917, 19441077225920), (19581475507856, 19581475507859),
  (19722190314887, 19722190314890), (19863220803766, 19863220803769), (20004566137600, 20004566137603), (20146225485773, 20146225485776),
  (20288198023867, 20288198023870), (20430482933585, 20430482933588), (20573079402679, 20573079402682), (20715986624873, 20715986624876),
  (20859203799794, 20859203799797), (21002730132902, 21002730132905), (21146564835414, 21146564835417), (21290707124245, 21290707124248),
  (21435156221932, 21435156221935), (21579911356573, 21579911356576), (21724971761759, 21724971761762), (21870336676511, 21870336676514),
  (22016005345219, 22016005345222), (22161977017574, 22161977017577), (22308250948514, 22308250948517), (22454826398157, 22454826398160),
  (22601702631748, 22601702631751), (22748878919597, 22748878919600), (22896354537023, 22896354537026), (23044128764297, 23044128764300),
  (23192200886587, 23192200886590), (23340570193903, 23340570193906), (23489235981043, 23489235981046), (23638197547541, 23638197547544),
  (23787454197615, 23787454197618), (23937005240111, 23937005240114), (24086849988461, 24086849988464), (24236987760624, 24236987760627),
  (24387417879045, 24387417879048), (24538139670600, 24538139670603), (24689152466552, 24689152466555), (24840455602504, 24840455602507),
  (24992048418352, 24992048418355), (25143930258240, 25143930258243), (25296100470513, 25296100470516), (25448558407677, 25448558407680),
  (25601303426351, 25601303426354), (25754334887226, 25754334887229), (25907652155025, 25907652155028), (26061254598457, 26061254598460),
  (26215141590178, 26215141590181), (26369312506752, 26369312506755), (26523766728608, 26523766728611), (26678503640003, 26678503640006),
  (26833522628982, 26833522628985), (26988823087341, 26988823087344), (27144404410585, 27144404410588), (27300265997900, 27300265997903),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51D16N128[i.val]!⟩

private theorem supportGridValid310SharedP51D16N128 : supportGrid310SharedP51D16N128.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[947873537942713725319625683675112111560995545752766082328469433141538306778122249466133870759478555231404485651141878160722704148712452345069184281093484893751752542417705679186258236803390958218452754650674219986582573113697142171948764205365301300589211345087251990377344653483586495425266296401882007055901749873272130218310324514400193102457876526631866483845780000017753246367613194519814698764444901245117885,
  889800763979281575791948778290552354628257457691239729053368719028744141550234952984267344732735227860529461101351163920466736760091895681831534522580042377473042579938672164933146815174198564143527668529658193746125736721313601160365603822359713885989056223181677328352327169515712345315521981922561174918275894920959452982089609933685685638914953980287915402183270895128201720933979227309941624272826271941485654,
  954619628883597113320270573417040713385618839698390045286351646941205549279240484175158600099259202514588974612142825825571991440348450950420216729032759853857572480869963466668365851908755212951425745188670361474723409144024699950965023664662937941479948334848349656590982356166928129949130381044410879079981362804979882988898740009367790317041517446591266644704727346728084091694433008717721192720274567534899254,
  954370679576143629685719793243452894924270132885955545622931349981816402872373546123322851729285318381571254478608429715458400475886441472704256560976614932234815737747074795583081024589401343310712970251279028107670748612967110533269943497209545774535425446931429812302064707240168426885419574188604077427934933670466987519292676322085889544596095772646291474211244660874972001342057838622445072891243754262404990,
  407872014363724640616566866311675374603848075329239372345106374044877225317366814179913165187962136388587285650589566495963852336040201021376910786283895188994280706482073013867348589490755606173102267505172290373151830569303435370644538470414552770285451198179997454589823821271075693092550021402054524231145796332589420103186878133998030440869072104749306885603406978821091252611886205611342610678615641365571034,
  898889355316692284853483872966013555541836164806479387307151249316966596841209463325220079715354400484987522313149188683891406857396347508722494666295971002947390698920620564241036433389634519701384670953145980102680543295939040257946473504155580958592439853870628206025998843418467022059204652712470930338045941165792893133846026385278445930584688407770333917800166658361661621407894633367819820836659062458109119,
  944310544952723061953438628185377874819997568381619278198080794664801530660432775379817488419695139703874503521283331952623356631422243692397813630828540269524322826088119819224869180213173254203969045507328255856456459501382956979824527376708968090083453539762705658512399773005169685373584029924840053767990987721936201389990842284826350116020145841103922348564012178234681334559072380649884703296148451948974239,
  920962516583125323907754152528575485866806052678677334843278243248011951042601479246422646922263793750104353680223971665865556041237995109565163527906247655857469307633948047219302857195035572483244611604097537002630188220385412755497121212090708186073373860025324039070181950653482425475566928791660040605305378510551017102934777233505354522262524845479493534403909907584762028335465086761357247067487559386617694,
  3395484083732264704682827407929210251810197776837364]

private def model_packet0 : ClippedChartReplay 128 130 16 4 where
  core := ⟨⟨(1822282051/1577900000:ℚ),(18421894251/7889500000:ℚ),(877/1250:ℚ),(486888536529/2000000000000:ℚ),(845127746339/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N128 (by decide) (51/35:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232136547/312500000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999343775727/2000000000000:ℚ),(187269723/31250000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2104833777/625000000000:ℚ),(231923549/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(149800619/25000000000:ℚ),(748392033/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232136547/312500000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999343927321/2000000000000:ℚ),(149800619/25000000000:ℚ),(231923549/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(7022749557/625000000000:ℚ),(464226083/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996720761769/5000000000000:ℚ),(149800619/25000000000:ℚ),(748392033/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970374309521/10000000000000:ℚ),(16917679017/625000000000:ℚ),(4205807263/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(33804517391/1250000000000:ℚ),(-12694521287/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970435990807/10000000000000:ℚ),(33804517391/1250000000000:ℚ),(208748331/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9511256397/625000000000:ℚ),(208748331/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9941052847219/10000000000000:ℚ),(33804517391/1250000000000:ℚ),(32771592/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9511256397/625000000000:ℚ),(9433269207/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(738521783/5000000000000:ℚ),(738521783/5000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩],![⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(13398154419/10000000000000:ℚ),(13398154419/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩,⟨(121533681173/10000000000000:ℚ),(121533681173/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 130 16 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3407776763176026415578154558398982030603394754909924968967233337721935818723411009409870312409952580941809609085686920215809614527155839948890575447585149644384808797009900068623975057835467560223095232070130574509563395946768116176371579014762625 (-30966015363479252808580263/7889500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3411428673189939591328346690829539261392281145398609828241644521674897253544309250184283104364386370943585440174892405686438236966306542054783657814868364008444642805716288883259141905549280630502426048643375448311727088991143679742808830242959618 (-15499599675216224354753677/3944750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3411453652197131552251644018810295056246371054628594799050614420039682394896936991021537272515449638041277336390582664010039711037619937355830895763265888951938787002696460332865697125024602758725361327015597959581391700191291613808994428967129219 (-6199885304893645882014711/1577900000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411199356006084071323180467765554014953663287476813374273756491077994846737635256469147178292362699198220531028801696413078841490948555485667113103493823892151662452399180605769241160683968110403828805810136655413187793753805843654373043473723653 (-15498558272581790935661667/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411399969471561136615699727710957689456734214868678271456970078937440159579037425470705125827997498576543719164338817031911813368295847767440321936570828996199580834528523439724677232831820766843206529608981360407839306258899481088924224856502533 (-7749734912154206040630783/1972375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411212379471773307842526879909628684534071197806372775351833696739379359721251153959540567980202850103684952832870395854592297882343386246790009281841780387870974459644275146610741226010983803914657116881791644726662835784956526617228571379478789 (-30997234435174087078675953/7889500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3403834403830311468845180982624552054782637520879386096626447063975260036221358868505682108610968623787731810953251755137728069546486473355473960573316273497225411782973176675455056571089443096714814028436897218968607594693854092756783770636628232 (-30930191705459045438237067/7889500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3411117203984516495197400293467181377914943503156059785907651180108094763341061818238095823059526802398546657968328618526958399506730687836046342798151703170904240322199254170073415175318173692335203470409673146248719428279900646612707250006610048 (-3099636960389433250167261/788950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411416170662878268952140014517900164200793211744450313010831147346732765212054906461346668699644254686612087402952786706165286561238017148250215236314372322134365217377644821793622397041774750640582103809492552682991727555518178139684219113419019 (-3099908620293940546123377/788950000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411488450897453367689762430713700007869564209856116438104326644594398644341123033234775494953713444046120307058180647382577993090951225544954627481275377946609027052272894537920132762742150241416681659133502320548758348473760168047610227966849281 (-6199948531245198874200843/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411385539471577210700329089604517080796638042267528603635501010953331039349672435223314735723348018418151584665505921672176914870843831563777796456487411382156955095309080091171147269047919044797646222656291349706819075902406351736310445669879936 (-30998807951776540553359173/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411467326836105636418158451790220136184941314351015663077492017636111853908416507493737017858610573705708256376134781626912490243240204827427387893157481405086029367906597023240856868098226436373349581057335102991456554925138747873856957549097227 (-15499775685839571357204933/3944750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3395118996403360787355739514983256199544651318722896562617760398390240960981826585346963015345154746986356090597934546023301653520615988577422109879814290044423072466940081392796214466712546378784127740643676725322571885374910115880814661549142283 (-6170199143122429343897493/1577900000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409874192325274764075245050051436614478128871574946936880251140787313565666235759429152031947599963719563394970684678273577069482530097354124531041788990776446688178066259319139232777270707607525604916901391034069248500250881726756054228030988418 (-30985074264083294505417969/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409509274816662604084894444370880120874105275879619209420897597563987325510900244656196104363121084737239464264156813089035633811173161306763472485479109692852573557236453984821186966011124340367279692079117971961875131382369169766413551085056130 (-6196351671373582261751421/1577900000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409708091043874502999158819678885093672308054755758008099908534784084174176500449704831469056194810334825344333328694421628028511539550639248758759892352383495228289747980935882878902786347476675294837621006825613647740766545908164392306278436994 (-6196713068527308965685117/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411063286836562871500163882784645192381858128781612869508290231739679613204258218469499099253415677919170188619835550481124888507804034297284680906367762319349669933779638216049813840010239330999181870031124877825455438557056229152236623044567170 (-6199175932627891138806027/1577900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3391094354801421569666458637383172414009392372957191315795431896628276294328350177375804137608891782778897706547159378248214973699941000962861746784234556548344409409799972839246556529017623352006712565478451436963365167171306255248808645841105166 (-15407212046735581191370839/3944750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3411415545536525236678756025656615646826414050930529523419925097949809746582287824531401354059232368950775436822413116167605381646316326844898837644342678994640614190422542866360445683028653030288107978169680070767658423558525438974794287609524495 (-30999080299854282728754249/7889500000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (509/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤130) (j : Fin n) :
    Fin 130 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough130 : ∀ j : Fin 2,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP51D16N128 (51/35:ℚ) := by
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
  by_cases h130 : j.val<130
  · let offset : Fin 2 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough130 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3407776763176026415578154558398982030603394754909924968967233337721935818723411009409870312409952580941809609085686920215809614527155839948890575447585149644384808797009900068623975057835467560223095232070130574509563395946768116176371579014762625 (-30966015363479252808580263/7889500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3411428673189939591328346690829539261392281145398609828241644521674897253544309250184283104364386370943585440174892405686438236966306542054783657814868364008444642805716288883259141905549280630502426048643375448311727088991143679742808830242959618 (-15499599675216224354753677/3944750000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 130 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3411453652197131552251644018810295056246371054628594799050614420039682394896936991021537272515449638041277336390582664010039711037619937355830895763265888951938787002696460332865697125024602758725361327015597959581391700191291613808994428967129219 (-6199885304893645882014711/1577900000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3411199356006084071323180467765554014953663287476813374273756491077994846737635256469147178292362699198220531028801696413078841490948555485667113103493823892151662452399180605769241160683968110403828805810136655413187793753805843654373043473723653 (-15498558272581790935661667/3944750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411399969471561136615699727710957689456734214868678271456970078937440159579037425470705125827997498576543719164338817031911813368295847767440321936570828996199580834528523439724677232831820766843206529608981360407839306258899481088924224856502533 (-7749734912154206040630783/1972375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411212379471773307842526879909628684534071197806372775351833696739379359721251153959540567980202850103684952832870395854592297882343386246790009281841780387870974459644275146610741226010983803914657116881791644726662835784956526617228571379478789 (-30997234435174087078675953/7889500000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3403834403830311468845180982624552054782637520879386096626447063975260036221358868505682108610968623787731810953251755137728069546486473355473960573316273497225411782973176675455056571089443096714814028436897218968607594693854092756783770636628232 (-30930191705459045438237067/7889500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 130 16 4 :=
  .split 2 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 130 16 4 :=
  .split 1 false packedTree1_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 130 16 4 :=
  .split 0 false packedTree0_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3411117203984516495197400293467181377914943503156059785907651180108094763341061818238095823059526802398546657968328618526958399506730687836046342798151703170904240322199254170073415175318173692335203470409673146248719428279900646612707250006610048 (-3099636960389433250167261/788950000000000000000000:ℚ) true)

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 130 16 4 :=
  .split 0 false packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3411416170662878268952140014517900164200793211744450313010831147346732765212054906461346668699644254686612087402952786706165286561238017148250215236314372322134365217377644821793622397041774750640582103809492552682991727555518178139684219113419019 (-3099908620293940546123377/788950000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 130 16 4 :=
  .split 2 false packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 130 16 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3411488450897453367689762430713700007869564209856116438104326644594398644341123033234775494953713444046120307058180647382577993090951225544954627481275377946609027052272894537920132762742150241416681659133502320548758348473760168047610227966849281 (-6199948531245198874200843/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411385539471577210700329089604517080796638042267528603635501010953331039349672435223314735723348018418151584665505921672176914870843831563777796456487411382156955095309080091171147269047919044797646222656291349706819075902406351736310445669879936 (-30998807951776540553359173/7889500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3411467326836105636418158451790220136184941314351015663077492017636111853908416507493737017858610573705708256376134781626912490243240204827427387893157481405086029367906597023240856868098226436373349581057335102991456554925138747873856957549097227 (-15499775685839571357204933/3944750000000000000000000:ℚ) true))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 130 16 4 :=
  .split 1 false packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3395118996403360787355739514983256199544651318722896562617760398390240960981826585346963015345154746986356090597934546023301653520615988577422109879814290044423072466940081392796214466712546378784127740643676725322571885374910115880814661549142283 (-6170199143122429343897493/1577900000000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 130 16 4 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 130 16 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409874192325274764075245050051436614478128871574946936880251140787313565666235759429152031947599963719563394970684678273577069482530097354124531041788990776446688178066259319139232777270707607525604916901391034069248500250881726756054228030988418 (-30985074264083294505417969/7889500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3409509274816662604084894444370880120874105275879619209420897597563987325510900244656196104363121084737239464264156813089035633811173161306763472485479109692852573557236453984821186966011124340367279692079117971961875131382369169766413551085056130 (-6196351671373582261751421/1577900000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3409708091043874502999158819678885093672308054755758008099908534784084174176500449704831469056194810334825344333328694421628028511539550639248758759892352383495228289747980935882878902786347476675294837621006825613647740766545908164392306278436994 (-6196713068527308965685117/1577900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3411063286836562871500163882784645192381858128781612869508290231739679613204258218469499099253415677919170188619835550481124888507804034297284680906367762319349669933779638216049813840010239330999181870031124877825455438557056229152236623044567170 (-6199175932627891138806027/1577900000000000000000000:ℚ) true)))

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3391094354801421569666458637383172414009392372957191315795431896628276294328350177375804137608891782778897706547159378248214973699941000962861746784234556548344409409799972839246556529017623352006712565478451436963365167171306255248808645841105166 (-15407212046735581191370839/3944750000000000000000000:ℚ) true)

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 130 16 4 :=
  .split 2 true packedTree15_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 130 16 4 :=
  .split 0 true packedTree14_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 130 16 4 :=
  .leaf (decodeClippedLeaf 16 3411415545536525236678756025656615646826414050930529523419925097949809746582287824531401354059232368950775436822413116167605381646316326844898837644342678994640614190422542866360445683028653030288107978169680070767658423558525438974794287609524495 (-30999080299854282728754249/7889500000000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 130 16 4 :=
  .split 1 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree20_packet0 from rfl]
  exact packedTree20OK_packet0

private theorem numeric310Signed323BoxG15S13Grouped4Support16 (p : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(509/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (509/160:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG15S13Grouped4Support16 (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18421894251/7889500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((1822282051/1577900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(2486888536529/2000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)=(2486888536529/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(14124698175323/10000000000000 : ℝ) := by
    change (1:ℝ)+(((486888536529/2000000000000:ℚ):ℚ):ℝ)+(((845127746339/5000000000000:ℚ):ℚ):ℝ)=(14124698175323/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (509/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2486888536529/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(509/160:ℚ)) ⟨2486888536529, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124698175323/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(509/160:ℚ)) ⟨14124698175323, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S13Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP511D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228282885425, 10228282885428), (10458172378630, 10458172378633), (10689655186512, 10689655186515),
  (10922718323415, 10922718323418), (11157349099593, 11157349099596), (11393535110258, 11393535110261), (11631264225187, 11631264225190),
  (11870524578852, 11870524578855), (12111304561035, 12111304561038), (12353592807901, 12353592807904), (12597378193500, 12597378193503),
  (12842649821672, 12842649821675), (13089397018330, 13089397018333), (13337609324101, 13337609324104), (13587276487298, 13587276487301),
  (13838388457215, 13838388457218), (14090935377716, 14090935377719), (14344907581103, 14344907581106), (14600295582256, 14600295582259),
  (14857090073017, 14857090073020), (15115281916818, 15115281916821), (15374862143529, 15374862143532), (15635821944522, 15635821944525),
  (15898152667935, 15898152667938), (16161845814125, 16161845814128), (16426893031310, 16426893031313), (16693286111373, 16693286111376),
  (16961016985839, 16961016985842), (17230077722001, 17230077722004), (17500460519198, 17500460519201), (17772157705231, 17772157705234),
  (18045161732913, 18045161732916), (18319465176753, 18319465176756), (18595060729749, 18595060729752), (18871941200310, 18871941200313),
  (19150099509281, 19150099509284), (19429528687076, 19429528687079), (19710221870911, 19710221870914), (19992172302135, 19992172302138),
  (20275373323651, 20275373323654), (20559818377427, 20559818377430), (20845501002089, 20845501002092), (21132414830596, 21132414830599),
  (21420553587994, 21420553587997), (21709911089241, 21709911089244), (22000481237102, 22000481237105), (22292258020116, 22292258020119),
  (22585235510625, 22585235510628), (22879407862867, 22879407862870), (23174769311128, 23174769311131), (23471314167950, 23471314167953),
  (23769036822399, 23769036822402), (24067931738384, 24067931738387), (24367993453022, 24367993453025), (24669216575058, 24669216575061),
  (24971595783336, 24971595783339), (25275125825300, 25275125825303), (25579801515558, 25579801515561), (25885617734474, 25885617734477),
  (26192569426804, 26192569426807), (26500651600378, 26500651600381), (26809859324809, 26809859324812), (27120187730242, 27120187730245),
  (27431632006146, 27431632006149)
]

private def supportGrid310SharedP511D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP511D160N64[i.val]!⟩

private theorem supportGridValid310SharedP511D160N64 : supportGrid310SharedP511D160N64.Valid (511/351:ℚ) (511/351:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[944019113746216976133368937621390525018115880011129986515261823382217277172065198889745065776675364612896400867511456171966935453995805824907301184090951173244813611790355623567527722986226484050161756249664453986918925089454160854803087209120535932026864675022149307582467198545930917339302272093514433345066229577540033209596931456984365874643313739843386474596714439312434078166779953610680750164695220100381243,
  888762603908369976128432768021378629153365884985351688636208043154293471672139464296677440414135199010684086568291832533936709583339840247456942267282571717909764232474877726077909670462304222926512737934199158972680515920454357415841256017904257255477193118766558360658153768872648473847195443106279097287165526322335490286434857595071909033329088876042117826423568710982547537533956837790613011534395967157734763,
  893911724924635013360263506884293973909155357549096158519168126054326421249776773924898782230877331599377952919207751596019256168247849049540406585457295090413506407049221572967769745166799321044577609153932909208136405801115726446603325155979990699714369550727971780385166488980047088874252777416184478213731571827017346194821582024190594457058158854387386571440218498941176944257416827891511691947141315458548294,
  950295788546499169618336038019488278129597849993261939890918401869549771655826982855329653643471630592814872973281036500497758281956246074990345962159809222099661534816706853777131629182460675498498259533612959771389642597357320331304892794758161100293423783215261613655308555343019599789292199418670151196488111779290779520953966830343213907623368577187278518490784560919544759156763818276743016641152831340169377,
  414140147359798385873438628490625704383487928815355646139649633488480667038755910795619746229883499798415356983837757750696562092885331042285801282162424844645019152564702809251483707157428767928181235448059929212263866625480088750618889098069985152150569005745866743930209587600403828363762407783860848523819932316095744660481565941471698804335512193125406903741783552541295202468460755886158349882134858332736025,
  406509236486198886551329533893292141360629908440871381076545923949784184457133263537826341425715356588595851699847654261746779094978157964696334053319718289326955699227479387859615017603966400219692555090802944616915091143497419782873495305002382530345291088642725418178326664217183848702049823115227859407426631200047188677263136111934701116752868332354961451689626279348584532804237565102985844644648440909878952,
  399567188431782252767316322723353532115969732873073109901198975177279841206776496886915342381132552404480187102670335252310367716178973385352341424165533627045559287475202734412172054249961460358156008911503783399831468649214633825580269702118747135059807756796604832431097707447395676679442011053166689223931309840215209297620444930912918609771298339876094930850501816266293052319032263279717804089539705875282199,
  941285063226863406067312145401076054150655116142621425828702105332250222491333266656476138051942403912770878358827555166297865132662625020656927206071053869610915393799938957775541642297466150951176692817811970154575578662223664690664073539183856030323752377716761494527954203435079951476860015591780239371350065047816567689543340476131366827428156121107235410722510406064434857571670699263606097912217450262655633,
  943583191498856473695403376224821064840208582618404710551910290694373784780363317910191269472682533957992315558681511365451642066026820231341213075412796323620396206727673770768943160483853665963294824368798878717293481924380520907000641329540505315155474957152593191937999152710390473997833644089196650462783067343854607208855347153924132831753709957439246534314787417051711746055405619865575339044907123503036211,
  898461473181312467142707854844298971936883343246396743671613370534410266627768541345965916538405520909801032346224564197124606003892887946014808378068902847785206111683657350342762822181854515910324306598623132187494196754437963117549552310413121409940994420732776219628233622987832614794373359675642641652012138815193654386166867912281308388239352555410723434555393770126774632378902755987882237201589310696848827,
  9866332699801159176018027145967641014947827938730235973190499838465524504204390371320684486997817421874385106493612719957951850380668227749971320545238512131075777507812246564324649]

private def model_packet1 : ClippedChartReplay 64 167 18 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP511D160N64 (by decide) (511/351:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996763619897/10000000000000:ℚ),(3691782939/625000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(91080567/125000000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996100796591/10000000000000:ℚ),(1202649051/312500000000:ℚ),(1202332809/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996764354853/10000000000000:ℚ),(3691415461/625000000000:ℚ),(454989997/625000000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2497097781521/2500000000000:ℚ),(188626961/15625000000:ℚ),(1202332809/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1248869833963/1250000000000:ℚ),(248876641/31250000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3462248207/312500000000:ℚ),(18214299/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996765453211/5000000000000:ℚ),(3691415461/625000000000:ℚ),(922109607/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1057276159/2000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(1057276159/2000000000000:ℚ),(1057276159/2000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(725834421/5000000000000:ℚ),(725834421/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 167 18 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3417834707587015351625008013825516304507945880081961992554614002925618117267744079626155892327096151778660305053087869342348571432434240853288610599687439176449431812679090634035055579979122779939549539802530115663129654007664534631800121810075777 (-1037280889290872121165811/263500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421551865164031987053370811124294622005764693110511687870149650135550069295047125355519882663895743807507074641505836031484103320703768473357643006659968089050537558875953695916263234890494498471388538596051361261253081124143528549363542030815490 (-1038408998997093242985123/263500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3422052330903537504996436106738870085437218248766883708551567715525141520011705621478249653087907313577893903949520174298147530454524171934628218414470286221407088093991716968167145283139112276040420898230711522344384489160295225633392695732514947 (-207712177757175481980621/52700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421960124766457547473883664854477562585591749824665109255112101181744827656114596161749893412742498443922682774056923680376142037544877230659166356748736468234811423032110486826959768967852494820752821106336739890932783719103764501631040816005250 (-519266447446373147471319/131750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421859974315307673720461215482978555559421285548380536544423184193818730512856840933192828349872462590675302914567697575047267271801014133452589216118171528454779034862601099458026881465030639663801290326217803651371633516938693854672927514656897 (-1038502530732206022415929/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422087754730212309825701725403470566346615763088780696869113387902871978506740746728670985943157597684954895723586039938264830634648552356040583976534266544875993376466924137730613955121988068983659486926935502510365356890009031507527732742312201 (-207714326154404526556863/52700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422028576102120108791646182176945007325893506492545971645355546476392120576379662904106909495446790420991972948484138532527538254293981182490696044968789549167674157247671594556637419144170815849893003243317058776278698310366884816304409164910853 (-1038553676981335925180179/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3414914534016316093895914928311994377641842687416570837233569071682461581614420953857759354544509660458439490505921864390069414495913388880834021407390680081767745214727431502689860734547483500785399100016760194057600322104008233754848580652388480 (-1036394654833571851780461/263500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3422002763593124138916400152139887572873788266092397405390554837412741948800505180423497767314826210717728844168392986151126056102572836029286946481225274450673774360131396522588541691205300954993557182664312493958738984404558365406732350373171328 (-1038545848065597319550151/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422096610686880702045680757718835475687367425995524273265850524114778878235710583032200365041221754120649878714639211721324986995258004969489148060798374657022894464852544055832261570007708954389149092742393254597862979009635041584264114873307406 (-259643582523116156306253/65875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3420847504045696195093756696925568884823593208872126856523966792525197433923186911342949998729117814176075373823186039910629624168837388245541496156547274406783686779396418889808385655919277781536060122181884523017175129837341798626164519883976833 (-519097619590481470585799/131750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421570905470870128202383033807606858058125093325964199179699071470888176734675980856847986572944684725738563398182700891176658161265662787376754535764515924560841553340796972387526402354797749077770217207998348807616760377225436062407648688525443 (-32450462237483639275053/8234375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422006488304311141236737395215735413758359460136166193545334002359927246014703373374752647239718847137490837544913032849026545655131573430033156046766587329284258858458492770666635241621506562743999905228211296704436888741925234612675045309026565 (-259636746851244233669919/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414110855948634077883375412111201254571068159761441346787355321488276314162080507053830415401594289746291557996986832240831501888041897411127989002505358568597166215284037676016981299634478865033190790793594319330726257879122020128222722216694027 (-20723014559238748156461/5270000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421741877528437630240037730376740862318562622341666859367888296894609561376676485470921480491148274643865431276524267944461515072218258186435942954828717675463705422144680067439695321866268953445093194678111843620630478188128986853466222529564800 (-41538666715679832754881/10540000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3422076163845748798409298767204152773193288703620837447300833248616799357164753225757085596990543497168354608047205643058881452225971739319216295610257798458831371266710086821104909292187960063567170913135099088275805083966460982662632743650464014 (-1038568149781244244520089/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3406396015343655073787490044061108970520574838026721327694907196808350301817872679467598589027052307419245086422025371257848787440829349285505124627816040402579475006454376344194066810694594574340021203538730035180470913832283179456704449891537166 (-1033809368286097653380571/263500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420658299136163470335493247800794361368329281283797455836128919979649653977948865202692566576855962630939030868235894827664926091766825098967251134154882365543433190328813149545354913663763146640150026303300650485950986204267368200747284490473602 (-1038137819788484999550969/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420320496483116532529125292131807049300668272576947099439625381013900251086140186609985599504906970634455958082711639747934427742514646194372926738549203114464092585685510292045886117285901609108509970067075923391388595111891304178715615470698626 (-32438602954846706699331/8234375000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420931844009500247495452015426284960018091103692644731101548751217704016518736478531563647687951700934666436421127420755509036413536797310601224402196556923888873485801626179555888380874436797450836239261065747877308868646932850618329831900954754 (-519110419511805881774637/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420320105779146221555287092419324141741538490402240867209079990817250007609071503280499902156371563423050761374273127055293007718231727644307403892844012923425491944109259388027212759820462820887363640096335205722114697192203796989806329314844802 (-51901758708664509628371/13175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3403820208252710539813784535806547855323251871490809620722661708068108103715454490551303394146323967501574074583010791475730236725911510144349503180576569632754529607625172646810789030150012232677973123751964171250617953072053496484416002827489552 (-1033027612797612994243371/263500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3421090521915457397017571602309022820787370115317993181036453808176233596292297034908651061103830576900647158854883097717327637237602323897626235568873509898058898565187041003699393980956718228741733535523745335617998540190425847641612256017125649 (-1038268995517208493088653/263500000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤167) (j : Fin n) :
    Fin 167 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem supportThrough167 : ∀ j : Fin 39,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP511D160N64 (511/351:ℚ) := by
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
  by_cases h167 : j.val<167
  · let offset : Fin 39 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough167 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3417834707587015351625008013825516304507945880081961992554614002925618117267744079626155892327096151778660305053087869342348571432434240853288610599687439176449431812679090634035055579979122779939549539802530115663129654007664534631800121810075777 (-1037280889290872121165811/263500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3421551865164031987053370811124294622005764693110511687870149650135550069295047125355519882663895743807507074641505836031484103320703768473357643006659968089050537558875953695916263234890494498471388538596051361261253081124143528549363542030815490 (-1038408998997093242985123/263500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3422052330903537504996436106738870085437218248766883708551567715525141520011705621478249653087907313577893903949520174298147530454524171934628218414470286221407088093991716968167145283139112276040420898230711522344384489160295225633392695732514947 (-207712177757175481980621/52700000000000000000000:ℚ) true)

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 167 18 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421960124766457547473883664854477562585591749824665109255112101181744827656114596161749893412742498443922682774056923680376142037544877230659166356748736468234811423032110486826959768967852494820752821106336739890932783719103764501631040816005250 (-519266447446373147471319/131750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3421859974315307673720461215482978555559421285548380536544423184193818730512856840933192828349872462590675302914567697575047267271801014133452589216118171528454779034862601099458026881465030639663801290326217803651371633516938693854672927514656897 (-1038502530732206022415929/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422087754730212309825701725403470566346615763088780696869113387902871978506740746728670985943157597684954895723586039938264830634648552356040583976534266544875993376466924137730613955121988068983659486926935502510365356890009031507527732742312201 (-207714326154404526556863/52700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3422028576102120108791646182176945007325893506492545971645355546476392120576379662904106909495446790420991972948484138532527538254293981182490696044968789549167674157247671594556637419144170815849893003243317058776278698310366884816304409164910853 (-1038553676981335925180179/263500000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 167 18 4 :=
  .split 0 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3414914534016316093895914928311994377641842687416570837233569071682461581614420953857759354544509660458439490505921864390069414495913388880834021407390680081767745214727431502689860734547483500785399100016760194057600322104008233754848580652388480 (-1036394654833571851780461/263500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 167 18 4 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 167 18 4 :=
  .split 1 false packedTree1_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 167 18 4 :=
  .split 0 false packedTree0_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3422002763593124138916400152139887572873788266092397405390554837412741948800505180423497767314826210717728844168392986151126056102572836029286946481225274450673774360131396522588541691205300954993557182664312493958738984404558365406732350373171328 (-1038545848065597319550151/263500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 167 18 4 :=
  .split 0 false packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3422096610686880702045680757718835475687367425995524273265850524114778878235710583032200365041221754120649878714639211721324986995258004969489148060798374657022894464852544055832261570007708954389149092742393254597862979009635041584264114873307406 (-259643582523116156306253/65875000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 167 18 4 :=
  .split 2 false packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 167 18 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3420847504045696195093756696925568884823593208872126856523966792525197433923186911342949998729117814176075373823186039910629624168837388245541496156547274406783686779396418889808385655919277781536060122181884523017175129837341798626164519883976833 (-519097619590481470585799/131750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421570905470870128202383033807606858058125093325964199179699071470888176734675980856847986572944684725738563398182700891176658161265662787376754535764515924560841553340796972387526402354797749077770217207998348807616760377225436062407648688525443 (-32450462237483639275053/8234375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3422006488304311141236737395215735413758359460136166193545334002359927246014703373374752647239718847137490837544913032849026545655131573430033156046766587329284258858458492770666635241621506562743999905228211296704436888741925234612675045309026565 (-259636746851244233669919/65875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3414110855948634077883375412111201254571068159761441346787355321488276314162080507053830415401594289746291557996986832240831501888041897411127989002505358568597166215284037676016981299634478865033190790793594319330726257879122020128222722216694027 (-20723014559238748156461/5270000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3421741877528437630240037730376740862318562622341666859367888296894609561376676485470921480491148274643865431276524267944461515072218258186435942954828717675463705422144680067439695321866268953445093194678111843620630478188128986853466222529564800 (-41538666715679832754881/10540000000000000000000:ℚ) true)

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 167 18 4 :=
  .split 0 false packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3422076163845748798409298767204152773193288703620837447300833248616799357164753225757085596990543497168354608047205643058881452225971739319216295610257798458831371266710086821104909292187960063567170913135099088275805083966460982662632743650464014 (-1038568149781244244520089/263500000000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 167 18 4 :=
  .split 2 false packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 167 18 4 :=
  .split 1 false packedTree12_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3406396015343655073787490044061108970520574838026721327694907196808350301817872679467598589027052307419245086422025371257848787440829349285505124627816040402579475006454376344194066810694594574340021203538730035180470913832283179456704449891537166 (-1033809368286097653380571/263500000000000000000000:ℚ) true)

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 167 18 4 :=
  .split 2 true packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet0 : ClippedChartTree 167 18 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420658299136163470335493247800794361368329281283797455836128919979649653977948865202692566576855962630939030868235894827664926091766825098967251134154882365543433190328813149545354913663763146640150026303300650485950986204267368200747284490473602 (-1038137819788484999550969/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420320496483116532529125292131807049300668272576947099439625381013900251086140186609985599504906970634455958082711639747934427742514646194372926738549203114464092585685510292045886117285901609108509970067075923391388595111891304178715615470698626 (-32438602954846706699331/8234375000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3420931844009500247495452015426284960018091103692644731101548751217704016518736478531563647687951700934666436421127420755509036413536797310601224402196556923888873485801626179555888380874436797450836239261065747877308868646932850618329831900954754 (-519110419511805881774637/131750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420320105779146221555287092419324141741538490402240867209079990817250007609071503280499902156371563423050761374273127055293007718231727644307403892844012923425491944109259388027212759820462820887363640096335205722114697192203796989806329314844802 (-51901758708664509628371/13175000000000000000000:ℚ) true)))

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3403820208252710539813784535806547855323251871490809620722661708068108103715454490551303394146323967501574074583010791475730236725911510144349503180576569632754529607625172646810789030150012232677973123751964171250617953072053496484416002827489552 (-1033027612797612994243371/263500000000000000000000:ℚ) true)

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 167 18 4 :=
  .split 2 true packedTree21_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 167 18 4 :=
  .split 0 true packedTree20_packet1 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 167 18 4 :=
  .leaf (decodeClippedLeaf 16 3421090521915457397017571602309022820787370115317993181036453808176233596292297034908651061103830576900647158854883097717327637237602323897626235568873509898058898565187041003699393980956718228741733535523745335617998540190425847641612256017125649 (-1038268995517208493088653/263500000000000000000000:ℚ) true)

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 167 18 4 :=
  .split 1 true packedTree24_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree25OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree26_packet0 from rfl]
  exact packedTree26OK_packet0

private theorem numeric310Signed323BoxG15S14Grouped4Support16 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (51/16:ℚ) (511/160:ℚ) (511/351:ℚ) supportGrid310SharedP511D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP511D160N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG15S14Grouped4Support16 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S14Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet2 : Array ℕ := #[404185464180414749727805023276065591188919288138653068702544939048228064362719265952154139890365413816707365230806680538076811013343449663354945398457085233610496617755582407987312119490423807742328077273759888125719851370529969254360279202837643540912438909883219450500532712726417824052451498988029243565788436130419190839201638139245977892917547090505581501271863609503756317785218954175767706221170727319421964,
  945531184947092727952305609738012060919582400668802571471291845661118239748359450907634258862139788048578704551787675357570862076938860140924172632656245144565210333193880066893866753613900273260777525924276534734849716728548990826018836679897162783081406048146284851854343239269683560964183405347779401655912831882736024996048837804275875424731460667077241074194610143360600414598464340017576665479965820183784911,
  945453318946555089356193027261727999123235714292068268179305948424317843505158368939842296654284668000359951125123533791717458046912777294786961634598810252424440462831220621986589329613426040558768773660957343509061432350089411781612672616221939182546448122032670618222749738754635018099087588839427169044834560163533464017698563201457635059319519534419346193065137941947555540063658428729678779962737095296114278,
  418866166244321651513601159944742746951627782759456714677583025345053900320766617855089931739814848206307504462783555186182105844400981463863088955702686098862792227090552963012490268426084760510246175428107908678423131363733187060400348029456452122786895803984206243196077477833054651636639093331656864529341164250514543859443898157063008356714427192115772708521768185777408781467111862794498288116025610011421930,
  943640166755076832132943097573075343681018733855951476517144468208372690735931369290424965691864826527958242361908962134391937307002913032932265369578543030222039784239660194912403479627181757691151841771678459438079367243454433715330451669931324322333029337350279381881878776030381426853510439867522562477819926145218657180866913317255506142432461288368095163766351519854607940682680613180897854836509181677251846,
  883940373776995622811132394981268624955612866132783410555034739246721294738745082898811635144612875123489522018939587565196468881194149862498308544681689848234793848902471467111670252431163024297899270665397643407513366339425516946275562393044221500533128555386698374694087140046902510631111576436337429880704417890048063094450131046310701868502852779930750200004567582242511790913116120053985881113648826457445061,
  413071262364396636698494694411765568610528523277090000852464720461477331470457100013436618477107213606294476735576655628191907915050128296422336044871569308570878174143573380829136265350252265105049833854319718488870923555022045731956030968511947159298887953662258642878295688595907002623062804782850492884282780721704855853605099019053735577464560224865087322974719505326649589272766489733969346625909412293606641,
  959039905498854751622122709437841417440259177906551817515567376698974272507447739998607459672303503228473340474600152055373217337503179354957644729359748084728112919797668151526547555554278278160590934193575340374490301528179233176147154511482652714294840515925096421080411626318538723966645163581926037859274793980411008977196285982673328420238189024685186892279113148889341813895922249735164500077945042228517816,
  422253644435992649802312068632057075278028709313915026849285000266787177774670870109955005779487180915388661429299999917281536352141806876728499673874291769823548927211237831985548795582876447457328174779510469761987156533404964951484108583513654619994155689079362723106804411822923669105192070352110624233791682196375017271189356292757280728624832329109370597451341882127517654776994080047655183016341107447351817,
  953709383853913074291445907793169323201398226685839352264770199863148805642278311975211997844865140831188943015850563650434210274986596808420508767794421594784109827993792529521803356091033455330323692717965908579290619634405577097249220872081291289491882628453830355410816737771121703524988550467125172240368909039003973987288959891947985940495083730422156971168699361389011852956629157269119887221975036879893086,
  156602266375886251926378135980300657872892393447290792946528882834232128449711110704033082554148069856136330959602669874280377047362815101796981683534153513136003223710974767129740743267423060934103589886299187952897770155242812117197633557995081702281476440301913243996541520073641945786232796013923993664237509358989847344472149802474847487143602169002239380050]

private def model_packet2 : ClippedChartReplay 128 174 29 4 where
  core := ⟨⟨(1835873729/1584100000:ℚ),(18406577529/7920500000:ℚ),(877/1250:ℚ),(242384336479/1000000000000:ℚ),(1681776432213/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(446703761/625000000000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2042823411/625000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996807760701/10000000000000:ℚ),(3638943061/625000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996807760701/10000000000000:ℚ),(3638943061/625000000000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2042823411/625000000000:ℚ),(223151837/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999361909101/1000000000000:ℚ),(454823343/78125000000:ℚ),(3635685999/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(446703761/625000000000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999231749727/2000000000000:ℚ),(18496991/4882812500:ℚ),(236700027/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999361694667/2000000000000:ℚ),(454823343/78125000000:ℚ),(223151837/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124856747197/125000000000:ℚ),(3723465049/312500000000:ℚ),(236700027/62500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4995538573609/5000000000000:ℚ),(61369483/7812500000:ℚ),(3635685999/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999039602443/5000000000000:ℚ),(18496991/4882812500:ℚ),(446544019/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996807838593/10000000000000:ℚ),(727780823/125000000000:ℚ),(48779219/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9992345832947/10000000000000:ℚ),(61369483/7812500000:ℚ),(236700027/62500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9994265568163/10000000000000:ℚ),(491003933/62500000000:ℚ),(446544019/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(4999039447499/5000000000000:ℚ),(3699721/976562500:ℚ),(48805489/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9994266529543/10000000000000:ℚ),(61369483/7812500000:ℚ),(223151837/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9994265673243/10000000000000:ℚ),(490998679/62500000000:ℚ),(48779219/312500000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(124856747197/125000000000:ℚ),(2454142487/312500000000:ℚ),(2452822697/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9996459728099/10000000000000:ℚ),(454823343/78125000000:ℚ),(79504891/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999361909101/1000000000000:ℚ),(426725797/39062500000:ℚ),(446659991/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999361909101/1000000000000:ℚ),(454823343/78125000000:ℚ),(3635685999/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(997092383597/1000000000000:ℚ),(33161810853/1250000000000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9982460297063/10000000000000:ℚ),(33789609/1953125000:ℚ),(4081989673/1250000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1243481364223/1250000000000:ℚ),(22349135973/625000000000:ℚ),(4072333977/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4141537811/156250000000:ℚ),(-24964665993/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(1013120327/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(198842822783/200000000000:ℚ),(4141537811/156250000000:ℚ),(16447097429/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1489898307/100000000000:ℚ),(18473338083/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(35668251/250000000000:ℚ),(155929131/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(155929131/10000000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(35668251/250000000000:ℚ),(155929131/10000000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(155929131/10000000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(155929131/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(155929131/10000000000000:ℚ)⟩],![⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(5208747009/10000000000000:ℚ),(5208747009/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(155929131/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(155929131/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(35668251/250000000000:ℚ),(35668251/250000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(47659316827/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(47659316827/10000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(47659316827/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(47659316827/10000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩],![⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(2610876623/2000000000000:ℚ),(2610876623/2000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩,⟨(59722902637/5000000000000:ℚ),(59722902637/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 174 29 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3428485949000942430846348454733876051761845409722537111128209571856656653917107917953070455963638701569477371539263021070158820637395068856138052697854416134238621179186189811167721366836623793218759004232399549104019272824210427626604245084598401 (-31276610076577597145967159/7920500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432061202895809755395463812917277838400269689768299128451482464286341748692814257566887845505361966718788576774168082753555205313838522654922326916407537397644187180553714074791130893020200867794447630321731488656890045535186448501571860394324226 (-31309225613632347307081377/7920500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3432614543906013322265297927455232636731064438867619654033939053420966207131616730419207925859765853905205051954215526163362394769685281633194414352557209971165865359775395256709241416044410392417272105361636628370037942732811098047148426865303683 (-15657136532220928683297967/3960250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432415805819595729244278537586584272278009106536372161865653674866986980258110123199192454810171989340315684427005630775672437578604835312182803407482030354165919420011310818647786675838448210394791135686261247611348956082380809545627350190960901 (-244628597407622447397447/61878906250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3432309794808885345450788400399332342773446431123785708243377101416980323487728039909858935495758103026298738562830183223778430703317073605762255637348378567797389887399038698284318513847816888081520471594996745067604645702707163895571167948271745 (-15655746900871075302923289/3960250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3432657417155062276418730038613128589666673599097363363231522962389844633138754173379868320684516224598608406230972759646074977323011811263269829356108505676546066928630270122876389600349370344780465842742246626502175359022956284451937863907025161 (-31314664793880248296978033/7920500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432594018924087016496363666522817485206160001848547325799892737538685623793822776779691544989219362163124556103843814906778786756006962196030718421096642309230487650497760459313825957366445279818733699938611199161392323487002073890857126029603085 (-31314086286348038818011449/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432573884646131396239486196512357997365550416063291993664988477293481645300302597744410797890905676290209525099811782770469018499976436495993214521668466928280408283358312428360391111681512895093363429215057290441862286931589024118933607650865421 (-6262780521251461417923147/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3432656192949287710712953914002357063422400415245634483993947350839185904300441428871648930227714700814825520991053089700953928837187304173957096717797034261544252293207994359066539640079840381835788353745571562106773317486304555620753382991360130 (-1565732648358688352806629/396025000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3429019754812612371189334552283317951528824653896852016462001892557926711160287985734440341276126327046483169217013527157173853982251007796625069786950323282433422033528367121216936954789413114657261424090059293188047785515997109761749277927121024 (-1955092464867434087697291/495031250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3432568310602816826169231904684237359695645375783226293085506138942788423684748284394855376151202250799173288063167906889255846375672317395909534623429463957500995023091777968115296437479683190279374980056467201179078057894588796521396665831305477 (-7828462981609924014518321/1980125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3424849198301091225581472280949488344714479306602477706137716496742235713764011933575687419284723386877683055094054512178737049588605893716675950968485320906032814691254819621897624603760601178464079240619955602729527075310904413687599880068051220 (-31243433575988316386041287/7920500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3432562163527011453962183830849319151911943119009273274661247725160330507068334900250793533472320098345625510719333924958825067591422500933532067362566562438710159922580778662273932701696804201773332685757952099718717518101305079529188919361314944 (-7828448812808499139620177/1980125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3432543331595624391047276245777599514013619730123293814402196618928929657252744207677707675476684964405872055886768127775518102799760144235437508534672323244254126732955032043220532091531869963576402478208072579628948850006145144210478772967878913 (-31313623353434354421765547/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432120433617764654892808655810400507341472680966026505655610861097580487989097695170523768830326433105713677699767670006389559098557504489212774516152949491593609796107959788005508243451145738784977891374357797741383815652464441417950816997253248 (-7827441523479552854082549/1980125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3427297714038390052131336663663935573930821945907357639461433760234718576195354521872224098705635835012495560375580153453139944649021510842591926373471635596185027951335185973014175511201466136900093282666868549791046920410628885897395923460890753 (-15632885188665344429202729/3960250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3432461960981998354983545587233774305054659944369497066357863564599654342711030013471775012661328386513088637781381746394253405687364722214205113202139986317406952719616866821610602581097602055080450853476651096026446399865722768943526675613188227 (-15656440658126549352399047/3960250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432165312480529642056911838798353904195476819849780492422978398959570238973919886477471435591836426353660748907276197809872873975144163742500567492035241609804348901378675710008149569190742509475950332384246978974722876925702741050021136530845957 (-15655087660502974936250109/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432637282877106969700854986466956307520324753882655015596983606273022336593568213133091997756623856538714348497152422105605279223958896777181587205082214915873217205155762405764328198785479560288017475720339546321496393100877408178894832660558085 (-782862017608184633179593/198012500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3430592260153791753471336495164943922356907391411540631884272966581646673741178590859350002372608535775020925393026668371594546586216020069759806930294979248659222792695858421727685425424065454777693082139530607012641603698255993128394541683093765 (-31295825450998660064490801/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3423998531569202706220478306982469892862708669845421378057706273749403937065160805864511655514656529731630430369399996575178217609665086176729039894056613948444584361315050464041460811533621198491483626903092769359366619128652661987681989541671188 (-15617836567492197934275393/3960250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3432632125584693550618159869704796018452144888083081276140907172109901397483325741592552291374387785928813461281286953432865704848386521674682895980826745604934513883473451296767307625847208665363212920532385099140111967243315110461729994664747136 (-31314433374167476783471401/7920500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3432621055638857548554375681929527106982830586898363670323884698949974402493310045246752475772261334194514013637425877560908498444027537426650838118970339774777068125681002388749721890843674003676676520171567074868709604612878095231736980625862937 (-31314333040425149462958621/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3417873960312602539146331907852600079767721453507420857312967290843634521116922416207553801622900389877814072884119742810305080593528840263289828704340948150533168432299276145227965039049019676949812442950322535260170748440064560046998004370157849 (-6235960206442071160454169/1584100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431389869286461586530565829491310340867264540874039971685428736305496112668691753074360781189343999458417753608521612521947422800818832090383388022307238270319574547852816021274299612533043078144400590350106918276463168736827890736906168520560770 (-6260620182098105529467931/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431119450044891194745813290013669056072991137383963026236377100955359576963567674060536649507447427960404418420314048673167398436341855344171250955334663261224441230844022677651533151281721393720384368428151839654344713787767209181342554036932738 (-31300634760639863940461103/7920500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431272527860602310612751839010543358492768870090237538988841103959989546918381602860960974351372723095264246442755811309167475975511842005209963000608589233083495342417466223932487288223929265802216486451838935194065526955388696473726322012213378 (-31302031414417474553307561/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431577485333180960753987840508737877400157802007576905712761618412918676645900093570617949494650585777065950518586136370237981594866168427781554078072164154539231377637334375105171650291376197468938072239139119035683068028362107093863848564883586 (-7826203266714145591914387/1980125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3415549193546282869601350613961424817833892693940828057710625985593996809492360584837906657792722750191638527285381405149203583419618471892081613404898715266632518562149095151927408670345476254769626954106495820044642093749961756424539919242932507 (-31158593587684034533572537/7920500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3432022392968056202332908717698518652409405209132240048073487851558336829326416957280136368640873288829825983813159923457340623621561981595291646951472364283541228544016818125033113546820298889650034073879457965158751390553172828606481970569064732 (-31308871639036641730131609/7920500000000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (511/160:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤174) (j : Fin n) :
    Fin 174 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough174 : ∀ j : Fin 46,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet2 offset
    rwa [atIndex] at valid
  by_cases h174 : j.val<174
  · let offset : Fin 46 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough174 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3428485949000942430846348454733876051761845409722537111128209571856656653917107917953070455963638701569477371539263021070158820637395068856138052697854416134238621179186189811167721366836623793218759004232399549104019272824210427626604245084598401 (-31276610076577597145967159/7920500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432061202895809755395463812917277838400269689768299128451482464286341748692814257566887845505361966718788576774168082753555205313838522654922326916407537397644187180553714074791130893020200867794447630321731488656890045535186448501571860394324226 (-31309225613632347307081377/7920500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432614543906013322265297927455232636731064438867619654033939053420966207131616730419207925859765853905205051954215526163362394769685281633194414352557209971165865359775395256709241416044410392417272105361636628370037942732811098047148426865303683 (-15657136532220928683297967/3960250000000000000000000:ℚ) true)

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432415805819595729244278537586584272278009106536372161865653674866986980258110123199192454810171989340315684427005630775672437578604835312182803407482030354165919420011310818647786675838448210394791135686261247611348956082380809545627350190960901 (-244628597407622447397447/61878906250000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432309794808885345450788400399332342773446431123785708243377101416980323487728039909858935495758103026298738562830183223778430703317073605762255637348378567797389887399038698284318513847816888081520471594996745067604645702707163895571167948271745 (-15655746900871075302923289/3960250000000000000000000:ℚ) true)

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet2 : ClippedChartTree 174 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3432657417155062276418730038613128589666673599097363363231522962389844633138754173379868320684516224598608406230972759646074977323011811263269829356108505676546066928630270122876389600349370344780465842742246626502175359022956284451937863907025161 (-31314664793880248296978033/7920500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432594018924087016496363666522817485206160001848547325799892737538685623793822776779691544989219362163124556103843814906778786756006962196030718421096642309230487650497760459313825957366445279818733699938611199161392323487002073890857126029603085 (-31314086286348038818011449/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432573884646131396239486196512357997365550416063291993664988477293481645300302597744410797890905676290209525099811782770469018499976436495993214521668466928280408283358312428360391111681512895093363429215057290441862286931589024118933607650865421 (-6262780521251461417923147/1584100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3432656192949287710712953914002357063422400415245634483993947350839185904300441428871648930227714700814825520991053089700953928837187304173957096717797034261544252293207994359066539640079840381835788353745571562106773317486304555620753382991360130 (-1565732648358688352806629/396025000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3429019754812612371189334552283317951528824653896852016462001892557926711160287985734440341276126327046483169217013527157173853982251007796625069786950323282433422033528367121216936954789413114657261424090059293188047785515997109761749277927121024 (-1955092464867434087697291/495031250000000000000000:ℚ) true)

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 174 29 4 :=
  .split 2 true packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 174 29 4 :=
  .split 0 false packedTree4_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 174 29 4 :=
  .split 2 false packedTree3_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432568310602816826169231904684237359695645375783226293085506138942788423684748284394855376151202250799173288063167906889255846375672317395909534623429463957500995023091777968115296437479683190279374980056467201179078057894588796521396665831305477 (-7828462981609924014518321/1980125000000000000000000:ℚ) true)

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 174 29 4 :=
  .split 1 true packedTree9_packet2 packedTree10_packet2

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree10OK_packet2⟩

private def packedTree12_packet2 : ClippedChartTree 174 29 4 :=
  .split 0 true packedTree2_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3424849198301091225581472280949488344714479306602477706137716496742235713764011933575687419284723386877683055094054512178737049588605893716675950968485320906032814691254819621897624603760601178464079240619955602729527075310904413687599880068051220 (-31243433575988316386041287/7920500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 174 29 4 :=
  .split 2 true packedTree12_packet2 packedTree13_packet2

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree13OK_packet2⟩

private def packedTree15_packet2 : ClippedChartTree 174 29 4 :=
  .split 1 false packedTree1_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 174 29 4 :=
  .split 0 false packedTree0_packet2 packedTree15_packet2

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree15OK_packet2⟩

private def packedTree17_packet2 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432562163527011453962183830849319151911943119009273274661247725160330507068334900250793533472320098345625510719333924958825067591422500933532067362566562438710159922580778662273932701696804201773332685757952099718717518101305079529188919361314944 (-7828448812808499139620177/1980125000000000000000000:ℚ) true)

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18_packet2 : ClippedChartTree 174 29 4 :=
  .split 0 false packedTree16_packet2 packedTree17_packet2

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet2⟩

private def packedTree19_packet2 : ClippedChartTree 174 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3432543331595624391047276245777599514013619730123293814402196618928929657252744207677707675476684964405872055886768127775518102799760144235437508534672323244254126732955032043220532091531869963576402478208072579628948850006145144210478772967878913 (-31313623353434354421765547/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432120433617764654892808655810400507341472680966026505655610861097580487989097695170523768830326433105713677699767670006389559098557504489212774516152949491593609796107959788005508243451145738784977891374357797741383815652464441417950816997253248 (-7827441523479552854082549/1980125000000000000000000:ℚ) true))

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 174 29 4 :=
  .split 2 false packedTree18_packet2 packedTree19_packet2

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree19OK_packet2⟩

private def packedTree21_packet1 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3427297714038390052131336663663935573930821945907357639461433760234718576195354521872224098705635835012495560375580153453139944649021510842591926373471635596185027951335185973014175511201466136900093282666868549791046920410628885897395923460890753 (-15632885188665344429202729/3960250000000000000000000:ℚ) true)

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 174 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3432461960981998354983545587233774305054659944369497066357863564599654342711030013471775012661328386513088637781381746394253405687364722214205113202139986317406952719616866821610602581097602055080450853476651096026446399865722768943526675613188227 (-15656440658126549352399047/3960250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3432165312480529642056911838798353904195476819849780492422978398959570238973919886477471435591836426353660748907276197809872873975144163742500567492035241609804348901378675710008149569190742509475950332384246978974722876925702741050021136530845957 (-15655087660502974936250109/3960250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3432637282877106969700854986466956307520324753882655015596983606273022336593568213133091997756623856538714348497152422105605279223958896777181587205082214915873217205155762405764328198785479560288017475720339546321496393100877408178894832660558085 (-782862017608184633179593/198012500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3430592260153791753471336495164943922356907391411540631884272966581646673741178590859350002372608535775020925393026668371594546586216020069759806930294979248659222792695858421727685425424065454777693082139530607012641603698255993128394541683093765 (-31295825450998660064490801/7920500000000000000000000:ℚ) true)))

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3423998531569202706220478306982469892862708669845421378057706273749403937065160805864511655514656529731630430369399996575178217609665086176729039894056613948444584361315050464041460811533621198491483626903092769359366619128652661987681989541671188 (-15617836567492197934275393/3960250000000000000000000:ℚ) true)

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 174 29 4 :=
  .split 2 true packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 174 29 4 :=
  .split 0 false packedTree21_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432632125584693550618159869704796018452144888083081276140907172109901397483325741592552291374387785928813461281286953432865704848386521674682895980826745604934513883473451296767307625847208665363212920532385099140111967243315110461729994664747136 (-31314433374167476783471401/7920500000000000000000000:ℚ) true)

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 174 29 4 :=
  .split 0 false packedTree25_packet1 packedTree26_packet1

private theorem packedTree27OK : packedTree27.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet1,packedTree26OK_packet1⟩

private def packedTree28 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432621055638857548554375681929527106982830586898363670323884698949974402493310045246752475772261334194514013637425877560908498444027537426650838118970339774777068125681002388749721890843674003676676520171567074868709604612878095231736980625862937 (-31314333040425149462958621/7920500000000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 174 29 4 :=
  .split 2 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 174 29 4 :=
  .split 1 false packedTree20_packet2 packedTree29

private theorem packedTree30OK : packedTree30.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet2,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3417873960312602539146331907852600079767721453507420857312967290843634521116922416207553801622900389877814072884119742810305080593528840263289828704340948150533168432299276145227965039049019676949812442950322535260170748440064560046998004370157849 (-6235960206442071160454169/1584100000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 174 29 4 :=
  .split 2 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 174 29 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431389869286461586530565829491310340867264540874039971685428736305496112668691753074360781189343999458417753608521612521947422800818832090383388022307238270319574547852816021274299612533043078144400590350106918276463168736827890736906168520560770 (-6260620182098105529467931/1584100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431119450044891194745813290013669056072991137383963026236377100955359576963567674060536649507447427960404418420314048673167398436341855344171250955334663261224441230844022677651533151281721393720384368428151839654344713787767209181342554036932738 (-31300634760639863940461103/7920500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3431272527860602310612751839010543358492768870090237538988841103959989546918381602860960974351372723095264246442755811309167475975511842005209963000608589233083495342417466223932487288223929265802216486451838935194065526955388696473726322012213378 (-31302031414417474553307561/7920500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3431577485333180960753987840508737877400157802007576905712761618412918676645900093570617949494650585777065950518586136370237981594866168427781554078072164154539231377637334375105171650291376197468938072239139119035683068028362107093863848564883586 (-7826203266714145591914387/1980125000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3415549193546282869601350613961424817833892693940828057710625985593996809492360584837906657792722750191638527285381405149203583419618471892081613404898715266632518562149095151927408670345476254769626954106495820044642093749961756424539919242932507 (-31158593587684034533572537/7920500000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 174 29 4 :=
  .split 2 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 174 29 4 :=
  .split 0 true packedTree32 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 174 29 4 :=
  .leaf (decodeClippedLeaf 16 3432022392968056202332908717698518652409405209132240048073487851558336829326416957280136368640873288829825983813159923457340623621561981595291646951472364283541228544016818125033113546820298889650034073879457965158751390553172828606481970569064732 (-31308871639036641730131609/7920500000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 174 29 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree38 from rfl]
  exact packedTree38OK

private theorem numeric310Signed323BoxG15S15Grouped4Support16 (p : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(511/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (511/160:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG15S15Grouped4Support16 (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18406577529/7920500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((1835873729/1584100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1242384336479/1000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)=(1242384336479/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14105619797003/10000000000000 : ℝ) := by
    change (1:ℝ)+(((242384336479/1000000000000:ℚ):ℚ):ℝ)+(((1681776432213/10000000000000:ℚ):ℚ):ℝ)=(14105619797003/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (511/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1242384336479/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(511/160:ℚ)) ⟨1242384336479, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14105619797003/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(511/160:ℚ)) ⟨14105619797003, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S15Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (509/160 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1822282051/1577900000:ℚ):ℝ) ((18421894251/7889500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(511/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (511/160 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1835873729/1584100000:ℚ):ℝ) ((18406577529/7920500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S13Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S14Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S15Grouped4Support16⟩

#print axioms solution
