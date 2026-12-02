-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Diag0MinS10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:32:19.280371+00:00
-- url     : https://prove2.me/submissions/8f63808f-aa0b-4a5f-aa8b-6e25bf337c93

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

private def gridExponents310SharedP51D16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228489423879, 10228489423882), (10458591519709, 10458591519712), (10690292976015, 10690292976018),
  (10923580788939, 10923580788942), (11158442250702, 11158442250705), (11394864938647, 11394864938650), (11632836704849, 11632836704852),
  (11872345666245, 11872345666248), (12113380195244, 12113380195247), (12355928910800, 12355928910803), (12599980669918, 12599980669921),
  (12845524559547, 12845524559550), (13092549888872, 13092549888875), (13341046181945, 13341046181948), (13591003170664, 13591003170667),
  (13842410788060, 13842410788063), (14095259161883, 14095259161886), (14349538608475, 14349538608478), (14605239626902, 14605239626905),
  (14862352893343, 14862352893346), (15120869255708, 15120869255711), (15380779728490, 15380779728493), (15642075487826, 15642075487829),
  (15904747866757, 15904747866760), (16168788350684, 16168788350687), (16434188573003, 16434188573006), (16700940310911, 16700940310914),
  (16969035481378, 16969035481381), (17238466137277, 17238466137280), (17509224463652, 17509224463655), (17781302774138, 17781302774141),
  (18054693507512, 18054693507515), (18329389224364, 18329389224367), (18605382603902, 18605382603905), (18882666440863, 18882666440866),
  (19161233642542, 19161233642545), (19441077225917, 19441077225920), (19722190314887, 19722190314890), (20004566137600, 20004566137603),
  (20288198023867, 20288198023870), (20573079402679, 20573079402682), (20859203799794, 20859203799797), (21146564835414, 21146564835417),
  (21435156221932, 21435156221935), (21724971761759, 21724971761762), (22016005345219, 22016005345222), (22308250948514, 22308250948517),
  (22601702631748, 22601702631751), (22896354537023, 22896354537026), (23192200886587, 23192200886590), (23489235981043, 23489235981046),
  (23787454197615, 23787454197618), (24086849988461, 24086849988464), (24387417879045, 24387417879048), (24689152466552, 24689152466555),
  (24992048418352, 24992048418355), (25296100470513, 25296100470516), (25601303426351, 25601303426354), (25907652155025, 25907652155028),
  (26215141590178, 26215141590181), (26523766728608, 26523766728611), (26833522628982, 26833522628985), (27144404410585, 27144404410588),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP51D16N64[i.val]!⟩

private theorem supportGridValid310SharedP51D16N64 : supportGrid310SharedP51D16N64.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def supportWords : Array ℕ := #[921217806335119566310186876036093765250952066866404702560731542488154333626247869057533588672080552727814405844457225447044617584110428358282571648998149688684476427091824500044606080875311975422205543890378324282086178250208279923594030342359938589764596920922885579210024203826420955175750243487990809270844602803335850210192313856595699552425463935516213994696465200385991591689303952353700339361219362765696958,
  914044718003190526293017683756535521546397036853630028887532346837060147647431390769931339022959517012143461823306684020385308658050627570302832602072741097892659366859830342368498043837520519374368643918087981665770911363684213584589751422288166443068863494964458180438833866585299559582907627955357441615821729895694140757036187836560993957649318213676515721235308204183474078105333838175417359920569812695692423,
  900278287172000792066499334608699505377877512198822117618164750057774786916942657832495128425697525995688565617678441916462567624535774586586027053178572467177596893587853826398857419187155064820221878959123918862702386653148880700390055354923585108919696177876986517943369591239119120963365749206783965855906441918436271529886000151743336308983965058340063255336523150338920479313952252966920997120757226509913747,
  901789922183834718383201616785292950546141299676209341798531986996879177692855453846888351729393486877646245578693608240686400922489267387401947149348579400325127537079689692474939170851349451556307387089108027580532904140979099608920414861518201491963915759127448755563181809493090963387365403879282814767860047934236375567948648136697907290516938542749257204890209342534369970344925281383993466575196361683241525,
  920971859398459204540968748320419130789545724439366814379125714324730935433420969755119456890508733061782829249525456034128353412763957431560508449924634501494285638022709407997486389245851914100247973888014469524692490988190942095735135985047877280024507770077072187644491149416202935295252704095539877494912961559704867942620913115683400725126716325911065058487781348332784935372843918066589161764535633784709770,
  927760055469304383638567879651809603653066822301537009194018696051178429193552281061707389512457681641744113114374332729896837565319841242744610865237375613959934819978738951128273087739622475899114468316309004206674817383645817718388579555074262364458523398134730826053414649566108182264609722183518356321445772688027857014395959947403287478266037527175969816510701624683784522288681589493782949509600814878535791,
  389371123039614860433559209812230260220798075826090126019013779336541134955101992160703343195666510976797495210990133086387155601811642350518253972455587838542566314070493837997753387457982449494830160014322349798511859793477241025830026539318811055612116498584311807233487938169031064442134727080804489519472410222338368083086942457140050733960891490518697950635826749017279736892193850732581335040813304321740727,
  408208477281949899326959899583354369707078293928018511649585638138675921176180452793085856488277160167372856886720919500083036278052147355846910848871758313383800050783938060073692401986392298445321110359799026241630170781929599937441368996485026839174218164749783131862830674738274302280215379923075957925675453566443683536330521631957254847074591333537769816591832334326410236197522296364754787682718801214961711,
  935740271692598948986486790927002259999401099153694306579288391685761417805518573734694371782782486335387058879966303824154084512005252403596963496143358166736753186507132321283452827259319235273708450567204470864630373285518352692962349687070606937131154852016496881017069999183666830580995175434643569769532913563029722014753817740139732976169645505949091903861406229052447639268431762169754532998803816514565182,
  890232676447220778140065079445711329043837611124158389591516864588844778465268209557968400924105620869213268702650831129674087548628200516093983499890539862314450921338898488407901707816109287241860345267286653590157358276993069691304007519315063683439347444830855661602040883131652495375502754799189093888481509999964988484584788540271641478315524842199461386044463041698124729857054956668170414418558962372782450,
  20516143935681901046738159839574522324965569930998420521841336312780264420857394792981395943014481329392]

private def model : ClippedChartReplay 64 164 41 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(52408607/312500000000:ℚ),(52408009/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9999631499269/10000000000000:ℚ),(420909339/312500000000:ℚ),(52408009/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999263046061/10000000000000:ℚ),(210452271/156250000000:ℚ),(210433007/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(52408607/312500000000:ℚ),(52408009/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9999631508863/10000000000000:ℚ),(210452271/156250000000:ℚ),(13100803/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999263046061/10000000000000:ℚ),(210452271/156250000000:ℚ),(210433007/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1899699053/312500000000:ℚ),(-1426405467/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499168577673/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(13100803/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(13100803/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499076277367/2500000000000:ℚ),(3799745677/625000000000:ℚ),(210433007/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997622151359/10000000000000:ℚ),(1241351893/312500000000:ℚ),(210433007/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9999408991779/10000000000000:ℚ),(210452271/156250000000:ℚ),(34365037/39062500000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1999735854073/2000000000000:ℚ),(35427917/19531250000:ℚ),(141702933/78125000000:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9993671139281/10000000000000:ℚ),(319799223/39062500000:ℚ),(420752419/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995982303847/10000000000000:ℚ),(620619149/156250000000:ℚ),(248180673/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9997044042801/10000000000000:ℚ),(243921961/78125000000:ℚ),(487792171/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(3/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9999554933909/10000000000000:ℚ),(34368183/39062500000:ℚ),(68734311/78125000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9999631500331/10000000000000:ℚ),(52613601/39062500000:ℚ),(2901081/78125000000:ℚ)⟩⟩,⟨⟨(3/64:ℚ),(1/16:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(9999117107519/10000000000000:ℚ),(35427917/19531250000:ℚ),(34365037/39062500000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(3/64:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9999777460529/10000000000000:ℚ),(68737063/78125000000:ℚ),(145063/3906250000:ℚ)⟩⟩,⟨⟨(3/64:ℚ),(1/16:ℚ),(0:ℚ),(1/64:ℚ)⟩,⟨(9999339579219/10000000000000:ℚ),(141717341/78125000000:ℚ),(2901081/78125000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/64:ℚ),(1/32:ℚ)⟩,⟨(9999590697177/10000000000000:ℚ),(52613601/39062500000:ℚ),(11651329/39062500000:ℚ)⟩⟩,⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(1249298711927/1250000000000:ℚ),(1018713399/156250000000:ℚ),(487792171/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(2500857182209/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(998808817207/1000000000000:ℚ),(3872615557/312500000000:ℚ),(248180673/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(7122391359/625000000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(5004271123879/5000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(15942931509/312500000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(24115627/400000000000:ℚ)⟩],![⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(5445136893/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3052167379/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3052167379/10000000000000:ℚ),(3052167379/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6655931/400000000000:ℚ),(9211887/5000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(9211887/5000000000000:ℚ)⟩],![⟨(24115627/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(24115627/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(24115627/400000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6655931/400000000000:ℚ),(9211887/5000000000000:ℚ)⟩,⟨(24115627/400000000000:ℚ),(9211887/5000000000000:ℚ)⟩],![⟨(24115627/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(24115627/400000000000:ℚ),(9211887/5000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(9211887/5000000000000:ℚ)⟩],![⟨(6655931/400000000000:ℚ),(9211887/5000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(9211887/5000000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(6655931/400000000000:ℚ),(6655931/400000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(6655931/400000000000:ℚ)⟩],![⟨(3052167379/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3052167379/10000000000000:ℚ),(3052167379/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩],![⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(5445136893/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(5445136893/10000000000000:ℚ),(5445136893/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 164 41 4 :=
  .split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400510789339491711073525458160005347837286362166319579602251065333411420292381847805631737279011580159354272623128944008973916339366242825047018190468175852947001725396288068899066959955564118331964158240512394770858151079276497677665583227293952 (-308392833192395380799913/78740000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400791757588270593318612644997591352800139955939100934674136983718396372761714391752935025478682985964161648909676140878201642157977038716428321919646494371219129031765744153363059030153390971298819411722457494456365445167790289272539808547938433 (-1542091535831346942015213/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400570202389966083796592582580063747993996337552080625325631798038196032295282069109278922235307838339479348529677295244227237764085305581580247989214904414730454606156555043051676446104988357531765079385950844251558287945387757205279317005259008 (-1541991086176123195222761/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400874743111642416206175030635221133015495927833065830489925945354974138404580629864142522910729508362962723534024066980129822665006375478653148843326234866378513772343356328316972681040434610786076359348082182763371616444982172229806648378851457 (-771064570563256521916197/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396508469957743686059941947920676479878482916834092584696366036409566897196870529388300929809721442481751490349694688806498067123146418757491548576686054788400156442303245933042025391451363317738697221426500133837202219387260136793043487146201344 (-12321194162426219623713/3149600000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3400720727606401830432065171091291720180005430117510029913351460264203811909941246735425360889894357867469066175263931768171363878304286536402574977422736039794746979382757402845521996152935082622484456108607954809869211950808334163997836833206401 (-385514828150884494906183/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400667982570360771789418914595940445049254002909051462656585073374930056542459166662115946993401796303356769222633051159414639566824629296321239761279585514236178652100867011295810550972416630584268114858080321299965483190563274468429912156541057 (-96377213903916152432067/24606250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391774570414369491804517743237249347574561214273198541537879632371507812697354226539568509965282059083419828092125684307282393037780834999420837929076123648425158311725960989996136318566780154167896542765805414885116687501060746230481767608439040 (-307600537549384059208317/78740000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400469817516432974026796599678004933238880999962971166899584458866156113970690302513811558970060705482791198120060343856018988901984258956457677700968967832932191170680681028715637828514442515429848715961675167003927135532494449322444808710148224 (-1541945543412075570410691/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400807828544931164465444909564801891349927228895254127802789295193654710809556735388123503868567685490200791286924083463339167511980773649725655740786318120279703416064596578759412216668234022250999240473362251302736193810112142693443334331068547 (-308419770403831908004569/78740000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400106150260527651600482426134135704663223569381848938206991139512267534810069881761273042836857246882800391279144104203701492325210317706660140480971752227585352714048997585232969761433350773592456620898838889710916544207718134762007698851803267 (-308356132776082383196371/78740000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400670118418733702265754381056923439278166061719704694639320124583164547400219580224519958651239059388850006241004949403825200908079415314621543221954991499173796915572421428796314558540670197825369820373217346679737175869642786537209627450888463 (-385509100302278932131111/98425000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400871018400455127860120765282165235084976699482857777706928729436245448640858461868977152074741361360054124601631368229466684717375641452483255865279756195268391848602241652135125716472879999900063379027355180023232603055190609255524647536840835 (-308425492256794691026191/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400834995494359309426524386414769148491519678081368377132986107804760230768592331627562434688812320631824682592685945999566928612256717614450840899666282425572401836575612680587203853308726845408183158082327741749161346526709815080791112931967107 (-385527781427321171684187/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400252455874080284910362813199350658827912988205004407089171983680709307569080543341898149316887249002260856100379567335610911464138729456389621466631510062779443515873246260181011095647034119198211521498016733598372060910801113536980650486182016 (-1541846984907998402634477/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3396485913315169610092187622039379198165172537184730234519570056040332710646003493974054502769211328789173603730869192406017083456130963820950854169187273676216632955896718027178084485886767811156477074384253866093522808722371568763943213724594304 (-192517387471863577921521/49212500000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400470130079609914432669379981386944282830960001305139895619959755832528087186814464180488849208348774018302595020110734137345920776683639066948228072820632274728831133784037891326793259076168870442199109215896708489142359175834606138583565717632 (-192743210148018892160901/49212500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400825905115307909270848652799628900178783254351968896927478503661000321662827911775816404153855314112211474469712030909576903613641347010045667280815495172314517085943867911712181623559746765437563098990669119460549188520486683977975791677427988 (-192763376499126476791977/49212500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400642248202158740030933775958086903363081014505529059981028649315643805413658164022585375105084753287275632804429794403214479804954331527367916332451583209344997027635578942042568395297681156309489358216691261989994853808086262431015938312048770 (-308404746161780737487463/78740000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400845127750665277539035671467578469642067861640448174174120178749430975984309620312206879755643560830963595930893737132284101922307266814328323082110143211089831147046423605961054132910483425536449331099678700041796669159530527152927186105225493 (-385528930634046993997911/98425000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400869351396847350795970443726306284273897969372992093892128978862915418189944532127846953068859064801679852000869552961568687423247364387762375657466416224043869729259584393743091686235072521684457032393551863009030055956693434936618430075851029 (-1542126705757851270405309/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400874743111642112277667712347646223412646875276739426008986518719015134022766039964063695015726215714195463370093850387352840395567565883075603005442950144878757753791720673097607100832799223665815637432253149658582661704747309471729405028552981 (-1542129213869161390043943/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3398779215388384271442541760951443767646805796562528693362066172717565164589327858430713623691474864500702390676867729363897330781977923314842581347943700208728156282843257888619232666681920940578742751781542083590238760439050640673433634785022229 (-1541178949876448181620547/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400862448960031502439394743794051114010084525680032972178950439508334753279847337891549868735803890762654660296754315922722701903480909545275769087368371368236895355289897858181546756547238950243560707325259325870509222482035018327957892344926485 (-771061814516044643742117/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400728984483648666439319600774198111721870047950966641231875985311936914352433781612549820064291134920598046521557376417116404208663286611966279066715894878950684471552725507802702829444255851966298418163781278481681794768348122192583653403668608 (-308412620592051974494449/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399317475225320118268959572839121684737260749830554508613106411765318431085816734730860824798090077000096169692851101095988079972621896875087296723714713772903319352257223828379899574737675981826234007565890898102493310503143137160584206275727490 (-188161991312945166117/48059082031250000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3396485939362101358230256769826615101709584759312853365933036689814163609412239148661276069634661438188790113591325284587377951323614278974099328120438151602371673482189832083135443117708741632259151044785299068287005102834508431821409253340041492 (-308027808649279968005847/78740000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3400306425115896395548336906559524104824491136253109356616280893409186655469322618529445090013499958141043777522513709995872485246150301548344627638353816219006517660362785792518813191997978310172461241039792158613156425744719761982417965124157568 (-38546787077316166090221/9842500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400867319736199727440642180129594106132630375983741510564550312804985247328762449547025582279815429157097894059300645050053861696480580974958744300809981095816346236296006958100219809863279533308815489969375680233133328287564531330964670552559903 (-385531456289987172944043/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400757505873507907486423847328170325092998772605274088810892037283912838920956828448173865951632578473634960037445928377816536919365849629536343099931988718243130159198463924104941713596200704120449557183018429883229275750118916251486837449249055 (-385519003806642630734499/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391645377634732600909477677398725410146428061111616649035888649692353333588230881727564671616918821527998452161330309563137023902974037032250905616738523569500279067658527608564035769859745637463017206828995580776368174091193004792183123911102592 (-24030376652349353619483/6151562500000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400448224610320899355816687815958672539559493953299215972916010606694969599268314911629654931449771962975892916270734318623174271593837312819165902169915291735674177683996175148311905948236727506175421353638584696082286980499271680450495251042560 (-385483940729055440311077/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400555668202256357940746215444660880560296276762825971024080213023850848308207513440325369549036686562966039643355136482179375721657005133780787788759908179034354765108732452364131739817926827055411284568762433084230780249590670589347805096661279 (-385496118497779118845461/98425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3396501489380133970333462759289408403069379762525093507288202444410389506571769195334667656337949777427848560233228004033596839979292141422100056617100973564324468412823102033343174759148723913839635055429304604556314524178237536487687305113690242 (-192518266941325040614569/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396726560914175602584500638964438774987992327301630114142475452618767637921857884126564160396848913689149434296441621089831640671875821063491350612703359535234051564171175003862206702253973341445148983627129101943928514657921044437998966288240930 (-308049639612674047153503/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376197958464505621195889724605428081745719678035615497732362814199506925574423117277214910082996227141578129950652518945547571552807682340115189082752077467262147854307897912603767015000150385378214502655264388812961737635219218215889191603622178 (-765469728110355222810531/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3397446107393504270097149724930797316212469048318283619687770235381934517780755962555174663625325583091578191062295480080559307142244108604957342762710072586461503710397863456782660833376849796342951586184540102603327027342270212880968226515276066 (-770287231817114732623971/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393086033409273859267637539044264989888916235286371876060637463532401498996513609562737551754231782260001620063005550133152562638104148475334391628728854102154846489793504911415300112382454245070729611951625252827319029100873191974561421061607714 (-30771947227780137887397/7874000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400462185765539285922965811272026831993211254769172114663519811479028563184787445651700494519491410047392835082470889369861511506591221739479423522699625987311500317824732467188200297267887323781493065706523511405410524927077700295525292354863232 (-308388416301297520190793/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3393004272091677407261562845915247047167192749264200766568120990135698728056225742002571209258191118130507722258843327397183558476954752576626066854063759721883660027540201839865393616026273540764281745738117530889966310400087445967772067186692390 (-24040004443802237572551/6151562500000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤164) (j : Fin n) :
    Fin 164 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem supportThrough164 : ∀ j : Fin 36,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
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
  by_cases h164 : j.val<164
  · let offset : Fin 36 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough164 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400510789339491711073525458160005347837286362166319579602251065333411420292381847805631737279011580159354272623128944008973916339366242825047018190468175852947001725396288068899066959955564118331964158240512394770858151079276497677665583227293952 (-308392833192395380799913/78740000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 164 41 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3400791757588270593318612644997591352800139955939100934674136983718396372761714391752935025478682985964161648909676140878201642157977038716428321919646494371219129031765744153363059030153390971298819411722457494456365445167790289272539808547938433 (-1542091535831346942015213/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400570202389966083796592582580063747993996337552080625325631798038196032295282069109278922235307838339479348529677295244227237764085305581580247989214904414730454606156555043051676446104988357531765079385950844251558287945387757205279317005259008 (-1541991086176123195222761/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400874743111642416206175030635221133015495927833065830489925945354974138404580629864142522910729508362962723534024066980129822665006375478653148843326234866378513772343356328316972681040434610786076359348082182763371616444982172229806648378851457 (-771064570563256521916197/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3396508469957743686059941947920676479878482916834092584696366036409566897196870529388300929809721442481751490349694688806498067123146418757491548576686054788400156442303245933042025391451363317738697221426500133837202219387260136793043487146201344 (-12321194162426219623713/3149600000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 164 41 4 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400720727606401830432065171091291720180005430117510029913351460264203811909941246735425360889894357867469066175263931768171363878304286536402574977422736039794746979382757402845521996152935082622484456108607954809869211950808334163997836833206401 (-385514828150884494906183/98425000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 164 41 4 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400667982570360771789418914595940445049254002909051462656585073374930056542459166662115946993401796303356769222633051159414639566824629296321239761279585514236178652100867011295810550972416630584268114858080321299965483190563274468429912156541057 (-96377213903916152432067/24606250000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 164 41 4 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3391774570414369491804517743237249347574561214273198541537879632371507812697354226539568509965282059083419828092125684307282393037780834999420837929076123648425158311725960989996136318566780154167896542765805414885116687501060746230481767608439040 (-307600537549384059208317/78740000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 164 41 4 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400469817516432974026796599678004933238880999962971166899584458866156113970690302513811558970060705482791198120060343856018988901984258956457677700968967832932191170680681028715637828514442515429848715961675167003927135532494449322444808710148224 (-1541945543412075570410691/393700000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400807828544931164465444909564801891349927228895254127802789295193654710809556735388123503868567685490200791286924083463339167511980773649725655740786318120279703416064596578759412216668234022250999240473362251302736193810112142693443334331068547 (-308419770403831908004569/78740000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400106150260527651600482426134135704663223569381848938206991139512267534810069881761273042836857246882800391279144104203701492325210317706660140480971752227585352714048997585232969761433350773592456620898838889710916544207718134762007698851803267 (-308356132776082383196371/78740000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 164 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3400670118418733702265754381056923439278166061719704694639320124583164547400219580224519958651239059388850006241004949403825200908079415314621543221954991499173796915572421428796314558540670197825369820373217346679737175869642786537209627450888463 (-385509100302278932131111/98425000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400871018400455127860120765282165235084976699482857777706928729436245448640858461868977152074741361360054124601631368229466684717375641452483255865279756195268391848602241652135125716472879999900063379027355180023232603055190609255524647536840835 (-308425492256794691026191/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400834995494359309426524386414769148491519678081368377132986107804760230768592331627562434688812320631824682592685945999566928612256717614450840899666282425572401836575612680587203853308726845408183158082327741749161346526709815080791112931967107 (-385527781427321171684187/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400252455874080284910362813199350658827912988205004407089171983680709307569080543341898149316887249002260856100379567335610911464138729456389621466631510062779443515873246260181011095647034119198211521498016733598372060910801113536980650486182016 (-1541846984907998402634477/393700000000000000000000:ℚ) true)))

private theorem packedTree12OK : packedTree12.check model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 164 41 4 :=
  .split 0 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3396485913315169610092187622039379198165172537184730234519570056040332710646003493974054502769211328789173603730869192406017083456130963820950854169187273676216632955896718027178084485886767811156477074384253866093522808722371568763943213724594304 (-192517387471863577921521/49212500000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 164 41 4 :=
  .split 2 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 164 41 4 :=
  .split 1 true packedTree10 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 164 41 4 :=
  .split 1 false packedTree9 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400470130079609914432669379981386944282830960001305139895619959755832528087186814464180488849208348774018302595020110734137345920776683639066948228072820632274728831133784037891326793259076168870442199109215896708489142359175834606138583565717632 (-192743210148018892160901/49212500000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.check model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400825905115307909270848652799628900178783254351968896927478503661000321662827911775816404153855314112211474469712030909576903613641347010045667280815495172314517085943867911712181623559746765437563098990669119460549188520486683977975791677427988 (-192763376499126476791977/49212500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400642248202158740030933775958086903363081014505529059981028649315643805413658164022585375105084753287275632804429794403214479804954331527367916332451583209344997027635578942042568395297681156309489358216691261989994853808086262431015938312048770 (-308404746161780737487463/78740000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 164 41 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400845127750665277539035671467578469642067861640448174174120178749430975984309620312206879755643560830963595930893737132284101922307266814328323082110143211089831147046423605961054132910483425536449331099678700041796669159530527152927186105225493 (-385528930634046993997911/98425000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400869351396847350795970443726306284273897969372992093892128978862915418189944532127846953068859064801679852000869552961568687423247364387762375657466416224043869729259584393743091686235072521684457032393551863009030055956693434936618430075851029 (-1542126705757851270405309/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400874743111642112277667712347646223412646875276739426008986518719015134022766039964063695015726215714195463370093850387352840395567565883075603005442950144878757753791720673097607100832799223665815637432253149658582661704747309471729405028552981 (-1542129213869161390043943/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3398779215388384271442541760951443767646805796562528693362066172717565164589327858430713623691474864500702390676867729363897330781977923314842581347943700208728156282843257888619232666681920940578742751781542083590238760439050640673433634785022229 (-1541178949876448181620547/393700000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400862448960031502439394743794051114010084525680032972178950439508334753279847337891549868735803890762654660296754315922722701903480909545275769087368371368236895355289897858181546756547238950243560707325259325870509222482035018327957892344926485 (-771061814516044643742117/196850000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.check model (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 164 41 4 :=
  .split 1 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400728984483648666439319600774198111721870047950966641231875985311936914352433781612549820064291134920598046521557376417116404208663286611966279066715894878950684471552725507802702829444255851966298418163781278481681794768348122192583653403668608 (-308412620592051974494449/78740000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.check model ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 164 41 4 :=
  .split 0 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3399317475225320118268959572839121684737260749830554508613106411765318431085816734730860824798090077000096169692851101095988079972621896875087296723714713772903319352257223828379899574737675981826234007565890898102493310503143137160584206275727490 (-188161991312945166117/48059082031250000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 164 41 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 164 41 4 :=
  .split 2 false packedTree20 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3396485939362101358230256769826615101709584759312853365933036689814163609412239148661276069634661438188790113591325284587377951323614278974099328120438151602371673482189832083135443117708741632259151044785299068287005102834508431821409253340041492 (-308027808649279968005847/78740000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 164 41 4 :=
  .split 2 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 164 41 4 :=
  .split 1 true packedTree19 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 164 41 4 :=
  .split 1 false packedTree18 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400306425115896395548336906559524104824491136253109356616280893409186655469322618529445090013499958141043777522513709995872485246150301548344627638353816219006517660362785792518813191997978310172461241039792158613156425744719761982417965124157568 (-38546787077316166090221/9842500000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.check model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 164 41 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 164 41 4 :=
  .split 0 true packedTree17 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400867319736199727440642180129594106132630375983741510564550312804985247328762449547025582279815429157097894059300645050053861696480580974958744300809981095816346236296006958100219809863279533308815489969375680233133328287564531330964670552559903 (-385531456289987172944043/98425000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 164 41 4 :=
  .split 1 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3400757505873507907486423847328170325092998772605274088810892037283912838920956828448173865951632578473634960037445928377816536919365849629536343099931988718243130159198463924104941713596200704120449557183018429883229275750118916251486837449249055 (-385519003806642630734499/98425000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.check model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 164 41 4 :=
  .split 2 false packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3391645377634732600909477677398725410146428061111616649035888649692353333588230881727564671616918821527998452161330309563137023902974037032250905616738523569500279067658527608564035769859745637463017206828995580776368174091193004792183123911102592 (-24030376652349353619483/6151562500000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 164 41 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 164 41 4 :=
  .split 0 false packedTree8 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 164 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400448224610320899355816687815958672539559493953299215972916010606694969599268314911629654931449771962975892916270734318623174271593837312819165902169915291735674177683996175148311905948236727506175421353638584696082286980499271680450495251042560 (-385483940729055440311077/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400555668202256357940746215444660880560296276762825971024080213023850848308207513440325369549036686562966039643355136482179375721657005133780787788759908179034354765108732452364131739817926827055411284568762433084230780249590670589347805096661279 (-385496118497779118845461/98425000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 164 41 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3396501489380133970333462759289408403069379762525093507288202444410389506571769195334667656337949777427848560233228004033596839979292141422100056617100973564324468412823102033343174759148723913839635055429304604556314524178237536487687305113690242 (-192518266941325040614569/49212500000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 164 41 4 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3396726560914175602584500638964438774987992327301630114142475452618767637921857884126564160396848913689149434296441621089831640671875821063491350612703359535234051564171175003862206702253973341445148983627129101943928514657921044437998966288240930 (-308049639612674047153503/78740000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 164 41 4 :=
  .split 2 false packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3376197958464505621195889724605428081745719678035615497732362814199506925574423117277214910082996227141578129950652518945547571552807682340115189082752077467262147854307897912603767015000150385378214502655264388812961737635219218215889191603622178 (-765469728110355222810531/196850000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.check model (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 164 41 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3397446107393504270097149724930797316212469048318283619687770235381934517780755962555174663625325583091578191062295480080559307142244108604957342762710072586461503710397863456782660833376849796342951586184540102603327027342270212880968226515276066 (-770287231817114732623971/196850000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 164 41 4 :=
  .split 1 false packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 164 41 4 :=
  .leaf (decodeClippedLeaf 16 3393086033409273859267637539044264989888916235286371876060637463532401498996513609562737551754231782260001620063005550133152562638104148475334391628728854102154846489793504911415300112382454245070729611951625252827319029100873191974561421061607714 (-30771947227780137887397/7874000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 164 41 4 :=
  .split 1 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((tailRatioRanges (1/4:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 164 41 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3400462185765539285922965811272026831993211254769172114663519811479028563184787445651700494519491410047392835082470889369861511506591221739479423522699625987311500317824732467188200297267887323781493065706523511405410524927077700295525292354863232 (-308388416301297520190793/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3393004272091677407261562845915247047167192749264200766568120990135698728056225742002571209258191118130507722258843327397183558476954752576626066854063759721883660027540201839865393616026273540764281745738117530889966310400087445967772067186692390 (-24040004443802237572551/6151562500000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model ((tailRatioRanges (1/4:ℚ)).bisect 0 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 164 41 4 :=
  .split 0 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree=packedTree56 from rfl]
  exact packedTree56OK

private theorem numeric310Signed323BoxG0S10Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323BoxG0S10Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model.core.signs i (model.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model.core.signs i (model.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG0S10Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  · change rowOk (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(41/50:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 0 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 0 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 0 0+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG0S10Grouped4Support16

#print axioms solution
